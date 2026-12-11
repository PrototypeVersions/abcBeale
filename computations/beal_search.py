"""Self-contained exhaustive search behind Theorem 6.2 of the note (H > K rad(ABC)^(5/4), default K = 24000).

Adapted from verify_exact_extension.py in PrototypeVersions/abc_BealeChat2, with every region
searched as a full rectangle, so no earlier computation is assumed.

Requires Python 3 and a C++17 compiler with unsigned __int128 (GCC or Clang).
Usage: python3 verify_exact_extension.py
Completeness argument: Section 6 of paper/abc_beal_note.tex.
A positive control (7^3 - 3^5 = 10^2, signature (2,3,5)) must be found.
"""
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path
import subprocess
import tempfile
import sys

K = int(sys.argv[1]) if len(sys.argv)>1 else 24000
assert 16384 <= K <= 30000
SOLVED={(3,4,4),(3,4,5),(3,4,7),(3,5,5),(4,4,5)}

def regions():
    B=K.bit_length()
    kmax=(84*B-1)//13
    primes=sorted([4]+[p for p in range(3,kmax+1,2)
                       if all(p%d for d in range(3,isqrt(p)+1,2))])
    for i,j,k in combinations_with_replacement(primes,3):
        if i==k or i==j==3 or (i,j,k) in SOLVED: continue
        D=i*j*k; S=i*j+i*k+j*k; d=4*D-5*S
        assert 105*S<=71*D and d>0
        if k*d>=4*B*D: continue
        num=K**(4*D)*k**(5*i*k)*j**(5*i*j)
        den=(j+k)**(5*i*(j+k))
        if den*(1<<(k*d))>num: continue
        bits=k
        while den*(1<<(bits*d))<num: bits+=1
        old=0
        if (1<<bits)<=old: continue
        lo,hi=0,(1<<bits)+1
        while hi-lo>1:
            m=(lo+hi)//2
            if den*m**d<=num: lo=m
            else: hi=m
        if lo>old:
            assert (1<<k)<=lo<1<<126
            yield i,j,k,lo,old

CPP=r'''
#include <iostream>
#include <vector>
#include <numeric>
#include <cmath>
#include <cstdint>
#include <algorithm>
using namespace std;
using U=__uint128_t;
U powi(U a,int n){U z=1;while(n--)z*=a;return z;}
uint64_t mpow(uint64_t a,int n,int m){uint64_t b=1;while(n--)b=b*a%m;return b;}
U parse(const char*s){U a=0;while(*s)a=a*10+(*s++-'0');return a;}
bool lepow(U a,int n,U x){U z=1;for(int j=0;j<n;j++){if(a && z>x/a)return false;z*=a;}return z<=x;}
uint64_t safe_root(U x,int n){
 if(!x)return 0;
 uint64_t a=(uint64_t)(n==3?cbrtl((long double)x):powl((long double)x,1.0L/n));
 while(!lepow(a,n,x))--a;
 while(lepow(a+1,n,x))++a;
 return a;
}
struct Region{int i,j,k;const char* l;const char* o;};
int main(){
 vector<Region> regs={REGS};
 uint64_t pairs=0,visited=0,hits=0,primitive=0;
 for(auto reg:regs){
 int i=reg.i,j=reg.j,k=reg.k;
 U L=parse(reg.l),old=parse(reg.o);
 uint64_t jm=safe_root(L,j),km=safe_root(L,k);
 pairs+=(jm-1)*(km-1);
 int mod=i==3?9*7*13*19:i==4?16*5*13: i==5?11*25:101;
 vector<char> ok(mod,0);
 for(int a=0;a<mod;a++) ok[mpow(a,i,mod)]=1;
 vector<U> jp(jm+1);vector<int> jr(jm+1);
 for(uint64_t a=2;a<=jm;a++){jp[a]=powi(a,j);jr[a]=jp[a]%mod;}
 for(uint64_t b=2;b<=km;b++){
 U v=powi(b,k);int vr=v%mod;
 uint64_t start=2;
 if(v<=old)start=upper_bound(jp.begin()+2,jp.end(),old-v)-jp.begin();
 if(start>jm)continue;
 visited+=jm-start+1;
 for(uint64_t a=start;a<=jm;a++){
 U u=jp[a];
 int sum=jr[a]+vr; if(sum>=mod)sum-=mod;
 int dif=jr[a]-vr;if(u<v)dif=-dif;if(dif<0)dif+=mod;
 auto check=[&](U w){
 if(w<(U(1)<<i)||w>L||max(max(u,v),w)<=old)return;
 uint64_t x=safe_root(w,i);
 if(powi(x,i)==w){hits++;if(gcd(a,b)==1){primitive++;cerr<<"primitive "<<i<<" "<<j<<" "<<k<<" "<<a<<" "<<b<<"\n";}}
 };
 if(ok[sum])check(u+v);
 if(ok[dif])check(u>v?u-v:v-u);
 }
 }
 }
 cout<<regs.size()<<" "<<pairs<<" "<<visited<<" "<<hits<<" "<<primitive<<"\n";
 return primitive!=0;
}
'''
def main():
    rr=list(regions())
    regstr=','.join('{'+','.join([str(i),str(j),str(k),f'"{L}"',f'"{old}"'])+'}' for i,j,k,L,old in rr)
    with tempfile.TemporaryDirectory() as td:
        source=Path(td)/'verify.cpp'
        exe=Path(td)/'verify'
        source.write_text(CPP.replace('REGS',regstr))
        subprocess.run(['c++','-O3','-std=c++17',str(source),'-o',str(exe)],check=True)
        subprocess.run([str(exe)],check=True)
        ctrl=Path(td)/'ctrl.cpp'; cexe=Path(td)/'ctrl'
        ctrl.write_text(CPP.replace('REGS','{2,3,5,"100000","0"}'))
        subprocess.run(['c++','-O3','-std=c++17',str(ctrl),'-o',str(cexe)],check=True)
        r=subprocess.run([str(cexe)],capture_output=True,text=True)
        assert r.returncode==1 and 'primitive 2 3 5 7 3' in r.stderr, 'positive control failed'
        print('positive control found 7^3 - 3^5 = 10^2')

if __name__=='__main__':main()
