# Search program for Theorem 6.3

`beal_search.py` proves the finite part of Theorem 6.3 of `paper/abc_beal_note.tex`: every primitive Beal solution satisfies `C^z > 24000 rad(ABC)^(5/4)`, given the published signature classifications in Proposition 6.1.

```bash
python3 beal_search.py          # K = 24000 by default; needs a C++17 compiler with unsigned __int128
```

Expected output (about 70 seconds on one core):

```
151 5956975368 5956975368 82 0
positive control found 7^3 - 3^5 = 10^2
```

The columns are: exponent triples searched, base pairs in the rectangles, base pairs visited, exact power equalities, primitive equalities. The last must be 0. The positive control runs the same code on the pattern (2,3,5) and must find `7^3 - 3^5 = 10^2`.

How it works: for each sorted reduced triple `i <= j <= k` not settled in the literature, the largest admissible height `L` comes from inequality (3) of the paper, computed with exact integers. Every pair of `j`-th and `k`-th powers up to `L` is enumerated, and both `m^j + n^k` and `|m^j - n^k|` are tested for being an exact `i`-th power. A residue test only discards impossible candidates; all decisions use exact integer arithmetic.

The program is adapted from `verify_exact_extension.py` in `PrototypeVersions/abc_BealeChat2`, with every region searched in full, so it does not depend on any earlier computation. Independent implementations in `abc__Beale` (constant 2^14) and `abc_BealeChat` (constant 23200) reach the same conclusion for their constants.
