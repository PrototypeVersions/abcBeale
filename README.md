# abc ⇒ Beal?

**Question.** Assuming the abc conjecture, can we prove Beal's conjecture?

**Short answer.** Not all the way. This repository proves (in Lean 4 + Mathlib, with no `sorry`) what abc gives directly, proves the full implication in the polynomial setting where abc is a theorem, and pins down what any proof over the integers would still have to supply.

| Result | Status | Lean |
|---|---|---|
| abc ⇒ only finitely many Beal counterexamples | **proved** | `abc_implies_finitely_many_beal_counterexamples` |
| Explicit form: if `c ≤ K·rad(abc)^(13/12)` always, every counterexample has `C^z ≤ K^144` | **proved** | `bound_of_ABCAt` |
| If `c < rad(abc)^2` always, Beal holds for all `x, y, z ≥ 6` (and whenever `1/x+1/y+1/z ≤ 1/2`) | **proved** | `beal_of_rad_sq`, `sig_gt_of_ABCUniform` |
| Under the explicit abc *statement* released by L. Alpöge on 7 Dec 2026, every counterexample has `C^z ≤ (2^2^2^222)^144` | **proved** (conditional on that unproved statement) | `bound_of_ABCAlpoge` |
| No uniform abc exponent `≤ 13/8` is true (Reyssat's triple), so the "uniform" route cannot reach signatures like `(3,3,z)`, `(3,4,4)`, `(4,4,4)` | **proved** | `not_ABCUniform_13_8` |
| abc is unchanged when any finite set of triples is exempted, so a proof that uses abc only through its finiteness statement cannot exclude the leftover cases | **proved** | `ABC_iff_ABC_away` |
| Over any field of characteristic 0 (or not dividing the exponents), Beal holds for polynomials: abc ⇒ Beal is a theorem in `k[X]` | **proved** | `polynomial_beal` |
| No non-constant polynomial family of Beal solutions exists over ℚ, so a counterexample cannot be deformed into one | **proved** | `no_polynomial_beal_family` |
| In characteristic `p`, `X^p + 1 = (X+1)^p` is a polynomial counterexample | **proved** | `polynomial_beal_fails_in_char_p` |
| If abc is true, "abc ⇒ Beal" is *logically equivalent* to Beal | **proved** (trivially) | `implication_iff_beal` |
| abc ⇒ Beal (no counterexamples at all) | **open**. If abc is true, this has the same truth value as Beal itself | — |

So the honest summary is: **abc ⇒ "Beal has at most finitely many counterexamples, all below a height fixed by the abc constant."** Getting from "finitely many" to "none" needs an extra ingredient (Section 5). This is a limit on one proof strategy, not a proof that the implication is unprovable.

---

## 1. Statements

**Beal's conjecture.** If `A^x + B^y = C^z` with positive integers `A, B, C` and `x, y, z ≥ 3`, then `A, B, C` have a common prime factor.

**abc conjecture.** For every `ε > 0` there is `K_ε` such that every coprime `a + b = c` has `c ≤ K_ε · rad(abc)^(1+ε)`, where `rad(n)` is the product of the distinct primes dividing `n`.

In Lean everything is over `ℕ`. Taking `ε = 1/(n+1)` and raising to the power `n+1` gives the fraction-free form `c^(n+1) ≤ K^(n+1) · rad(abc)^(n+2)` (`ABCAt n K`). `ABC_of_ABCReal` proves that the textbook real-`ε` form implies this one.

## 2. The proof that abc gives finiteness

Take a counterexample and put `a = A^x`, `b = B^y`, `c = C^z`, `s = 1/x + 1/y + 1/z`.

**Step 1 (coprime).** A prime dividing `A` and `B` would divide `A^x + B^y = C^z`, hence `C`. So `gcd(A, B) = 1` and `(a, b, c)` is a coprime abc triple. (`IsBealCounterexample.coprime`)

**Step 2 (the radical is small).** Exponents don't change the radical, so `rad(abc) = rad(ABC) ≤ ABC`. Since `A^x < c`, `B^y < c` and `C^z = c`, we get `A < c^(1/x)`, `B < c^(1/y)`, `C = c^(1/z)`, so

  `rad(abc) < c^s`.  (In Lean, fraction-free: `(ABC)^(xyz) < c^(xy+yz+zx)`, `key_pow_lt`.)

**Step 3 (the signature).** For `x, y, z ≥ 3` other than `(3,3,3)`, `s ≤ 1/3 + 1/3 + 1/4 = 11/12`. (`sig_le`) The case `(3,3,3)` is Fermat's Last Theorem for cubes (Euler), which Mathlib has (`fermatLastTheoremThree`).

**Step 4 (squeeze).** Apply abc with `ε = 1/12`:

  `c ≤ K · rad(abc)^(13/12) < K · c^(11/12 · 13/12) = K · c^(143/144)`,

so `c^(1/144) < K`, i.e. **`C^z ≤ K^144`**. Every counterexample has `A^x, B^y < C^z ≤ K^144`. That leaves finitely many triples `(A^x, B^y, C^z)`, and, for bases `A, B ≥ 2`, finitely many 6-tuples `(A, B, C, x, y, z)`. (Bases equal to 1 lead to `1 + B^y = C^z`, which Mihăilescu's theorem (Catalan) rules out for exponents ≥ 2 except `1 + 2^3 = 3^2`. That theorem is not in Mathlib, so the Lean 6-tuple statement assumes `A, B ≥ 2`. The statement about triples of powers needs no such assumption.)

## 3. Uniform exponents settle whole families

If `c < rad(abc)^λ` held for *every* coprime triple with one fixed `λ` and no constant, Step 2 gives `c < rad^λ < c^(sλ)`, so every counterexample needs `s > 1/λ`. With `λ = 2` (the conjecture `c < rad(abc)^2`), **Beal holds for every signature with `1/x+1/y+1/z ≤ 1/2`**, which includes all `x, y, z ≥ 6`.

But the Reyssat triple `2 + 3^10·109 = 23^5` has `rad = 15042` and quality `log c / log rad ≈ 1.6299`. So `c < rad^λ` is **false** for every `λ ≤ 1.6299`; Lean checks `λ = 13/8`. The uniform route can therefore never reach a signature with `s > 8/13`. Up to order, those are:

| `(x, y)` | `z` |
|---|---|
| (3, 3) | every `z ≥ 4` |
| (3, 4) | 4 … 31 |
| (3, 5) | 5 … 12 |
| (3, 6) | 6 … 8 |
| (3, 7) | 7 |
| (4, 4) | 4 … 8 |
| (4, 5) | 5, 6 |

For these, only the ε-version of abc helps, and the ε-version only gives finiteness.

## 4. The explicit constant announced on 7 December 2026

On 7 Dec 2026 Levent Alpöge announced, with an unnamed collaborator and Claude, a proof of abc and related conjectures, and released 41 Lean *statements* whose proofs are all `sorry`. The file `AbcInequalityRationals.lean` states abc over ℚ with an explicit constant:

  `c ≤ K_n · rad(abc)^(1 + 1/(n+1))`, with `K_n = 2^2^2^(12n+90)`.

(`ABCAlpoge` in `Defs.lean` transcribes this inequality from published descriptions of the file, e.g. M. Rubinstein's page linked below. The archive itself could not be downloaded from the build environment.) Taking `n = 11` in Section 2 gives (`bound_of_ABCAlpoge`):

  **every Beal counterexample has `C^z ≤ (2^2^2^222)^144`.**

So *if* that statement is proved, Beal becomes a finite check. That is genuinely new: it would make Beal decidable. The check is physically impossible, though. The bound has about `10^(2.03 × 10^66)` decimal digits; even the *number of digits* has about `2 × 10^66` digits.

Status (10 Dec 2026): the November 20 Riemann Hypothesis proof was released with Lean proofs that were independently checked. The abc proof has **not** been released; only statements are public.

## 5. What a proof of "abc ⇒ Beal" would still need

* **abc is blind to finite sets.** For any finite set `F` of triples, abc is *equivalent* to abc with `F` exempted (`ABC_iff_ABC_away`): just enlarge the constant. So an argument that applies abc's inequality only to the counterexample's own triple, as Section 2 does, can never get past "finitely many". This is a limit on that strategy, **not** an independence result: the implication could still be provable by an argument that uses the arithmetic of a counterexample more cleverly.
* **What could do the work.** A proof would need one of:
  1. **An amplification:** turn one primitive solution of `A^x + B^y = C^z` into infinitely many coprime triples of quality `≥ 1 + δ` for one fixed `δ > 0`. Ordinary abc forbids that, so such a construction would prove the implication. Routes checked so far:
     * *within one signature*: impossible, since Darmon and Granville (1995) proved each signature with `s < 1` has only finitely many primitive solutions, unconditionally;
     * *polynomial families*: impossible (`no_polynomial_beal_family`, Section 6);
     * *Belyi maps (Elkies' route from abc to Mordell)*: a single rational point gives one triple per Belyi map, and the main-term quality `1 + (2g−2)/(d+2−2g)` tends to 1 as the degree `d` grows, so there is no fixed `δ`;
     * *exponential lifts* `a^ℓ + b·F_ℓ = c^ℓ`: every prime of `F_ℓ` is new, and nothing forces `F_ℓ` to be powerful (worked out in the sibling repository `abc__Beale`, §5).
  2. **An explicit abc constant small enough to search below**, e.g. a proved `K` of everyday size for `ε = 1/12`. The only explicit constant on the table is the tower above.
  3. **A direct proof of Beal**, at least below the abc bound: the modular method signature by signature, or something new.
* **Logically:** if abc is true, then `(abc ⇒ Beal) ⇔ Beal` (`implication_iff_beal`). So once abc is proved, as Alpöge now claims, any proof of the implication becomes a proof of Beal's conjecture (the $1,000,000 AMS Beal Prize problem), and conversely.

## 6. The polynomial case: where abc ⇒ Beal is a theorem

Over a field `k`, the abc conjecture is a theorem: the Mason–Stothers theorem (in Mathlib as `Polynomial.abc`). It has **no ε and no constant**. For coprime polynomials with `a^x + b^y = c^z`, each of `x·deg a`, `y·deg b`, `z·deg c` is at most `deg a + deg b + deg c − 1`, so

  `deg a + deg b + deg c ≤ s · (deg a + deg b + deg c − 1)`, with `s = 1/x + 1/y + 1/z ≤ 1`,

which is impossible unless everything is constant. `polynomial_beal` records this (via Mathlib's `Polynomial.flt_catalan` by Baek and Lee): **for polynomials, abc ⇒ Beal holds outright**, and even the signature `(3,3,3)` needs no separate argument. The characteristic hypothesis is necessary: in characteristic `p`, Frobenius gives `X^p + 1^y = (X+1)^p` (`polynomial_beal_fails_in_char_p`).

Comparing the two settings shows where the integer case gets stuck. Over ℤ, Section 2 runs the same computation and lands on `c ≤ K_ε · rad(abc)^(1+ε)`. The `ε` costs nothing, because `s ≤ 11/12` leaves room. **The unknown constant `K_ε` is the only obstruction**: if `c ≤ rad(abc)^(1+ε)` held with constant 1 for some `ε < 1/11`, the integer argument would be complete. Over ℤ that is false (Reyssat's triple, Section 3), so the constant cannot be dropped.

## 7. Related work in the sibling repositories

Two companion investigations (`PrototypeVersions/abc_Beale`, `PrototypeVersions/abc__Beale`) push the integer side further, using published classifications of individual signatures and large computations:

* after excluding the solved signatures, every remaining counterexample has `1/x+1/y+1/z ≤ 71/105`, so its abc quality exceeds `105/71`;
* any counterexample satisfies `c > 16384 · rad(abc)^(5/4)` (finite search over 5.7 billion base pairs, two independent verifiers), and none occurs among the 241 known high-quality abc triples;
* a counterexample with two cubes yields a second, auxiliary abc triple of quality above `1.999999991`;
* hence "every coprime sum of quality above `105/71` has `c ≤ 16384 · rad(abc)^(5/4)`" would imply Beal.

That last hypothesis is an explicit form of abc far stronger than anything proved or announced. Alpöge's announced constant is a triple tower.

## 8. Lean files

| File | Contents |
|---|---|
| `AbcBeale/Defs.lean` | `rad`, `ABCAt`, `ABC`, `ABCReal`, `ABCUniform`, `IsBealCounterexample`, `Beal`, `ABCAlpoge` |
| `AbcBeale/Lemmas.lean` | coprimality, radical lemmas, `key_pow_lt`, signature bounds, FLT3 case |
| `AbcBeale/Finiteness.lean` | explicit bound `C^z ≤ K^144`, real-to-ℕ abc, finiteness theorems, Alpöge bound |
| `AbcBeale/Uniform.lean` | uniform-exponent theorem, `c < rad²` ⇒ Beal for `x,y,z ≥ 6`, Reyssat refutation of `λ = 13/8` |
| `AbcBeale/Barriers.lean` | abc is blind to finite sets; `(ABC → Beal) ↔ Beal` under ABC |
| `AbcBeale/Polynomial.lean` | Beal for polynomials from Mason–Stothers; no polynomial families; characteristic-`p` counterexample |
| `scripts/Axioms.lean` | `#print axioms` for the main theorems (CI fails if `sorryAx` appears) |

Build locally:

```bash
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

Lean `v4.36.0`, Mathlib `v4.36.0`. GitHub Actions builds every push.

## References

* R. D. Mauldin, *A generalization of Fermat's Last Theorem: the Beal conjecture and prize problem*, Notices AMS 44 (1997).
* H. Darmon, A. Granville, *On the equations z^m = F(x, y) and Ax^p + By^q = Cz^r*, Bull. LMS 27 (1995): finitely many primitive solutions for each fixed signature with `1/p + 1/q + 1/r < 1`.
* P. Mihăilescu, *Primary cyclotomic units and a proof of Catalan's conjecture*, J. reine angew. Math. 572 (2004).
* A. Granville, T. J. Tucker, *It's as easy as abc*, Notices AMS 49 (2002).
* L. Alpöge, announcement and `statements_only` archive (7 Dec 2026); description of the 41 files by M. Rubinstein: <https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/>.
* Mathlib: `fermatLastTheoremThree` (FLT for exponent 3); `Polynomial.abc` and `Polynomial.flt_catalan` (J. Baek, S. Lee).
* N. D. Elkies, *ABC implies Mordell*, IMRN 1991, no. 7.

---

Repository: Blake A. Myers. Proofs and Lean formalization written with Claude (Anthropic), December 2026.
