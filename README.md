# abc ⇒ Beal?

**Question.** Assuming the abc conjecture, can we prove Beal's conjecture?

**Short answer.** Not all the way, and not from abc alone. This repository proves (in Lean 4 + Mathlib, with no `sorry`) the strongest version that *can* be proved and pins down exactly where the full implication stops.

| Result | Status | Lean |
|---|---|---|
| abc ⇒ only finitely many Beal counterexamples | **proved** | `abc_implies_finitely_many_beal_counterexamples` |
| Explicit form: if `c ≤ K·rad(abc)^(13/12)` always, every counterexample has `C^z ≤ K^144` | **proved** | `bound_of_ABCAt` |
| If `c < rad(abc)^2` always, Beal holds for all `x, y, z ≥ 6` (and whenever `1/x+1/y+1/z ≤ 1/2`) | **proved** | `beal_of_rad_sq`, `sig_gt_of_ABCUniform` |
| Under the explicit abc *statement* released by L. Alpöge on 7 Dec 2026, every counterexample has `C^z ≤ (2^2^2^222)^144` | **proved** (conditional on that unproved statement) | `bound_of_ABCAlpoge` |
| No uniform abc exponent `≤ 13/8` is true (Reyssat's triple), so the "uniform" route cannot reach signatures like `(3,3,z)`, `(3,4,4)`, `(4,4,4)` | **proved** | `not_ABCUniform_13_8` |
| abc is unchanged when any finite set of triples is exempted, so it can never exclude finitely many leftover cases by itself | **proved** | `ABC_iff_ABC_away` |
| If abc is true, "abc ⇒ Beal" is *logically equivalent* to Beal | **proved** (trivially) | `implication_iff_beal` |
| abc ⇒ Beal (no counterexamples at all) | **open**: equivalent to proving Beal's conjecture | — |

So the honest summary is: **abc ⇒ "Beal has at most finitely many counterexamples, all below an explicit height."** The jump from "finitely many" to "none" is exactly Beal's conjecture itself, and abc has no way to make it.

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

## 5. Why "finitely many" cannot become "none" using abc alone

* **abc is blind to finite sets.** For any finite set `F` of triples, abc is *equivalent* to abc with `F` exempted (`ABC_iff_ABC_away`): just enlarge the constant. Section 2 leaves a finite set of possible counterexamples, and abc by itself has nothing to say about any finite set.
* **So something else must do the work.** To finish, one would need one of:
  1. **A lifting construction:** turn one primitive solution of `A^x + B^y = C^z` into infinitely many abc triples of quality `≥ 1 + δ`. Within a single signature this is impossible: Darmon and Granville (1995) proved each signature with `s < 1` has only finitely many primitive solutions, unconditionally. Across signatures, no such construction is known.
  2. **An explicit abc constant small enough to search below**, e.g. a proved `K` of everyday size for `ε = 1/12`. The only explicit constant on the table is the tower above.
  3. **A direct proof of Beal**, at least below the abc bound: the modular method signature by signature, or something new.
* **Logically:** if abc is true, then `(abc ⇒ Beal) ⇔ Beal` (`implication_iff_beal`). With abc now claimed as a theorem, "prove abc ⇒ Beal" and "prove Beal" are the same task, the $1,000,000 AMS Beal Prize problem.

## 6. Lean files

| File | Contents |
|---|---|
| `AbcBeale/Defs.lean` | `rad`, `ABCAt`, `ABC`, `ABCReal`, `ABCUniform`, `IsBealCounterexample`, `Beal`, `ABCAlpoge` |
| `AbcBeale/Lemmas.lean` | coprimality, radical lemmas, `key_pow_lt`, signature bounds, FLT3 case |
| `AbcBeale/Finiteness.lean` | explicit bound `C^z ≤ K^144`, real-to-ℕ abc, finiteness theorems, Alpöge bound |
| `AbcBeale/Uniform.lean` | uniform-exponent theorem, `c < rad²` ⇒ Beal for `x,y,z ≥ 6`, Reyssat refutation of `λ = 13/8` |
| `AbcBeale/Barriers.lean` | abc is blind to finite sets; `(ABC → Beal) ↔ Beal` under ABC |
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
* Mathlib: `fermatLastTheoremThree` (FLT for exponent 3).

---

Repository: Blake A. Myers. Proofs and Lean formalization written with Claude (Anthropic), December 2026.
