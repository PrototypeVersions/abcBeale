import Mathlib

/-!
# Definitions: the abc conjecture and Beal's conjecture

Everything is stated over `ℕ`. The abc inequality `c ≤ K · rad(abc)^(1 + 1/(n+1))`
is cleared of its fractional exponent by raising both sides to the power `n + 1`:

  `c^(n+1) ≤ K^(n+1) · rad(abc)^(n+2)`.

Since `1/(n+1)` can be made smaller than any `ε > 0`, "for every `n` there is a `K`"
is the usual abc conjecture. `AbcBeale.ABC_of_ABCReal` (in `Finiteness.lean`) proves
that the textbook real-exponent formulation implies this one, so nothing is lost.
-/

namespace AbcBeale

/-- The radical of `n`: the product of the distinct primes dividing `n`
(with `rad 0 = 1`, which never matters below). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The abc inequality at exponent `1 + 1/(n+1)` with constant `K`:
for all coprime positive `a + b = c`, `c^(n+1) ≤ K^(n+1) · rad(abc)^(n+2)`. -/
def ABCAt (n K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ (n + 1) ≤ K ^ (n + 1) * rad (a * b * c) ^ (n + 2)

/-- **The abc conjecture** (Oesterlé–Masser): for every `n` there is a constant `K`
with `c ≤ K · rad(abc)^(1 + 1/(n+1))` for all coprime `a + b = c`. -/
def ABC : Prop := ∀ n : ℕ, ∃ K : ℕ, ABCAt n K

/-- The textbook form of the abc conjecture, with a real `ε` and a real constant. -/
def ABCReal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- A **uniform** abc inequality with exponent `p/q`: `c < rad(abc)^(p/q)` for every coprime
triple, written as `c^q < rad(abc)^p`. (Example: `ABCUniform 2 1` is the conjecture
`c < rad(abc)^2`.) -/
def ABCUniform (p q : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → c ^ q < rad (a * b * c) ^ p

/-- A counterexample to Beal's conjecture: `A^x + B^y = C^z` in positive integers with
`x, y, z ≥ 3` and no prime dividing all of `A`, `B`, `C`. -/
def IsBealCounterexample (A B C x y z : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ z ∧ A ^ x + B ^ y = C ^ z ∧
    ¬ ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

/-- **Beal's conjecture.** -/
def Beal : Prop := ∀ A B C x y z : ℕ, ¬ IsBealCounterexample A B C x y z

/-- `tower3 m = 2^(2^(2^m))`. Marked irreducible so that nothing ever tries to evaluate it. -/
@[irreducible] def tower3 (m : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ m

/-- The explicit abc inequality in the statement `AbcInequalityRationals.lean` released by
L. Alpöge on 7 December 2026 (statement only; its proof has not been released):
for every `n`, `c ≤ K_n · rad(abc)^(1 + 1/(n+1))` with `K_n = 2^2^2^(12n+90)`. -/
def ABCAlpoge : Prop := ∀ n : ℕ, ABCAt n (tower3 (12 * n + 90))

end AbcBeale
