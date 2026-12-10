import AbcBeale.Defs

/-!
# The polynomial case: here abc ⇒ Beal is a theorem

Over a field `k`, the Mason–Stothers theorem is the abc conjecture for `k[X]`, proved and in
Mathlib (`Polynomial.abc`). It has **no `ε` and no constant**:
`max deg ≤ deg rad(abc) − 1`. Feeding a Beal equation into it gives
`deg a + deg b + deg c ≤ s · (deg a + deg b + deg c − 1)` with `s = 1/x + 1/y + 1/z ≤ 1`,
which is impossible. So the analogue of "abc ⇒ Beal" holds outright for polynomials. Even
the signature `(3,3,3)` needs no separate argument.

Over `ℤ`, the same computation leaves `c ≤ K_ε · rad(abc)^(1+ε)`. The `ε` costs nothing,
since `s ≤ 11/12` leaves room. The unknown constant `K_ε` is the only thing standing between
"finitely many counterexamples" and "none".

Mathlib's `Polynomial.flt_catalan` (Baek–Lee) does the work; we specialise it to Beal's equation.
-/

namespace AbcBeale

open Polynomial

/-- **Beal's conjecture for polynomials.** Over any field `k`, if `a^x + b^y = c^z` with
`a, b, c` nonzero, `a, b` coprime, `x, y, z ≥ 3`, and `x, y, z` not divisible by the
characteristic, then `a, b, c` are all constants. -/
theorem polynomial_beal {k : Type*} [Field k] {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (chx : (x : k) ≠ 0) (chy : (y : k) ≠ 0) (chz : (z : k) ≠ 0)
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (heq : a ^ x + b ^ y = c ^ z) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have h1 : 3 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right _ hx
  have h2 : 3 * (z * x) ≤ y * (z * x) := Nat.mul_le_mul_right _ hy
  have h3 : 3 * (x * y) ≤ z * (x * y) := Nat.mul_le_mul_right _ hz
  have hineq : y * z + z * x + x * y ≤ x * y * z := by nlinarith [h1, h2, h3]
  refine Polynomial.flt_catalan (u := (1 : k)) (v := 1) (w := -1) (by omega) (by omega)
    (by omega) hineq chx chy chz ha hb hc hab one_ne_zero one_ne_zero
    (neg_ne_zero.mpr one_ne_zero) ?_
  simp only [map_one, map_neg, one_mul, neg_mul]
  linear_combination heq

/-- **No polynomial family of Beal counterexamples.** Over `ℚ` (characteristic 0) there is no
non-constant coprime identity `F^x + G^y = H^z` with `x, y, z ≥ 3`. In particular a
hypothetical integer counterexample can never sit inside a polynomial family, so this
simplest way of turning one counterexample into infinitely many abc exceptions cannot work. -/
theorem no_polynomial_beal_family {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    {F G H : ℚ[X]} (hF : F ≠ 0) (hG : G ≠ 0) (hH : H ≠ 0) (hFG : IsCoprime F G)
    (heq : F ^ x + G ^ y = H ^ z) :
    F.natDegree = 0 ∧ G.natDegree = 0 ∧ H.natDegree = 0 :=
  polynomial_beal hx hy hz (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega)) hF hG hH hFG heq

/-- **The characteristic hypothesis is necessary.** In characteristic `p`, Frobenius gives
`X^p + 1^y = (X + 1)^p`: a coprime, non-constant solution with exponents `(p, y, p)`. -/
theorem polynomial_beal_fails_in_char_p (p : ℕ) [Fact p.Prime] (y : ℕ) :
    (X : (ZMod p)[X]) ^ p + (1 : (ZMod p)[X]) ^ y = (X + 1) ^ p ∧
      IsCoprime (X : (ZMod p)[X]) 1 ∧ (X : (ZMod p)[X]).natDegree = 1 := by
  refine ⟨?_, isCoprime_one_right, natDegree_X⟩
  rw [add_pow_char]
  simp only [one_pow]

end AbcBeale
