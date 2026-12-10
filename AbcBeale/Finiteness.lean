import AbcBeale.Lemmas

/-!
# What abc *does* give: an explicit bound, hence finitely many counterexamples

Main results:

* `bound_of_ABCAt` — if the abc inequality holds at exponent `1 + 1/12` with constant `K`,
  every Beal counterexample has `A^x < C^z`, `B^y < C^z` and `C^z ≤ K^144`.
* `ABC_of_ABCReal` — the textbook (real `ε`) abc conjecture implies the `ℕ` form used here.
* `finite_values_of_ABCReal` — abc ⇒ only finitely many triples `(A^x, B^y, C^z)` come
  from Beal counterexamples.
* `finite_counterexamples_of_ABCReal` — abc ⇒ only finitely many counterexamples
  `(A, B, C, x, y, z)` with `A, B ≥ 2`. (Bases equal to 1 would need Mihăilescu's theorem,
  which is not in Mathlib; see the README.)
* `bound_of_ABCAlpoge` — under the explicit abc statement released on 7 Dec 2026,
  every counterexample has `C^z ≤ (2^2^2^222)^144`.
-/

namespace AbcBeale

/-- The core inequality. If abc holds at exponent `1 + 1/(n+1)` with constant `K`, then
any Beal counterexample, with `c = C^z`, satisfies
`c^((n+1)·xyz) ≤ K^((n+1)·xyz) · c^((n+2)·(xy+yz+zx))`. -/
theorem counterexample_ineq {n K A B C x y z : ℕ} (habc : ABCAt n K)
    (h : IsBealCounterexample A B C x y z) :
    (C ^ z) ^ ((n + 1) * (x * y * z)) ≤
      K ^ ((n + 1) * (x * y * z)) * (C ^ z) ^ ((n + 2) * (x * y + y * z + z * x)) := by
  have hcop : Nat.Coprime (A ^ x) (B ^ y) := Nat.Coprime.pow x y h.coprime
  obtain ⟨hA, hB, hC, hx, hy, hz, heq, -⟩ := h
  have h1 := habc (A ^ x) (B ^ y) (C ^ z) (pow_pos hA x) (pow_pos hB y) heq hcop
  have hrad : rad (A ^ x * B ^ y * C ^ z) ≤ A * B * C := by
    rw [rad_pow_mul_pow_mul_pow hA.ne' hB.ne' hC.ne' (by omega) (by omega) (by omega)]
    exact rad_le_self (Nat.mul_pos (Nat.mul_pos hA hB) hC)
  have h2 : (C ^ z) ^ (n + 1) ≤ K ^ (n + 1) * (A * B * C) ^ (n + 2) :=
    h1.trans (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hrad _))
  have hkey := key_pow_lt hA hB hC (by omega) (by omega) (by omega) heq
  calc (C ^ z) ^ ((n + 1) * (x * y * z)) = ((C ^ z) ^ (n + 1)) ^ (x * y * z) := by
        rw [pow_mul]
    _ ≤ (K ^ (n + 1) * (A * B * C) ^ (n + 2)) ^ (x * y * z) := Nat.pow_le_pow_left h2 _
    _ = K ^ ((n + 1) * (x * y * z)) * ((A * B * C) ^ (x * y * z)) ^ (n + 2) := by ring
    _ ≤ K ^ ((n + 1) * (x * y * z)) * ((C ^ z) ^ (x * y + y * z + z * x)) ^ (n + 2) :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hkey.le _)
    _ = K ^ ((n + 1) * (x * y * z)) * (C ^ z) ^ ((n + 2) * (x * y + y * z + z * x)) := by
        ring

/-- **Explicit bound.** If abc holds at exponent `1 + 1/12` with constant `K`, every Beal
counterexample satisfies `A^x < C^z`, `B^y < C^z` and `C^z ≤ K^144`.

(The exponent 144 comes from the worst signature `(3,3,4)`: there
`1/x + 1/y + 1/z = 11/12`, so `c ≥ rad^(12/11)`, against `c ≤ K · rad^(13/12)`.) -/
theorem bound_of_ABCAt {K A B C x y z : ℕ} (habc : ABCAt 11 K)
    (h : IsBealCounterexample A B C x y z) :
    A ^ x < C ^ z ∧ B ^ y < C ^ z ∧ C ^ z ≤ K ^ 144 := by
  have hineq := counterexample_ineq habc h
  have hne := h.not_333
  obtain ⟨hA, hB, hC, hx, hy, hz, heq, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← heq]; exact Nat.lt_add_of_pos_right (pow_pos hB y)
  · rw [← heq, add_comm]; exact Nat.lt_add_of_pos_right (pow_pos hA x)
  have hsig := sig_le hx hy hz hne
  have hP0 : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hc0 : 0 < C ^ z := pow_pos hC z
  generalize x * y + y * z + z * x = S at hineq hsig
  generalize x * y * z = P at hineq hsig hP0
  generalize C ^ z = c at hineq hc0 ⊢
  have hineq' : c ^ (12 * P) ≤ K ^ (12 * P) * c ^ (13 * S) := hineq
  obtain ⟨d, hd⟩ : ∃ d, 12 * P = 13 * S + d := ⟨12 * P - 13 * S, by omega⟩
  have hd144 : 12 * P ≤ 144 * d := by omega
  have hd0 : 0 < d := by omega
  -- cancel `c^(13 S)`
  have hcd : c ^ d ≤ K ^ (12 * P) := by
    have e1 : c ^ (12 * P) = c ^ (13 * S) * c ^ d := by rw [hd, pow_add]
    have e2 : K ^ (12 * P) * c ^ (13 * S) = c ^ (13 * S) * K ^ (12 * P) := mul_comm _ _
    rw [e1, e2] at hineq'
    exact Nat.le_of_mul_le_mul_left hineq' (pow_pos hc0 _)
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · subst hK0
      rw [zero_pow (by omega)] at hcd
      exact absurd (lt_of_lt_of_le (pow_pos hc0 d) hcd) (lt_irrefl 0)
    · exact hK0
  have hcd' : c ^ d ≤ (K ^ 144) ^ d := by
    rw [← pow_mul]
    exact hcd.trans (Nat.pow_le_pow_right hK hd144)
  by_contra hlt
  push_neg at hlt
  exact absurd hcd' (not_le.mpr (Nat.pow_lt_pow_left hlt hd0.ne'))

/-- The textbook abc conjecture (real `ε`, real constant) implies the `ℕ` form `ABC`. -/
theorem ABC_of_ABCReal (h : ABCReal) : ABC := by
  intro n
  obtain ⟨K, hK⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨⌈max K 1⌉₊, fun a b c ha hb habc hcop => ?_⟩
  have h1 := hK a b c ha hb habc hcop
  have hr : (0 : ℝ) ≤ (rad (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hK1 : K ≤ (⌈max K 1⌉₊ : ℝ) := (le_max_left K 1).trans (Nat.le_ceil _)
  have h2 : (c : ℝ) ≤ (⌈max K 1⌉₊ : ℝ) * (rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    h1.trans (mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg hr _))
  have h3 := pow_le_pow_left₀ (Nat.cast_nonneg c) h2 (n + 1)
  have h4 : ((rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) ^ (n + 1) =
      (rad (a * b * c) : ℝ) ^ (n + 2) := by
    rw [← Real.rpow_natCast ((rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) (n + 1),
      ← Real.rpow_mul hr]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have e : (1 + 1 / ((n : ℝ) + 1)) * (((n + 1 : ℕ)) : ℝ) = (((n + 2 : ℕ)) : ℝ) := by
      push_cast
      field_simp
      try ring
    rw [e, Real.rpow_natCast]
  rw [mul_pow, h4] at h3
  exact_mod_cast h3

/-- Every Beal counterexample is bounded, given abc in the `ℕ` form. -/
theorem exists_bound_of_ABC (habc : ABC) :
    ∃ M : ℕ, ∀ A B C x y z : ℕ, IsBealCounterexample A B C x y z →
      A ^ x < C ^ z ∧ B ^ y < C ^ z ∧ C ^ z ≤ M := by
  obtain ⟨K, hK⟩ := habc 11
  exact ⟨K ^ 144, fun A B C x y z h => bound_of_ABCAt hK h⟩

/-- **abc ⇒ finitely many Beal counterexamples (as triples of powers).**
Only finitely many triples `(A^x, B^y, C^z)` arise from counterexamples to Beal. -/
theorem finite_values_of_ABC (habc : ABC) :
    {t : ℕ × ℕ × ℕ | ∃ A B C x y z : ℕ,
      IsBealCounterexample A B C x y z ∧ t = (A ^ x, B ^ y, C ^ z)}.Finite := by
  obtain ⟨M, hM⟩ := exists_bound_of_ABC habc
  refine (Finset.range (M + 1) ×ˢ Finset.range (M + 1) ×ˢ Finset.range (M + 1)).finite_toSet.subset
    ?_
  rintro t ⟨A, B, C, x, y, z, h, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hM A B C x y z h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_coe,
    Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, by omega⟩

/-- **abc ⇒ finitely many Beal counterexamples (as 6-tuples), for bases `A, B ≥ 2`.**
If `A, B ≥ 2` then also `C ≥ 2`, and all six numbers are at most the bound. -/
theorem finite_counterexamples_of_ABC (habc : ABC) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
      IsBealCounterexample t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2}.Finite := by
  obtain ⟨M, hM⟩ := exists_bound_of_ABC habc
  refine (Finset.range (M + 1) ×ˢ Finset.range (M + 1) ×ˢ Finset.range (M + 1) ×ˢ
    Finset.range (M + 1) ×ˢ Finset.range (M + 1) ×ˢ Finset.range (M + 1)).finite_toSet.subset ?_
  rintro ⟨A, B, C, x, y, z⟩ ⟨hA2, hB2, h⟩
  change 2 ≤ A at hA2
  change 2 ≤ B at hB2
  change IsBealCounterexample A B C x y z at h
  obtain ⟨h1, h2, h3⟩ := hM A B C x y z h
  obtain ⟨hA, hB, hC, hx, hy, hz, heq, -⟩ := h
  have hC2 : 2 ≤ C := by
    by_contra hC1
    have hC1' : C = 1 := by omega
    rw [hC1', one_pow] at heq
    have := pow_pos hA x
    have := pow_pos hB y
    omega
  have hAx : A ≤ A ^ x := Nat.le_self_pow (by omega) A
  have hBy : B ≤ B ^ y := Nat.le_self_pow (by omega) B
  have hCz : C ≤ C ^ z := Nat.le_self_pow (by omega) C
  have hxA : x < A ^ x := Nat.lt_pow_self (by omega)
  have hyB : y < B ^ y := Nat.lt_pow_self (by omega)
  have hzC : z < C ^ z := Nat.lt_pow_self (by omega)
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_coe,
    Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Headline theorem.** The (textbook) abc conjecture implies that there are only
finitely many counterexamples to Beal's conjecture: finitely many triples of powers
`(A^x, B^y, C^z)`, and finitely many 6-tuples `(A, B, C, x, y, z)` with `A, B ≥ 2`. -/
theorem abc_implies_finitely_many_beal_counterexamples (h : ABCReal) :
    {t : ℕ × ℕ × ℕ | ∃ A B C x y z : ℕ,
      IsBealCounterexample A B C x y z ∧ t = (A ^ x, B ^ y, C ^ z)}.Finite ∧
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
      IsBealCounterexample t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2}.Finite :=
  ⟨finite_values_of_ABC (ABC_of_ABCReal h), finite_counterexamples_of_ABC (ABC_of_ABCReal h)⟩

/-- **The explicit version.** Under the explicit abc inequality stated (without proof) in
Alpöge's `AbcInequalityRationals.lean` (7 Dec 2026), every Beal counterexample satisfies
`C^z ≤ (2^2^2^222)^144`. So Beal would be reduced to a finite check, but the bound has
about `10^(2·10^66)` binary digits, far beyond any computation. -/
theorem bound_of_ABCAlpoge (h : ABCAlpoge) {A B C x y z : ℕ}
    (hc : IsBealCounterexample A B C x y z) :
    C ^ z ≤ tower3 222 ^ 144 := by
  have h11 : ABCAt 11 (tower3 222) := by
    have e : 12 * 11 + 90 = 222 := by norm_num
    have := h 11
    rw [e] at this
    exact this
  exact (bound_of_ABCAt h11 hc).2.2

end AbcBeale
