import AbcBeale.Lemmas

/-!
# Uniform-exponent abc: whole signature classes at once

If `c < rad(abc)^λ` held for **every** coprime triple with one fixed exponent `λ = p/q`
(no constant at all), then no Beal counterexample could have `1/x + 1/y + 1/z ≤ 1/λ`.
For `λ = 2` (the conjecture `c < rad(abc)^2`) this settles every signature with
`x, y, z ≥ 6`.

The Reyssat triple `2 + 3^10·109 = 23^5` has quality `≈ 1.6299`, so no uniform exponent
`λ ≤ 13/8` is true (`not_ABCUniform_13_8`). The uniform route therefore can never reach the
signatures with `1/x + 1/y + 1/z > 8/13 ≈ 0.615`, such as `(3,3,z)` for every `z`, `(3,4,4)`
or `(4,4,4)`. Those need the ε-dependent constants, see `Finiteness.lean` and `Barriers.lean`.
-/

namespace AbcBeale

/-- If `c^q < rad(abc)^p` for every coprime triple, then every Beal counterexample has
`q·xyz < p·(xy+yz+zx)`, i.e. `1/x + 1/y + 1/z > q/p`. -/
theorem sig_gt_of_ABCUniform {p q A B C x y z : ℕ} (habc : ABCUniform p q)
    (h : IsBealCounterexample A B C x y z) :
    q * (x * y * z) < p * (x * y + y * z + z * x) := by
  have hcop : Nat.Coprime (A ^ x) (B ^ y) := Nat.Coprime.pow x y h.coprime
  obtain ⟨hA, hB, hC, hx, hy, hz, heq, -⟩ := h
  by_contra hsig'
  have hsig := not_lt.mp hsig'
  have h1 := habc (A ^ x) (B ^ y) (C ^ z) (pow_pos hA x) (pow_pos hB y) heq hcop
  have hrad : rad (A ^ x * B ^ y * C ^ z) ≤ A * B * C := by
    rw [rad_pow_mul_pow_mul_pow hA.ne' hB.ne' hC.ne' (by omega) (by omega) (by omega)]
    exact rad_le_self (Nat.mul_pos (Nat.mul_pos hA hB) hC)
  have hkey := key_pow_lt hA hB hC (by omega) (by omega) (by omega) heq
  have hP : x * y * z ≠ 0 := (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)).ne'
  have hc : 0 < C ^ z := pow_pos hC z
  have := calc (C ^ z) ^ (q * (x * y * z)) = ((C ^ z) ^ q) ^ (x * y * z) := by rw [pow_mul]
    _ < (rad (A ^ x * B ^ y * C ^ z) ^ p) ^ (x * y * z) := Nat.pow_lt_pow_left h1 hP
    _ ≤ ((A * B * C) ^ p) ^ (x * y * z) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hrad _) _
    _ = ((A * B * C) ^ (x * y * z)) ^ p := by ring
    _ ≤ ((C ^ z) ^ (x * y + y * z + z * x)) ^ p := Nat.pow_le_pow_left hkey.le _
    _ = (C ^ z) ^ (p * (x * y + y * z + z * x)) := by ring
    _ ≤ (C ^ z) ^ (q * (x * y * z)) := Nat.pow_le_pow_right hc hsig
  exact lt_irrefl _ this

/-- **Corollary.** If `c < rad(abc)^2` for every coprime triple, Beal's conjecture holds for
all exponents `x, y, z ≥ 6`. -/
theorem beal_of_rad_sq {A B C x y z : ℕ} (habc : ABCUniform 2 1)
    (hx : 6 ≤ x) (hy : 6 ≤ y) (hz : 6 ≤ z) : ¬ IsBealCounterexample A B C x y z := by
  intro h
  have h1 := sig_gt_of_ABCUniform habc h
  have h2 := sig_six hx hy hz
  linarith

/-- The radical of the Reyssat triple: `rad(2 · 3^10·109 · 23^5) ≤ 2·3·109·23 = 15042`. -/
lemma rad_reyssat : rad (2 * 6436341 * 6436343) ≤ 15042 := by
  have e1 : (2 * 6436341 * 6436343 : ℕ) = 3 ^ 10 * (23 ^ 5 * 218) := by norm_num
  rw [e1, rad_pow_mul_eq (a := 3) (b := 23 ^ 5 * 218) (k := 10) (by norm_num) (by norm_num)
    (by norm_num)]
  have e2 : (3 * (23 ^ 5 * 218) : ℕ) = 23 ^ 5 * 654 := by norm_num
  rw [e2, rad_pow_mul_eq (a := 23) (b := 654) (k := 5) (by norm_num) (by norm_num)
    (by norm_num)]
  exact (rad_le_self (by norm_num : 0 < 23 * 654)).trans (by norm_num)

/-- **No uniform abc with exponent `13/8 = 1.625`.** The Reyssat triple
`2 + 6436341 = 6436343` (that is, `2 + 3^10·109 = 23^5`) violates `c^8 < rad(abc)^13`. -/
theorem not_ABCUniform_13_8 : ¬ ABCUniform 13 8 := by
  intro h
  have hcop : Nat.Coprime 2 6436341 := by norm_num
  have h1 := h 2 6436341 6436343 (by norm_num) (by norm_num) (by norm_num) hcop
  have h2 := lt_of_lt_of_le h1 (Nat.pow_le_pow_left rad_reyssat 13)
  norm_num at h2

end AbcBeale
