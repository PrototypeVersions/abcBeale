import AbcBeale.Defs

/-!
# Elementary lemmas

* the radical is positive, divides `n`, and ignores exponents;
* a Beal counterexample has `gcd(A, B) = 1`, hence `gcd(A^x, B^y) = 1`;
* the key size estimate `(ABC)^(xyz) < c^(xy+yz+zx)` where `c = C^z`;
* the signature estimate `12(xy+yz+zx) ≤ 11xyz` for `x, y, z ≥ 3`, `(x,y,z) ≠ (3,3,3)`,
  i.e. `1/x + 1/y + 1/z ≤ 11/12`;
* Fermat's Last Theorem for exponent 3 (from Mathlib) rules out `(3,3,3)`.
-/

namespace AbcBeale

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma rad_le_self {n : ℕ} (hn : 0 < n) : rad n ≤ n := Nat.le_of_dvd hn (rad_dvd n)

/-- The radical ignores exponents: `rad(a^k · b) = rad(a · b)`. -/
lemma rad_pow_mul_eq {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0) :
    rad (a ^ k * b) = rad (a * b) := by
  unfold rad
  rw [Nat.primeFactors_mul (pow_ne_zero k ha) hb, Nat.primeFactors_mul ha hb,
    Nat.primeFactors_pow a hk]

/-- `rad(A^x · B^y · C^z) = rad(A · B · C)`. -/
lemma rad_pow_mul_pow_mul_pow {A B C x y z : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    rad (A ^ x * B ^ y * C ^ z) = rad (A * B * C) := by
  have h : (A ^ x * B ^ y * C ^ z).primeFactors = (A * B * C).primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero x hA) (pow_ne_zero y hB))
        (pow_ne_zero z hC),
      Nat.primeFactors_mul (pow_ne_zero x hA) (pow_ne_zero y hB),
      Nat.primeFactors_pow A hx, Nat.primeFactors_pow B hy, Nat.primeFactors_pow C hz,
      Nat.primeFactors_mul (mul_ne_zero hA hB) hC, Nat.primeFactors_mul hA hB]
  unfold rad
  rw [h]

/-- In a Beal counterexample, `A` and `B` are coprime: a prime dividing both would divide
`A^x + B^y = C^z`, hence `C`. -/
lemma IsBealCounterexample.coprime {A B C x y z : ℕ} (h : IsBealCounterexample A B C x y z) :
    Nat.Coprime A B := by
  obtain ⟨-, -, -, hx, hy, -, heq, hno⟩ := h
  by_contra hAB
  obtain ⟨p, hp, hpA, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hAB
  apply hno
  refine ⟨p, hp, hpA, hpB, ?_⟩
  have h1 : p ∣ A ^ x := dvd_pow hpA (by omega)
  have h2 : p ∣ B ^ y := dvd_pow hpB (by omega)
  have h3 : p ∣ C ^ z := by rw [← heq]; exact dvd_add h1 h2
  exact hp.dvd_of_dvd_pow h3

/-- The key size estimate. If `A^x + B^y = C^z = c` then `A < c^(1/x)`, `B < c^(1/y)`,
`C = c^(1/z)`; cleared of fractional exponents this is
`(A·B·C)^(xyz) < c^(xy + yz + zx)`. -/
lemma key_pow_lt {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (heq : A ^ x + B ^ y = C ^ z) :
    (A * B * C) ^ (x * y * z) < (C ^ z) ^ (x * y + y * z + z * x) := by
  have hAx : A ^ x < C ^ z := by
    rw [← heq]; exact Nat.lt_add_of_pos_right (pow_pos hB y)
  have hBy : B ^ y < C ^ z := by
    rw [← heq, add_comm]; exact Nat.lt_add_of_pos_right (pow_pos hA x)
  have h1 : (A ^ x) ^ (y * z) < (C ^ z) ^ (y * z) :=
    Nat.pow_lt_pow_left hAx (Nat.mul_pos hy hz).ne'
  have h2 : (B ^ y) ^ (z * x) < (C ^ z) ^ (z * x) :=
    Nat.pow_lt_pow_left hBy (Nat.mul_pos hz hx).ne'
  have h3 : 0 < (C ^ z) ^ (x * y) := pow_pos (pow_pos hC z) _
  calc (A * B * C) ^ (x * y * z)
        = (A ^ x) ^ (y * z) * (B ^ y) ^ (z * x) * (C ^ z) ^ (x * y) := by ring
    _ < (C ^ z) ^ (y * z) * (C ^ z) ^ (z * x) * (C ^ z) ^ (x * y) :=
        mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
    _ = (C ^ z) ^ (x * y + y * z + z * x) := by ring

/-- Auxiliary: `x, y ≥ 3`, `z ≥ 4` gives `12(xy+yz+zx) ≤ 11xyz`. Writing `x = 3+a`,
`y = 3+b`, `z = 4+c`, the difference is `48a + 48b + 27c + 32ab + 21ac + 21bc + 11abc`. -/
lemma sig_aux {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 4 ≤ z) :
    12 * (x * y + y * z + z * x) ≤ 11 * (x * y * z) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hz
  ring_nf
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (b * c),
    Nat.zero_le (a * b * c)]

/-- **Signature estimate.** For `x, y, z ≥ 3` other than `(3,3,3)`:
`1/x + 1/y + 1/z ≤ 1/3 + 1/3 + 1/4 = 11/12`, i.e. `12(xy+yz+zx) ≤ 11xyz`. -/
lemma sig_le {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (hne : ¬ (x = 3 ∧ y = 3 ∧ z = 3)) :
    12 * (x * y + y * z + z * x) ≤ 11 * (x * y * z) := by
  by_cases hz4 : 4 ≤ z
  · exact sig_aux hx hy hz4
  by_cases hy4 : 4 ≤ y
  · have := sig_aux hz hx hy4
    nlinarith [this]
  by_cases hx4 : 4 ≤ x
  · have := sig_aux hy hz hx4
    nlinarith [this]
  exact absurd ⟨by omega, by omega, by omega⟩ hne

/-- For `x, y, z ≥ 6`: `1/x + 1/y + 1/z ≤ 1/2`, i.e. `2(xy+yz+zx) ≤ xyz`. -/
lemma sig_six {x y z : ℕ} (hx : 6 ≤ x) (hy : 6 ≤ y) (hz : 6 ≤ z) :
    2 * (x * y + y * z + z * x) ≤ x * y * z := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hz
  ring_nf
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (b * c),
    Nat.zero_le (a * b * c)]

/-- Euler's case: Fermat's Last Theorem for exponent 3 (proved in Mathlib) excludes
signature `(3,3,3)`. This is the only Beal signature with `1/x + 1/y + 1/z = 1`,
where abc gives no information. -/
lemma IsBealCounterexample.not_333 {A B C x y z : ℕ} (h : IsBealCounterexample A B C x y z) :
    ¬ (x = 3 ∧ y = 3 ∧ z = 3) := by
  rintro ⟨rfl, rfl, rfl⟩
  obtain ⟨hA, hB, hC, -, -, -, heq, -⟩ := h
  exact fermatLastTheoremThree A B C hA.ne' hB.ne' hC.ne' heq

end AbcBeale
