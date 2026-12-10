import AbcBeale.Finiteness

/-!
# Why "abc ⇒ Beal" cannot be proved from abc alone

Two formal facts.

1. `implication_iff_beal`: once abc is a theorem, the statement `ABC → Beal` is *logically
   equivalent* to `Beal`. Proving the implication is the same as proving Beal's conjecture.

2. `ABC_iff_ABC_away`: for **any** finite set `F` of triples, abc is equivalent to abc with
   the triples in `F` removed. The abc conjecture is completely blind to any finite set of
   triples. A finite set of hypothetical Beal counterexamples (which is all abc allows,
   by `Finiteness.lean`) can therefore never be ruled out by abc on its own terms. Any proof
   of "abc ⇒ Beal" must contain extra arithmetic input that excludes the finitely many
   remaining cases, which amounts to proving Beal's conjecture outright up to an explicit
   height.
-/

namespace AbcBeale

/-- If abc holds, then `(ABC → Beal) ↔ Beal`. -/
theorem implication_iff_beal (h : ABC) : (ABC → Beal) ↔ Beal :=
  ⟨fun hi => hi h, fun hb _ => hb⟩

/-- abc with the triples of a finite set `F` exempted. -/
def ABCAtAway (F : Finset (ℕ × ℕ × ℕ)) (n K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b → (a, b, c) ∉ F →
    c ^ (n + 1) ≤ K ^ (n + 1) * rad (a * b * c) ^ (n + 2)

/-- **abc is blind to every finite set of triples.** -/
theorem ABC_iff_ABC_away (F : Finset (ℕ × ℕ × ℕ)) : ABC ↔ ∀ n, ∃ K, ABCAtAway F n K := by
  constructor
  · intro h n
    obtain ⟨K, hK⟩ := h n
    exact ⟨K, fun a b c ha hb habc hcop _ => hK a b c ha hb habc hcop⟩
  · intro h n
    obtain ⟨K, hK⟩ := h n
    refine ⟨max K (F.sup fun t => t.2.2), fun a b c ha hb habc hcop => ?_⟩
    have hr : 1 ≤ rad (a * b * c) ^ (n + 2) := Nat.one_le_pow _ _ (rad_pos _)
    by_cases hF : (a, b, c) ∈ F
    · have hc : c ≤ max K (F.sup fun t => t.2.2) :=
        le_trans (Finset.le_sup (f := fun t => t.2.2) hF) (le_max_right _ _)
      calc c ^ (n + 1) ≤ (max K (F.sup fun t => t.2.2)) ^ (n + 1) := Nat.pow_le_pow_left hc _
        _ = (max K (F.sup fun t => t.2.2)) ^ (n + 1) * 1 := (mul_one _).symm
        _ ≤ (max K (F.sup fun t => t.2.2)) ^ (n + 1) * rad (a * b * c) ^ (n + 2) :=
            Nat.mul_le_mul le_rfl hr
    · calc c ^ (n + 1) ≤ K ^ (n + 1) * rad (a * b * c) ^ (n + 2) :=
            hK a b c ha hb habc hcop hF
        _ ≤ (max K (F.sup fun t => t.2.2)) ^ (n + 1) * rad (a * b * c) ^ (n + 2) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) le_rfl

end AbcBeale
