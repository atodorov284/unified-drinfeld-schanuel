module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT11

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The residue class of the top coefficient (R5b, [P, §4.2])

`TopResidue F`: if the top translation coefficient `F_{f*}` is nonzero with pure `p`-power
monomials `Y_i^{p^k}`, then writing `k = b + f ℓ` with `b < f` (`q = p^f`), the coefficient of
`Y_i^{p^b q^ℓ}` is nonzero and `W* = p^b q^g` lies in `Γ_g` for `g > ℓ` (it is `p^k ≤ D`
copies of `q^{g - ℓ}`).
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **R5b.** -/
theorem topResidue_holds : TopResidue F := by
  intro R p f D P₀ fs hp hq hD hne hshape
  classical
  have hf : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · have : q F = 1 := by rw [hq, h, pow_zero]
      have := Fintype.one_lt_card (α := F)
      exact absurd ‹q F = 1› (by unfold q at *; omega)
    · exact h
  obtain ⟨m, hm⟩ := (MvPolynomial.ne_zero_iff.mp hne)
  have hmS : m ∈ (R.transCoeff P₀ fs).support := MvPolynomial.mem_support_iff.mpr hm
  obtain ⟨i, k, rfl⟩ := hshape m hmS
  refine ⟨k % f, Nat.mod_lt _ (by omega), i, k / f, ?_, fun g hg => ?_⟩
  · have hk : p ^ k = p ^ (k % f) * q F ^ (k / f) := by
      rw [hq, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rwa [← hk]
  · have hpk : p ^ k ≤ D := by
      have h1 := MvPolynomial.le_totalDegree hmS
      have h2 := (R.totalDegree_transCoeff_le P₀ fs).trans hD
      have h3 : ((Finsupp.single i (p ^ k)).sum fun _ e => e) = p ^ k :=
        Finsupp.sum_single_index rfl
      omega
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [wts, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨p ^ k, ⟨hpk1, hpk⟩, ?_⟩
    simp only [lev, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun _ => g - k / f, fun _ => ⟨Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hg),
      Nat.sub_le _ _⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hk : p ^ k = p ^ (k % f) * q F ^ (k / f) := by
      rw [hq, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hk, mul_assoc, ← pow_add, Nat.add_sub_cancel' hg.le]

end

end Carlitz
