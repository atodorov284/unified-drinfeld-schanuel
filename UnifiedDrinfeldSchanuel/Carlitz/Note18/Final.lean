module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Headline
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Bounds
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.ErrorBounds
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.QtotNonzero
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.QLimit
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Indep
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.Params
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.HighWeight
public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TopShape

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Theorems 1.1 and 1.2 for `α = 1`, unconditionally

All named inputs of `TheoremT11` and `TheoremT12` are proved; the statements below depend only
on condition (2) of [P, Theorem 1.1].
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **[P, Theorem 1.1], `α = 1`.** Under condition (2), the values `S_1(R_i)` satisfy no
nonzero polynomial relation over `A`. -/
theorem algebraicIndependent_kernelValues {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (hcond : Cond2 F N Q)
    (P : MvPolynomial (Fin t) (A F))
    (hP : MvPolynomial.eval₂ (polynomialMap (F := F)).toRingHom
      (fun i => kernelValue (N i) Q h₀) P = 0) : P = 0 := by
  have hCB : ColMulBounded F := by
    intro R D g r
    obtain ⟨β, -, hC⟩ := colMulLimit_holds R D g
    exact eventually_w_le_exp_of_tendsto (hC r)
  exact eq_zero_of_relation_T11 hCB approxBounded_holds errorBounds_holds qtotZeroNonzero_holds
    paramGrowth_holds monoIndep_holds topShape_holds topResidue_holds N Q h₀ hQ hcond P hP

/-- **[P, Theorems 1.1 + 1.2], `α = 1`.** Under condition (2), the values `S_1(R_i)` and the
normalized reciprocal Carlitz period `H` satisfy no nonzero polynomial relation over `A`. -/
theorem algebraicIndependent_kernelValues_period {t : ℕ} (N : Fin t → Polynomial (A F))
    (Q : Polynomial (A F)) (h₀ : ℕ) (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (hcond : Cond2 F N Q)
    (P : Polynomial (MvPolynomial (Fin t) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
      (fun i => kernelValue (N i) Q h₀)) H = 0) : P = 0 :=
  eq_zero_of_relation_x_H colMulLimit_holds approxBounded_holds errorBounds_holds
    qtotZeroNonzero_holds paramGrowth_holds monoIndep_holds topShape_holds topResidue_holds
    periodMonoIndep_holds kIndepOfAIndep_holds paramGrowth12_holds periodIndexBound_holds
    N Q h₀ hQ hcond P hP

end

end Carlitz
