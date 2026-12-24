module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.TheoremT12
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Linearization

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Theorems 1.1 and 1.2 combined (`α = 1`)

Under condition (2), the values `x_i = S_1(R_i)` and the normalized reciprocal period `H`
satisfy no nonzero polynomial relation over `A` (`eq_zero_of_relation_x_H`): Theorem 1.1
(`eq_zero_of_relation_T11`) supplies the independence of the `x_i`, the transcendence of `H`
(`transcendental_H`, C20) is transferred to `A`-coefficients (`eval₂_H_ne_zero`), and
Theorem 1.2 (`eq_zero_of_relation_T12`) adjoins `H`. Hence
`trdeg_k k(x_1, …, x_t, π̃) = t + 1` ([P, Corollary 1.3] for `α = 1`, with `k(H) = k(π̃)`).

The remaining inputs are the named propositions of `TheoremT11` and `TheoremT12`.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

attribute [local instance] assemblyFractionAlgebra

/-- `H` is transcendental over `A` (from C20 over `k`). -/
theorem eval₂_H_ne_zero (p : Polynomial (A F)) (hp : p ≠ 0) :
    p.eval₂ (polynomialMap (F := F)).toRingHom H ≠ 0 := by
  intro h
  apply transcendental_H (F := F)
  refine ⟨p.map (algebraMap (A F) (k F)),
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (A F) (k F))).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, ← h]
  congr 1
  refine RingHom.ext fun c => ?_
  exact fractionMap_algebraMap c

/-- **Theorems 1.1 + 1.2, `α = 1`.** Under condition (2), `P(x, H) = 0` forces `P = 0`. -/
theorem eq_zero_of_relation_x_H (hCL : ColMulLimit F) (hAB : ApproxBounded F)
    (hEB : ErrorBounds F) (hQZ : QtotZeroNonzero F) (hPG : ParamGrowth F) (hMI : MonoIndep F)
    (hTS : TopShape F) (hTR : TopResidue F) (hPMI : PeriodMonoIndep F) (hKA : KIndepOfAIndep F)
    (hPG12 : ParamGrowth12 F) (hPIB : PeriodIndexBound F)
    {t : ℕ} (N : Fin t → Polynomial (A F)) (Q : Polynomial (A F)) (h₀ : ℕ)
    (hQ : ∀ h ≥ h₀, Q.eval (Tpow F h) ≠ 0) (hcond : Cond2 F N Q)
    (P : Polynomial (MvPolynomial (Fin t) (A F)))
    (hP : P.eval₂ (MvPolynomial.eval₂Hom (polynomialMap (F := F)).toRingHom
      (fun i => kernelValue (N i) Q h₀)) H = 0) : P = 0 := by
  have hCB : ColMulBounded F := by
    intro R D g r
    obtain ⟨β, -, hC⟩ := hCL R D g
    exact eventually_w_le_exp_of_tendsto (hC r)
  exact eq_zero_of_relation_T12 hCL hAB hEB hPMI hKA hPG12 hPIB N Q h₀ hQ
    (fun P₀ hP₀ => eq_zero_of_relation_T11 hCB hAB hEB hQZ hPG hMI hTS hTR N Q h₀ hQ hcond P₀ hP₀)
    eval₂_H_ne_zero P hP

end

end Carlitz
