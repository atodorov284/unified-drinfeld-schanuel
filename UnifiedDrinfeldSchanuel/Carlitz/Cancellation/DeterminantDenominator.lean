module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.LaurentModel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Denominator of the auxiliary determinant

Clearing one shared denominator per row clears the entire determinant.
The normalization by a power of the local parameter contributes just
the corresponding power of `X` to that denominator.
-/

namespace Carlitz

open Polynomial WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F]

/-- The product of row denominators clears the determinant in the Laurent field. -/
theorem det_eq_div_rowDenominators {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (KInf F)) (P : Matrix ι ι (A F)) (d : ι → A F)
    (h : ∀ i j, M i j = polynomialMap (P i j) / polynomialMap (d i)) :
    M.det = polynomialMap P.det / polynomialMap (∏ i, d i) := by
  let Δ : Matrix ι ι (KInf F) := Matrix.diagonal (fun i => (polynomialMap (d i))⁻¹)
  have he : M = Δ * P.map polynomialMap := by
    apply Matrix.ext
    intro i j
    rw [h, Matrix.diagonal_mul]
    exact div_eq_inv_mul _ _
  have hp : (P.map polynomialMap).det = polynomialMap P.det :=
    (polynomialMap.toRingHom.map_det P).symm
  rw [he, Matrix.det_mul, hp]
  dsimp only [Δ]
  rw [Matrix.det_diagonal, map_prod, Finset.prod_inv_distrib, div_eq_inv_mul]

/-- Explicit denominator for a normalized auxiliary determinant. -/
theorem normalizedDet_eq_div_rowDenominators {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (KInf F)) (P : Matrix ι ι (A F)) (d : ι → A F) (C : ℕ)
    (h : ∀ i j, M i j = polynomialMap (P i j) / polynomialMap (d i)) :
    (u : KInf F) ^ C * M.det =
      polynomialMap P.det / polynomialMap (X ^ C * ∏ i, d i) := by
  have hX : polynomialMap (X : A F) = theta := by simp [polynomialMap]
  rw [det_eq_div_rowDenominators M P d h, map_mul, map_pow, hX, theta, inv_pow,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

/-- A nonzero rational value cannot have valuation above the degree
of a polynomial denominator. -/
theorem w_div_polynomial_ge (P Q : A F) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    exp (-(Q.natDegree : ℤ)) ≤ w (polynomialMap P / polynomialMap Q) := by
  rw [map_div₀, w_polynomial hP, w_polynomial hQ, ← exp_sub, exp_le_exp]
  omega

end
end Carlitz
