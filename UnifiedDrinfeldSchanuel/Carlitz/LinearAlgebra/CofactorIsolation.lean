module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-!
# Cofactor row isolation

Note 15, §7.  For a finite square matrix `A` over a commutative ring with one
row `i` deleted, the signed minors

`C_{i,j} = (-1)^{i+j} · det(A without row i, without column j)`

annihilate every retained row `k ≠ i` and pair with the deleted row `i` to
recover the determinant:

`∑_j A k j · C_{i,j} = if k = i then det A else 0`.

This is the standard cofactor / adjugate identity `A * adjugate A = det A • 1`
(`Matrix.mul_adjugate`), noting `C_{i,j} = adjugate A j i`
(`Matrix.adjugate_fin_succ_eq_det_submatrix`).
-/

namespace Carlitz

open Matrix BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

/-- The signed minor (cofactor) of `A` at `(i, j)`, deleting row `i` and
column `j`. -/
def cofactor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) : R :=
  (-1) ^ (i + j : ℕ) * Matrix.det (A.submatrix i.succAbove j.succAbove)

/-- `C_{i,j} = adjugate A j i`. -/
theorem cofactor_eq_adjugate {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) : cofactor A i j = Matrix.adjugate A j i := by
  rw [cofactor, Matrix.adjugate_fin_succ_eq_det_submatrix, Nat.add_comm]

/-- Cofactor expansion packaged as a row vector `c`. -/
def cofactorVec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    Fin (n + 1) → R := fun j => cofactor A i j

/-- `∑_j A k j · C_{i,j} = if k = i then det A else 0`. -/
theorem sum_mul_cofactor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i k : Fin (n + 1)) :
    ∑ j, A k j * cofactor A i j = if k = i then A.det else 0 := by
  classical
  simp only [cofactor_eq_adjugate]
  have h := congrFun (congrFun (Matrix.mul_adjugate A) k) i
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
  by_cases hki : k = i
  · subst hki; simpa using h
  · simp [hki, h]

/-- Signed minors annihilate every retained row `k ≠ i`. -/
theorem cofactor_annihilate_retained {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i k : Fin (n + 1)) (hk : k ≠ i) :
    ∑ j, A k j * cofactor A i j = 0 := by
  rw [sum_mul_cofactor]; simp [hk]

/-- Signed minors pair with the deleted row `i` to recover the determinant. -/
theorem cofactor_pair_deleted {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) :
    ∑ j, A i j * cofactor A i j = A.det := by
  rw [sum_mul_cofactor]; simp

end

end Carlitz
