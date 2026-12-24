module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Moore nonsingularity by root counting

A nonzero left kernel vector would give a nonzero polynomial of degree at most
`q ^ (m - 1)` vanishing on the `q ^ m` distinct linear combinations of the columns'
base elements. This is the Moore determinant argument in Note 15, §7, used for
the dominant determinant in the Carlitz exponential–period investigation.
-/

namespace Carlitz

open Polynomial

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Row `i` applies the `i`th finite-field Frobenius power to all entries. -/
noncomputable def mooreMatrix {m : ℕ} (x : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  fun i j => x j ^ (Fintype.card F ^ (i : ℕ))

private def frobeniusPower : ℕ → K →ₐ[F] K
  | 0 => AlgHom.id F K
  | i + 1 => (FiniteField.frobeniusAlgHom F K).comp (frobeniusPower i)

private theorem frobeniusPower_apply (i : ℕ) (z : K) :
    frobeniusPower F K i z = z ^ (Fintype.card F ^ i) := by
  induction i with
  | zero => simp [frobeniusPower]
  | succ i ih =>
    rw [frobeniusPower, AlgHom.comp_apply, ih, FiniteField.frobeniusAlgHom_apply,
      ← pow_mul, pow_succ]

/-- The Moore matrix of a linearly independent family has nonzero determinant,
including the empty matrix. -/
theorem mooreMatrix_det_ne_zero {m : ℕ} (x : Fin m → K) (hx : LinearIndependent F x) :
    (mooreMatrix F K x).det ≠ 0 := by
  classical
  cases m with
  | zero => simp
  | succ n =>
    intro hdet
    obtain ⟨c, hc, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    let q := Fintype.card F
    have hq : 1 < q := Fintype.one_lt_card
    let P : K[X] := ∑ i : Fin (n + 1), monomial (q ^ (i : ℕ)) (c i)
    have hpow : Function.Injective (fun i : Fin (n + 1) => q ^ (i : ℕ)) :=
      (pow_right_strictMono₀ hq).injective.comp Fin.val_injective
    have hcoeff (i : Fin (n + 1)) : P.coeff (q ^ (i : ℕ)) = c i := by
      dsimp only [P]
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hne : q ^ (j : ℕ) ≠ q ^ (i : ℕ) := fun h => hj (hpow h)
        simp [Finsupp.single_eq_of_ne hne.symm]
      · simp
    have hP : P ≠ 0 := by
      intro hzero
      apply hc
      funext i
      simpa [hzero] using (hcoeff i).symm
    have hdegree : P.natDegree ≤ q ^ n := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_monomial_le (c i)).trans (Nat.pow_le_pow_right hq.le (Nat.le_of_lt_succ i.isLt))
    have h_eval (z : K) : P.eval z = ∑ i : Fin (n + 1), c i * frobeniusPower F K i z := by
      simp only [P, eval_finsetSum, eval_monomial, frobeniusPower_apply, q]
    have hroot (j : Fin (n + 1)) : P.eval (x j) = 0 := by
      rw [h_eval]
      simpa [mooreMatrix, Matrix.vecMul, dotProduct, frobeniusPower_apply] using congrFun hker j
    let combination := Fintype.linearCombination F x
    let candidates : Finset K := Finset.univ.image combination
    have hall (a : Fin (n + 1) → F) : P.eval (combination a) = 0 := by
      rw [h_eval]
      change (∑ i : Fin (n + 1), c i * frobeniusPower F K i
        (∑ j : Fin (n + 1), a j • x j)) = 0
      simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      calc
        _ = ∑ i : Fin (n + 1), algebraMap F K (a j) *
            (c i * frobeniusPower F K i (x j)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact mul_left_comm _ _ _
        _ = 0 := by rw [← Finset.mul_sum, ← h_eval, hroot, mul_zero]
    have hsubset : candidates.val ⊆ P.roots := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
      exact (mem_roots hP).2 (hall a)
    have hcard : candidates.card = q ^ (n + 1) := by
      rw [Finset.card_image_of_injective _ hx.fintypeLinearCombination_injective]
      simp [q]
    have hbound := (card_le_degree_of_subset_roots hsubset).trans hdegree
    rw [hcard] at hbound
    exact (not_le_of_gt (pow_right_strictMono₀ hq (Nat.lt_succ_self n))) hbound

/-- The Moore matrix with consecutive Frobenius exponents starting at an offset. -/
noncomputable def shiftedMooreMatrix {m : ℕ} (offset : ℕ) (x : Fin m → K) :
    Matrix (Fin m) (Fin m) K :=
  fun i j => x j ^ (Fintype.card F ^ (offset + i.val))

/-- Consecutive Frobenius powers starting at any offset give a nonsingular
Moore matrix on an independent family. -/
theorem mooreMatrix_shift_det_ne_zero {m : ℕ} (x : Fin m → K)
    (hx : LinearIndependent F x) (offset : ℕ) :
    (shiftedMooreMatrix F K offset x).det ≠ 0 := by
  let f := frobeniusPower F K offset
  have hlin : LinearIndependent F (f ∘ x) :=
    hx.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  have he : shiftedMooreMatrix F K offset x =
      mooreMatrix F K (f ∘ x) := by
    funext i j
    simp [shiftedMooreMatrix, mooreMatrix, f, frobeniusPower_apply, pow_add, pow_mul]
  rw [he]
  exact mooreMatrix_det_ne_zero F K _ hlin

end Carlitz
