module

public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.LaurentModel
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.Factorial
public import UnifiedDrinfeldSchanuel.Carlitz.LinearAlgebra.BlockAllocation
public import UnifiedDrinfeldSchanuel.Carlitz.LinearAlgebra.Moore
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Limit of normalized weighted determinants

After scaling a weighted determinant by the largest exponent, precisely the
block-preserving allocations survive. The limit is the determinant of the
entrywise limit with all entries outside the diagonal blocks set to zero.
-/

namespace Carlitz

open Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]
variable {m : ℕ}

omit [Fintype F] in
private theorem u_ne_zero : (u : KInf F) ≠ 0 := by
  intro hz
  have h := w_u (F := F)
  rw [hz, map_zero] at h
  exact exp_ne_zero h.symm

theorem tendsto_scaled_u_pow (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (u : KInf F) ^ (q F ^ n * d)) atTop (𝓝 0) := by
  apply tendsto_zero_of_w_le_neg_index
  intro n
  rw [map_pow, w_u, ← exp_nsmul, exp_le_exp]
  have hq : 1 < q F := Fintype.one_lt_card
  have h : n ≤ q F ^ n * d := (Nat.lt_pow_self hq).le.trans
    (by simpa using Nat.mul_le_mul_left (q F ^ n) hd)
  simpa using neg_le_neg (Int.ofNat_le.mpr h)

/-- The normalized weighted determinant converges to the determinant of
the corresponding block-diagonal matrix. The columns are in consecutive
order and the rows are in increasing block order. -/
theorem tendsto_weightedDet_blockDiagonal {B : Type*} [LinearOrder B]
    {block : Fin m → B} {weight : B → ℕ} (hb : Monotone block) (hw : StrictMono weight)
    (a : ℕ → Matrix (Fin m) (Fin m) (KInf F)) (limit : Matrix (Fin m) (Fin m) (KInf F))
    (ha : ∀ i j, Tendsto (fun n => a n i j) atTop (𝓝 (limit i j))) :
    Tendsto (fun n : ℕ =>
      (u : KInf F) ^ (q F ^ n * (∑ j : Fin m, weight (block j) * j.val)) *
        Matrix.det (fun i j : Fin m =>
          (theta : KInf F) ^ (q F ^ n * (weight (block i) * j.val)) * a n i j))
      atTop (𝓝 (Matrix.det (fun i j : Fin m => if block i = block j then limit i j else 0))) := by
  classical
  let C := ∑ j : Fin m, weight (block j) * j.val
  let score (σ : Equiv.Perm (Fin m)) := ∑ j : Fin m, weight (block (σ j)) * j.val
  have hscore (σ : Equiv.Perm (Fin m)) : score σ ≤ C :=
    blockAllocation_le (hw.monotone.comp hb) Fin.val_strictMono.monotone σ
  have hmatch (σ : Equiv.Perm (Fin m)) :
      score σ = C ↔ ∀ j, block (σ j) = block j :=
    blockAllocation_eq_iff hb hw Fin.val_strictMono σ
  let M (n : ℕ) : Matrix (Fin m) (Fin m) (KInf F) :=
    fun i j => (theta : KInf F) ^ (q F ^ n * (weight (block i) * j.val)) * a n i j
  let D : Matrix (Fin m) (Fin m) (KInf F) :=
    fun i j => if block i = block j then limit i j else 0
  let term (σ : Equiv.Perm (Fin m)) (n : ℕ) : KInf F :=
    Equiv.Perm.sign σ •
      ((u : KInf F) ^ (q F ^ n * (C - score σ)) * ∏ j, a n (σ j) j)
  have he (n : ℕ) : (u : KInf F) ^ (q F ^ n * C) * (M n).det = ∑ σ, term σ n := by
    rw [Matrix.det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [M, term]
    rw [mul_smul_comm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
      ← mul_assoc, theta, inv_pow, ← pow_sub₀ _ (u_ne_zero (F := F))]
    · congr 2
      rw [← Nat.mul_sub_left_distrib]
    · exact Nat.mul_le_mul_left _ (hscore σ)
  have ht (σ : Equiv.Perm (Fin m)) :
      Tendsto (term σ) atTop (𝓝 (Equiv.Perm.sign σ • ∏ j, D (σ j) j)) := by
    have hp : Tendsto (fun n => ∏ j, a n (σ j) j) atTop (𝓝 (∏ j, limit (σ j) j)) :=
      tendsto_finsetProd Finset.univ fun j _ => ha (σ j) j
    by_cases h : score σ = C
    · have hD (j : Fin m) : D (σ j) j = limit (σ j) j := by
        dsimp only [D]
        rw [ite_eq_left ((hmatch σ).mp h j)]
      simpa only [term, h, Nat.sub_self, mul_zero, pow_zero, one_mul, hD] using
        hp.const_smul (Equiv.Perm.sign σ)
    · have hlt : 0 < C - score σ := Nat.sub_pos_of_lt (lt_of_le_of_ne (hscore σ) h)
      have hd : (∏ j, D (σ j) j) = 0 := by
        have hbad : ∃ j, block (σ j) ≠ block j := by
          simpa only [not_forall] using mt (hmatch σ).mpr h
        obtain ⟨j, hj⟩ := hbad
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        dsimp only [D]
        rw [ite_eq_right hj]
      simpa only [term, hd, zero_mul] using
        ((tendsto_scaled_u_pow (F := F) _ hlt).mul hp).const_smul (Equiv.Perm.sign σ)
  change Tendsto (fun n => (u : KInf F) ^ (q F ^ n * C) * (M n).det) atTop (𝓝 D.det)
  simp_rw [he, Matrix.det_apply D]
  exact tendsto_finsetSum Finset.univ fun σ _ => ht σ

/-- The diagonal mask determinant is the product over exactly the
nonempty fibers of the block labels. -/
theorem det_blockMask {B R : Type*} [LinearOrder B] [CommRing R]
    (block : Fin m → B) (a : Matrix (Fin m) (Fin m) R) :
    Matrix.det (fun i j : Fin m => if block i = block j then a i j else 0) =
      ∏ b ∈ Finset.univ.image block, (a.toSquareBlock block b).det := by
  classical
  let D : Matrix (Fin m) (Fin m) R :=
    fun i j => if block i = block j then a i j else 0
  have hD : D.BlockTriangular block := by
    intro i j h
    exact ite_eq_right h.ne'
  rw [show Matrix.det (fun i j : Fin m => if block i = block j then a i j else 0) = D.det from rfl,
    hD.det]
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  apply Matrix.ext
  intro i j
  change (if block i.val = block j.val then a i.val j.val else 0) = a i.val j.val
  rw [ite_eq_left (i.property.trans j.property.symm)]

/-- A diagonal Moore block with consecutive column indices is nonsingular.
The enumeration records its column offset and the order of its indexed rows. -/
theorem det_blockMask_moore_ne_zero {B K : Type*} [LinearOrder B] [Field K] [Algebra F K]
    (block : Fin m → B) (x : Fin m → K)
    (hx : ∀ b : B, LinearIndependent F (fun i : {i // block i = b} => x i.val))
    (hconsecutive : ∀ b : B, ∃ d offset : ℕ, ∃ e : Fin d ≃ {i // block i = b},
      ∀ j, (e j).val.val = offset + j.val) :
    Matrix.det (fun i j : Fin m =>
      if block i = block j then x i ^ (q F ^ j.val) else 0) ≠ 0 := by
  classical
  let a : Matrix (Fin m) (Fin m) K := fun i j => x i ^ (q F ^ j.val)
  change Matrix.det (fun i j : Fin m => if block i = block j then a i j else 0) ≠ 0
  rw [det_blockMask]
  apply Finset.prod_ne_zero_iff.mpr
  intro b _
  obtain ⟨d, offset, e, he⟩ := hconsecutive b
  rw [← Matrix.det_submatrix_equiv_self e]
  let y (i : Fin d) := x (e i).val
  have hl : LinearIndependent F y := (hx b).comp e e.injective
  let shifted := shiftedMooreMatrix F K offset y
  have ha : (a.toSquareBlock block b).submatrix e e = shifted.transpose := by
    apply Matrix.ext
    intro i j
    change x (e i).val ^ (q F ^ (e j).val.val) = y i ^ (q F ^ (offset + j.val))
    rw [he j]
  rw [ha, Matrix.det_transpose shifted]
  exact mooreMatrix_shift_det_ne_zero F K y hl offset

end
end Carlitz
