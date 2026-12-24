module

public import UnifiedDrinfeldSchanuel.Defs
public import UnifiedDrinfeldSchanuel.Bridge.DrinfeldModules
@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

/-!
# Identification of the definitions, Corollaries 4 and 9

Transport between the definitions of `Defs.lean` used in Corollaries 4 and 9 and those of the
development, used for `Results/SingleAndTrees.lean`.
-/

open scoped RatFunc

namespace DenisAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Single

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

theorem release_argSpanRank_eq (F : UnifiedDrinfeldSchanuel.Family Fq C)
    (E : IntermediateField (RatFunc Fq) C) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (j : ℕ) :
    F.toLab.argSpanRank E c 𝔭 j = F.argSpanRank E c 𝔭 j := rfl

theorem release_singleSum_eq (F : UnifiedDrinfeldSchanuel.Family Fq C)
    (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) (c : Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) :
    F.toLab.singleSum φ.toLab c 𝔭 = F.singleSum φ c 𝔭 := rfl

theorem release_coeffField_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    φ.toLab.coeffField = φ.coeffField := rfl

theorem release_hyperExpCoeff_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C)
    (D : UnifiedDrinfeldSchanuel.HyperDeriv Fq φ.coeffField.toSubalgebra) (a : ℕ) :
    φ.toLab.hyperExpCoeff D.toLab a = φ.hyperExpCoeff D a := by
  funext m
  unfold DrinfeldData.hyperExpCoeff UnifiedDrinfeldSchanuel.DrinfeldData.hyperExpCoeff
  have he : φ.toLab.expCoeff m = φ.expCoeff m := by rw [release_expCoeff_eq]
  by_cases h : φ.expCoeff m ∈ φ.coeffField
  · rw [dif_pos (show φ.toLab.expCoeff m ∈ φ.toLab.coeffField by rw [he]; exact h), dif_pos h]
    simp only [he]
    rfl
  · rw [dif_neg (show φ.toLab.expCoeff m ∉ φ.toLab.coeffField by rw [he]; exact h), dif_neg h]

end Single

section Trees

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

theorem release_algExpSet_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) :
    φ.toLab.algExpSet = φ.algExpSet := by
  ext u
  change IsAlgebraic (RatFunc Fq) (φ.toLab.expVal u) ↔ _
  rw [release_expVal_eq]
  rfl

theorem release_treeBaseField_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) :
    φ.toLab.treeBaseField = φ.treeBaseField := by
  unfold DrinfeldData.treeBaseField UnifiedDrinfeldSchanuel.DrinfeldData.treeBaseField
  congr 1
  ext y
  change y ∈ (algebraicClosure (RatFunc Fq) K : Set K) ∨
      (∃ w ∈ φ.toLab.algExpSet, ∃ l : ℕ, 1 ≤ l ∧ ∃ idx, y = obsConst φ.toLab l w idx) ↔ _
  simp only [release_algExpSet_eq, release_obsConst_eq]
  rfl

theorem release_treeOutput_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) (u : K) (c : ℕ) :
    φ.toLab.treeOutput u c = φ.treeOutput u c := by
  unfold DrinfeldData.treeOutput UnifiedDrinfeldSchanuel.DrinfeldData.treeOutput
  simp only [release_expVal_eq, release_colCoeff_eq]
  rfl

theorem release_treeValAux_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) (u : K)
    (cs : List ℕ) : φ.toLab.treeValAux u cs = φ.treeValAux u cs := by
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih =>
    change φ.toLab.treeValAux (φ.toLab.treeOutput u c) cs =
      φ.treeValAux (φ.treeOutput u c) cs
    rw [release_treeOutput_eq, ih]

theorem release_treeVal_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) {m : ℕ}
    (α : Fin m → K) : φ.toLab.treeVal α = φ.treeVal α := by
  funext p
  rcases p with _ | ⟨i, cs⟩
  · rfl
  · change (if h : i < m then φ.toLab.treeValAux (α ⟨i, h⟩) cs else 0) =
      (if h : i < m then φ.treeValAux (α ⟨i, h⟩) cs else 0)
    simp only [release_treeValAux_eq]

end Trees

theorem release_isTreeVertex_eq :
    IsTreeVertex = UnifiedDrinfeldSchanuel.IsTreeVertex := by
  funext m r len p
  rcases p with _ | ⟨i, cs⟩ <;> rfl

end DenisAxSchanuel
