module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Dominant determinant block allocation

In the verification note, §2.3, the exponent of a determinant term is the
weighted sum of its column indices, times a common scale. Index the rows in
block order. A permutation assigning rows to columns attains the largest
exponent exactly when it preserves the block label of every column.
-/

namespace Carlitz

variable {n : ℕ}

/-- The weighted sum is maximal when rows in increasing weight order are
assigned to columns in increasing order. -/
theorem blockAllocation_le {w c : Fin n → ℕ} (hw : Monotone w) (hc : Monotone c)
    (σ : Equiv.Perm (Fin n)) :
    (∑ j, w (σ j) * c j) ≤ ∑ j, w j * c j := by
  have hw' : Monotone (fun j => (w j : ℤ)) := fun _ _ h => Int.ofNat_le.mpr (hw h)
  have hc' : Monotone (fun j => (c j : ℤ)) := fun _ _ h => Int.ofNat_le.mpr (hc h)
  exact_mod_cast (hw'.monovary hc').sum_comp_perm_mul_le_sum_mul (σ := σ)

/-- With distinct weights for distinct blocks, equality is precisely
preservation of the assigned block at each column. Rows within a block can
be permuted freely. -/
theorem blockAllocation_eq_iff {B : Type*} [LinearOrder B]
    {block : Fin n → B} {weight : B → ℕ} {c : Fin n → ℕ}
    (hb : Monotone block) (hw : StrictMono weight) (hc : StrictMono c)
    (σ : Equiv.Perm (Fin n)) :
    (∑ j, weight (block (σ j)) * c j) = (∑ j, weight (block j) * c j) ↔
      ∀ j, block (σ j) = block j := by
  let w (j : Fin n) : ℤ := weight (block j)
  let column (j : Fin n) : ℤ := c j
  have hw' : Monotone w := fun _ _ h => Int.ofNat_le.mpr (hw.monotone (hb h))
  have hc' : StrictMono column := fun _ _ h => Int.ofNat_lt.mpr (hc h)
  constructor
  · intro h
    have hscore : (∑ j, w (σ j) * column j) = ∑ j, w j * column j := by
      dsimp [w, column]
      exact_mod_cast h
    have hsorted : Monotone (w ∘ σ) :=
      hc'.trans_monovary ((hw'.monovary hc'.monotone).sum_comp_perm_mul_eq_sum_mul_iff.mp hscore)
    have hsame : w ∘ σ = w ∘ Equiv.refl (Fin n) :=
      Tuple.unique_monotone hsorted hw'
    intro j
    exact hw.injective (Int.ofNat_inj.mp (congrFun hsame j))
  · intro h
    apply Finset.sum_congr rfl
    intro j _
    rw [h j]

/-- Every distinct allocation loses at least the common scale in its
determinant exponent. Use `c j = j.val` and scale `q ^ n` for the
consecutive columns of the Carlitz determinant. -/
theorem blockAllocation_scaled_gap {B : Type*} [LinearOrder B]
    {block : Fin n → B} {weight : B → ℕ} {c : Fin n → ℕ}
    (hb : Monotone block) (hw : StrictMono weight) (hc : StrictMono c)
    (σ : Equiv.Perm (Fin n)) (hσ : ∃ j, block (σ j) ≠ block j) (scale : ℕ) :
    scale * (∑ j, weight (block (σ j)) * c j) + scale ≤
      scale * (∑ j, weight (block j) * c j) := by
  obtain ⟨j, hj⟩ := hσ
  have hle := blockAllocation_le (hw.monotone.comp hb) hc.monotone σ
  have hne := mt (blockAllocation_eq_iff hb hw hc σ).mp (fun h => hj (h j))
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left scale (Nat.succ_le_of_lt (lt_of_le_of_ne hle hne))

end Carlitz
