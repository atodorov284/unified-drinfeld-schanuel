module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.PeriodRelation

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Π2 · the Lagrange head in closed form

`s_h = 1 + q + ⋯ + q^{h-1}` and `lagHead_mul_D : ∏_{j<h} x_j/(x_j - x_h) · D_h = (-θ)^{s_h}`.
Moved unchanged from `Algebraic/AlgPeriodRelation` so that users of these identities (for example
`DenisAxSchanuel/Consequences/CarlitzPeriodEmbed.lean`) need not import the Corollary 6.4 chain.
-/

namespace Carlitz

open Polynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `s_h = 1 + q + ⋯ + q^{h-1}`. -/
def sq (h : ℕ) : ℕ := ∑ i ∈ Finset.range h, q F ^ i

theorem sq_mul (h : ℕ) : (q F - 1) * sq (F := F) h = q F ^ h - 1 := by
  have hq : 1 ≤ q F := Fintype.card_pos
  induction h with
  | zero => simp [sq]
  | succ h ih =>
    rw [sq, Finset.sum_range_succ, ← sq, mul_add, ih, pow_succ]
    have h1 : 1 ≤ q F ^ h := Nat.one_le_pow _ _ hq
    have h2 : 1 ≤ q F ^ h * q F := Nat.one_le_iff_ne_zero.mpr (by positivity)
    zify [hq, h1, h2]
    ring

theorem neg_one_pow_sq (h : ℕ) : (-1 : KInf F) ^ sq (F := F) h = (-1) ^ h := by
  rw [sq, ← Finset.prod_pow_eq_pow_sum]
  have : ∀ i, (-1 : KInf F) ^ (q F ^ i) = -1 := fun i => by
    rw [← frobKInf_apply, map_neg, map_one]
  simp only [this, Finset.prod_const, Finset.card_range]

/-- The Lagrange head in closed form: `∏_{j<h} x_j/(x_j - x_h) · D_h = (-θ)^{s_h}`. -/
theorem lagHead_mul_D (h : ℕ) :
    lagHead (F := F) h * polynomialMap (D (Fq := F) h) = (-theta) ^ sq (F := F) h := by
  have hD : polynomialMap (D (Fq := F) h) = ∏ j ∈ Finset.range h, (xT (F := F) h - xT j) := by
    rw [D_eq_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, polynomialMap_Tpow, polynomialMap_Tpow]
    rfl
  have hD0 : polynomialMap (D (Fq := F) h) ≠ 0 := polynomialMap_ne_zero (D_ne_zero Fintype.one_lt_card h)
  have hden : ∏ j ∈ Finset.range h, (xT (F := F) j - xT h) =
      (-1) ^ h * polynomialMap (D (Fq := F) h) := by
    calc ∏ j ∈ Finset.range h, (xT (F := F) j - xT h)
        = ∏ j ∈ Finset.range h, ((-1) * (xT (F := F) h - xT j)) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (-1) ^ h * polynomialMap (D (Fq := F) h) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hD]
  have hnum : ∏ j ∈ Finset.range h, xT (F := F) j = theta ^ sq (F := F) h := by
    rw [sq, ← Finset.prod_pow_eq_pow_sum]; rfl
  have hs : ((-1 : KInf F) ^ h)⁻¹ = (-1) ^ h := by rw [← inv_pow, inv_neg, inv_one]
  rw [lagHead, Finset.prod_div_distrib, hnum, hden, neg_pow (theta : KInf F), neg_one_pow_sq,
    div_mul_eq_mul_div, mul_comm ((-1 : KInf F) ^ h), ← div_div, mul_div_cancel_right₀ _ hD0,
    div_eq_mul_inv, hs, mul_comm]

end

end Carlitz
