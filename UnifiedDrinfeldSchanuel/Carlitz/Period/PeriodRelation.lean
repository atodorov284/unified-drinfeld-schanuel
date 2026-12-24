module

public import UnifiedDrinfeldSchanuel.Carlitz.Period.Unit
public import UnifiedDrinfeldSchanuel.Carlitz.Hyper.Lemma65
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.ExponentialTail
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Π2 (period relation) · `∑_h (-θ)^{s_h} / (D_h H^{q^h}) = 1` in `K_∞`

With `x_j = θ^{q^j}` and `s_h = 1 + q + ⋯ + q^{h-1}`, the terms are
`T_h = ∏_{j<h} x_j/(x_j - x_h) · H^{-q^h}` (`lagHead_eq`: `∏_{j<h} x_j/(x_j - x_h) = (-θ)^{s_h}/D_h`),
the limits as `N → ∞` of the Lagrange interpolation weights
`∏_{j ≤ N, j ≠ h} x_j/(x_j - x_h)` at `0`, whose sum is `1` for every `N`
(`sum_lagrange_xT`, Lagrange interpolation of the constant `1`); the tail products are the
partial products of `H^{q^h}` (`lagTail_eq`). An ultrametric estimate gives
`hasSum_periodRelTerm : HasSum T 1`.

This is the identity behind `e_C(π̃/θ) = ρ` (`ρ^{q-1} = -θ`) and hence `e_C(π̃) = 0`
(`Algebraic/AlgPeriodRelation`).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero WithZeroTopology
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- `x_j = θ^{q^j}`. -/
def xT (j : ℕ) : KInf F := theta ^ (q F ^ j)

theorem w_xT (j : ℕ) : w (xT (F := F) j) = exp ((q F ^ j : ℕ) : ℤ) := by
  rw [xT, map_pow, w_theta, ← exp_nsmul]
  simp

theorem xT_ne_zero (j : ℕ) : xT (F := F) j ≠ 0 := fun h => by
  have := w_xT (F := F) j
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm

theorem xT_injective : Function.Injective (xT (F := F)) := fun a b h => by
  have := congrArg w h
  rw [w_xT, w_xT] at this
  have h2 : ((q F ^ a : ℕ) : ℤ) = ((q F ^ b : ℕ) : ℤ) := exp_injective this
  exact Nat.pow_right_injective Fintype.one_lt_card (by exact_mod_cast h2)

/-- **Lagrange interpolation of `1` at `0`** at the nodes `x_0, …, x_N`. -/
theorem sum_lagrange_xT (N : ℕ) :
    ∑ h ∈ Finset.range (N + 1),
      ∏ j ∈ (Finset.range (N + 1)).erase h, xT (F := F) j / (xT j - xT h) = 1 := by
  have hsum := Lagrange.sum_basis (s := Finset.range (N + 1)) (v := xT (F := F))
    xT_injective.injOn ⟨0, by simp⟩
  have := congrArg (Polynomial.eval 0) hsum
  rw [eval_finsetSum, eval_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Lagrange.basis, eval_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub,
    div_eq_mul_inv, ← neg_sub, inv_neg]
  ring

/-- Splitting a product over `{0..N} \ {h}` at `h`. -/
theorem prod_erase_split {M : Type*} [CommMonoid M] (g : ℕ → M) {h N : ℕ} (hN : h ≤ N) :
    ∏ j ∈ (Finset.range (N + 1)).erase h, g j =
      (∏ j ∈ Finset.range h, g j) * ∏ i ∈ Finset.range (N - h), g (h + 1 + i) := by
  classical
  set g' := Function.update g h 1
  have e1 : ∏ j ∈ (Finset.range (N + 1)).erase h, g j =
      ∏ j ∈ (Finset.range (N + 1)).erase h, g' j :=
    Finset.prod_congr rfl fun j hj =>
      (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _).symm
  rw [e1, Finset.prod_erase _ (by simp [g'])]
  rw [show N + 1 = h + 1 + (N - h) by omega, Finset.prod_range_add, Finset.prod_range_succ]
  simp only [g', Function.update_self, mul_one]
  congr 1
  · exact Finset.prod_congr rfl fun j hj =>
      Function.update_of_ne (by simp only [Finset.mem_range] at hj; omega) _ _
  · exact Finset.prod_congr rfl fun i _ => Function.update_of_ne (by omega) _ _

/-- The head `∏_{j<h} x_j/(x_j - x_h)`. -/
def lagHead (h : ℕ) : KInf F := ∏ j ∈ Finset.range h, xT j / (xT j - xT h)

/-- The tail `∏_{i<n} (1 - x_h/x_{h+1+i})`. -/
def lagTail (h n : ℕ) : KInf F := ∏ i ∈ Finset.range n, (1 - xT h / xT (h + 1 + i))

/-- The Lagrange weight factors as head times inverse tail. -/
theorem lagrange_weight_eq {h N : ℕ} (hN : h ≤ N) :
    ∏ j ∈ (Finset.range (N + 1)).erase h, xT (F := F) j / (xT j - xT h) =
      lagHead h * (lagTail h (N - h))⁻¹ := by
  rw [prod_erase_split _ hN, lagHead, lagTail, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hx : xT (F := F) (h + 1 + i) ≠ 0 := xT_ne_zero _
  have hne : xT (F := F) (h + 1 + i) - xT h ≠ 0 :=
    sub_ne_zero.mpr (xT_injective.ne (by omega))
  field_simp

/-- The `q^h`-power Frobenius on `K_∞`. -/
theorem frobKInf_apply (h : ℕ) (x : KInf F) :
    ((FiniteField.frobeniusAlgHom F (KInf F)) ^ h) x = x ^ (q F ^ h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', AlgHom.mul_apply, ih]
    change (x ^ q F ^ h) ^ Fintype.card F = _
    rw [← pow_mul, pow_succ]
    rfl

theorem pow_q_sub (h : ℕ) (x y : KInf F) : (x - y) ^ (q F ^ h) = x ^ (q F ^ h) - y ^ (q F ^ h) := by
  rw [← frobKInf_apply, map_sub, frobKInf_apply, frobKInf_apply]

/-- The tails are the Frobenius twists of the partial products of `H`. -/
theorem lagTail_eq (h n : ℕ) : lagTail (F := F) h n = Hpartial n ^ (q F ^ h) := by
  rw [lagTail, Hpartial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_q_sub, one_pow]
  congr 1
  have hq : 1 ≤ q F := Fintype.card_pos
  have hθ : (theta : KInf F) ≠ 0 := by
    intro h0; have := w_theta (F := F); rw [h0, map_zero] at this; exact exp_ne_zero this.symm
  have hexp : q F ^ (h + 1 + i) = q F ^ h + (q F ^ (i + 1) - 1) * q F ^ h := by
    have : q F ^ h ≤ q F ^ (i + 1) * q F ^ h :=
      Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    rw [show h + 1 + i = h + (i + 1) by ring, pow_add, Nat.sub_mul, one_mul,
      mul_comm (q F ^ h) (q F ^ (i + 1))]
    omega
  rw [xT, xT, hexp, pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hθ), ← inv_pow,
    show (theta : KInf F)⁻¹ = u by rw [theta, inv_inv], ← pow_mul, mul_comm]

theorem w_lagHead_le (h : ℕ) : w (lagHead (F := F) h) ≤ exp (-(h : ℤ)) := by
  have hq : 1 < q F := Fintype.one_lt_card
  rw [lagHead, map_prod]
  calc ∏ j ∈ Finset.range h, w (xT (F := F) j / (xT j - xT h))
      ≤ ∏ _j ∈ Finset.range h, exp (-1 : ℤ) := by
        refine Finset.prod_le_prod fun j hj => ?_
        have hjh : j < h := Finset.mem_range.mp hj
        have hlt : q F ^ j < q F ^ h := Nat.pow_lt_pow_right hq hjh
        have hsub : w (xT (F := F) j - xT h) = w (xT (F := F) h) := by
          refine w.map_sub_eq_of_lt_right ?_
          rw [w_xT, w_xT, exp_lt_exp]; exact_mod_cast hlt
        rw [map_div₀, hsub, w_xT, w_xT, ← exp_sub, exp_le_exp]
        omega
    _ = exp (-(h : ℤ)) := by rw [Finset.prod_const, Finset.card_range, ← exp_nsmul]; simp

/-- The terms `T_h = ∏_{j<h} x_j/(x_j - x_h) · H^{-q^h}`. -/
def periodRelTerm (h : ℕ) : KInf F := lagHead h * (H ^ (q F ^ h))⁻¹

theorem w_periodRelTerm_le (h : ℕ) : w (periodRelTerm (F := F) h) ≤ exp (-(h : ℤ)) := by
  rw [periodRelTerm, map_mul, map_inv₀, map_pow, w_H, one_pow, inv_one, mul_one]
  exact w_lagHead_le h

/-- `w(H - H_n) ≤ exp(-(n + 1))`. -/
theorem w_H_sub_Hpartial_le (n : ℕ) :
    w (H (F := F) - Hpartial n) ≤ exp (-((n + 1 : ℕ) : ℤ)) := by
  have hsteps : ∀ i ≥ n, w (Hpartial (F := F) (i + 1) - Hpartial i) ≤ exp (-((n + 1 : ℕ) : ℤ)) := by
    intro i hi
    rw [w_Hpartial_step, exp_le_exp]
    have := index_le_period_exponent (F := F) i
    omega
  have hle := w_sub_le_of_steps hsteps n le_rfl
  have hw : Tendsto (fun m => w (Hpartial (F := F) m - Hpartial n)) atTop
      (𝓝 (w (H (F := F) - Hpartial n))) :=
    ((Valued.continuous_valuation_of_surjective (LaurentSeries.valuation_surjective F)).tendsto _).comp
      (tendsto_Hpartial.sub_const _)
  exact le_of_tendsto hw (eventually_atTop.mpr ⟨n, fun m hm => hle m hm⟩)

theorem nat_bound (m h q : ℕ) (hq : 2 ≤ q) : m + h + 1 ≤ (m + 1) * q ^ h := by
  have h1 : h + 1 ≤ q ^ h := Nat.lt_pow_self (by omega)
  nlinarith

/-- The weight error: `w(T_h - weight_{N,h}) ≤ exp(-(N + 1))`. -/
theorem w_periodRelTerm_sub_le {h N : ℕ} (hN : h ≤ N) :
    w (periodRelTerm (F := F) h -
      ∏ j ∈ (Finset.range (N + 1)).erase h, xT (F := F) j / (xT j - xT h)) ≤
      exp (-((N + 1 : ℕ) : ℤ)) := by
  have hq : 2 ≤ q F := Fintype.one_lt_card
  rw [lagrange_weight_eq hN, periodRelTerm, ← mul_sub, map_mul, lagTail_eq]
  have hH : H (F := F) ≠ 0 := H_ne_zero
  have hP : Hpartial (F := F) (N - h) ≠ 0 := by
    intro h0; have := w_Hpartial (F := F) (N - h); rw [h0, map_zero] at this
    exact zero_ne_one this
  rw [inv_sub_inv (pow_ne_zero _ hH) (pow_ne_zero _ hP), map_div₀, map_mul, map_pow, map_pow,
    w_H, w_Hpartial, one_pow, one_mul, div_one, ← pow_q_sub, map_pow]
  have hA := w_lagHead_le (F := F) h
  have hA1 : w (lagHead (F := F) h) ≤ 1 := hA.trans (by rw [← exp_zero, exp_le_exp]; omega)
  calc w (lagHead (F := F) h) * w (Hpartial (N - h) - H) ^ (q F ^ h)
      ≤ 1 * (exp (-((N - h + 1 : ℕ) : ℤ))) ^ (q F ^ h) := by
        refine mul_le_mul' hA1 (pow_le_pow_left₀ (zero_le) ?_ _)
        rw [w.map_sub_swap]; exact w_H_sub_Hpartial_le _
    _ ≤ exp (-((N + 1 : ℕ) : ℤ)) := by
        rw [one_mul, ← exp_nsmul, exp_le_exp, nsmul_eq_mul]
        have := nat_bound (N - h) h (q F) hq
        have h2 : N + 1 ≤ (N - h + 1) * q F ^ h := by
          have : N - h + h + 1 = N + 1 := by omega
          omega
        push_cast
        nlinarith

/-- **The period relation in `K_∞`**: `∑_h T_h = 1`. -/
theorem hasSum_periodRelTerm : HasSum (periodRelTerm (F := F)) 1 := by
  let : NonarchimedeanAddGroup (KInf F) := laurent_nonarchimedean
  have hsum : Summable (periodRelTerm (F := F)) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_zero_of_w_le_neg_index w_periodRelTerm_le
  -- the partial sums tend to `1`
  have hpart : Tendsto (fun N => ∑ h ∈ Finset.range (N + 1), periodRelTerm (F := F) h) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N => ∑ h ∈ Finset.range (N + 1), periodRelTerm (F := F) h - 1) atTop
        (𝓝 0) := by
      refine tendsto_zero_of_w_le_neg_index fun N => ?_
      rw [← sum_lagrange_xT (F := F) N, ← Finset.sum_sub_distrib]
      refine (w.map_sum_le fun h hh => (w_periodRelTerm_sub_le
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))).trans ?_)
      rw [exp_le_exp]; omega
    simpa using h0.add_const 1
  have h1 := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have := tendsto_nhds_unique h1 hpart
  rw [← this]
  exact hsum.hasSum

end

end Carlitz
