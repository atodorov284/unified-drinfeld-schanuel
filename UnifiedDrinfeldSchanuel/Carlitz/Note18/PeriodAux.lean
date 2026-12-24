module

public import UnifiedDrinfeldSchanuel.Carlitz.Note18.PeriodMatrix
public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Auxiliary

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The auxiliary value of [P, §5.3] and its period part (`α = 1`)

`z_n = -∑_r c'_r C_r P^{(r)}(X_r, b_r)` ([P, (5.17)]). Under the relation `P(x, H) = 0`
it splits as `U_per + U_exp` ([P, (5.18)–(5.19)], `aux_eq`). The period part is a series in
`θ^{-lM}` whose coefficients below `ν` vanish by the cofactor equations, and whose
`ν`-th coefficient converges to the nonzero target limit. Hence
`w(U_per) = |c| · θ^{-νM}` for all large `n` (`eventually_w_auxPer`, [P, (5.20)]).
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

namespace KernelRel

variable (R : KernelRel F) (L ν D g : ℕ) (Γ : Finset ℕ) (B T : ℕ)

/-- The approximant `A_{b,r} = C_r P_b^{(r)}(X_r)` of row `b` in column `r`. -/
def appr (n r b : ℕ) : KInf F := R.colMul D g n r * R.pval r n b

/-- `C_r P^{(r)}(X_r, b_r)`. -/
def alignedSum (n r : ℕ) : KInf F := ∑ b ∈ R.P.support, R.appr D g n r b * prefixPow n r ^ b

/-- The auxiliary value `z_n` ([P, (5.17)]). -/
def aux (n : ℕ) : KInf F :=
  -∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r * R.alignedSum D g n r.val

/-- The period part `U_per` ([P, (5.18)]). -/
def auxPer (n : ℕ) : KInf F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
    ∑ b ∈ R.P.support, R.appr D g n r.val b * prefixPow n r.val ^ b *
      (periodTail b r.val n - 1)

/-- The exponential part `U_exp`, with all cross terms ([P, (5.19)]). -/
def auxExp (n : ℕ) : KInf F :=
  ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
    ∑ b ∈ R.P.support, R.colMul D g n r.val *
      (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pval r.val n b) *
        prefixPow n r.val ^ b * periodTail b r.val n

/-- Under the relation, `z_n = U_per + U_exp`. -/
theorem aux_eq (hrel : R.relValue R.x H = 0) (n : ℕ) (hn : R.dim L D Γ B T ≤ n) :
    R.aux L ν D g Γ B T n = R.auxPer L ν D g Γ B T n + R.auxExp L ν D g Γ B T n := by
  rw [aux, auxPer, auxExp, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hr : r.val ≤ scaleIndex F n := by
    have := r.isLt
    simp only [scaleIndex]
    omega
  have hzero : ∑ b ∈ R.P.support,
      R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) * prefixPow n r.val ^ b *
        periodTail b r.val n = 0 := by
    have h := R.evalTwRel_eq_zero hrel r.val
    rw [evalTwRel] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_assoc, ← H_pow_eq_prefix_mul_tail b r.val n hr]
  rw [← mul_neg, ← mul_add, alignedSum, ← Finset.sum_add_distrib]
  congr 1
  have key : ∑ b ∈ R.P.support, (R.appr D g n r.val b * prefixPow n r.val ^ b *
        (periodTail b r.val n - 1) +
      R.colMul D g n r.val *
        (R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) - R.pval r.val n b) *
          prefixPow n r.val ^ b * periodTail b r.val n) =
      R.colMul D g n r.val * ∑ b ∈ R.P.support,
        R.evalTw r.val (fun i => R.x i ^ (q F ^ r.val)) (R.P.coeff b) * prefixPow n r.val ^ b *
          periodTail b r.val n -
        ∑ b ∈ R.P.support, R.appr D g n r.val b * prefixPow n r.val ^ b := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [appr]
    ring
  rw [key, hzero, mul_zero, zero_sub]

/-- The coefficient of `θ^{-lM}` in `U_per`. -/
def perCoeff (n l : ℕ) : KInf F :=
  if l = 0 then 0 else
    ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
      ∑ b ∈ R.P.support, R.appr D g n r.val b * prefixPow n r.val ^ b *
        periodCoeffMap r.val (periodCoeff F b l)

theorem hasSum_auxPer (n : ℕ) (hn : R.dim L D Γ B T ≤ n) :
    HasSum (fun l => R.perCoeff L ν D g Γ B T n l * (u : KInf F) ^ (scale F n * l))
      (R.auxPer L ν D g Γ B T n) := by
  have hone (b r : ℕ) (hr : r ≤ scaleIndex F n) :
      HasSum (fun l => if l = 0 then 0 else periodTerm (F := F) b r n l)
        (periodTail b r n - 1) := by
    have h := (hasSum_periodTerm (F := F) b r n hr).sub (hasSum_ite_eq 0 (1 : KInf F))
    convert h using 1
    funext l
    by_cases hl : l = 0
    · subst hl
      simp [periodTerm]
    · simp [hl]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin (R.dim L D Γ B T + 1)))) (fun r _ =>
    (hasSum_sum (s := R.P.support) (fun b _ =>
      (hone b r.val (by have := r.isLt; simp only [scaleIndex]; omega)).mul_left
        (R.appr D g n r.val b * prefixPow n r.val ^ b))).mul_left (R.cof L ν D g Γ B T n r))
  rw [auxPer]
  convert hsum using 1
  funext l
  by_cases hl : l = 0
  · simp [perCoeff, hl]
  · simp only [perCoeff, hl, ↓reduceIte, periodTerm, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    ring

/-- For `l ≠ 0` only the positive period degrees contribute. -/
theorem sum_support_eq_sum_Iplus (n r l : ℕ) (hl : l ≠ 0) :
    ∑ b ∈ R.P.support, R.appr D g n r b * prefixPow n r ^ b * periodCoeffMap r (periodCoeff F b l) =
      ∑ b ∈ R.Iplus, R.appr D g n r b * prefixPow n r ^ b *
        periodCoeffMap r (periodCoeff F b l) := by
  rw [Iplus, Finset.sum_filter_of_ne]
  intro b _ hne
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [periodCoeff_zero_power l hl, map_zero, mul_zero] at hne
    exact absurd rfl hne
  · exact hb

/-- Low period coefficients are combinations of the period rows, so the cofactor vector
annihilates them ([P, §5.3], first paragraph). -/
theorem sum_cof_period_eq_zero (n l : ℕ) (hl : l ≠ 0)
    (hdeg : ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L) :
    ∑ r : Fin (R.dim L D Γ B T + 1), R.cof L ν D g Γ B T n r *
      ∑ b ∈ R.Iplus, R.appr D g n r.val b * prefixPow n r.val ^ b *
        periodCoeffMap r.val (periodCoeff F b l) = 0 := by
  classical
  let α : R.PRow L → F := fun x => (periodCoeff F x.1 l).coeff (x.2.val + 1)
  have hcomb (r : ℕ) : ∑ b ∈ R.Iplus, R.appr D g n r b * prefixPow n r ^ b *
      periodCoeffMap r (periodCoeff F b l) =
      ∑ x : R.PRow L, algebraMap F (KInf F) (α x) *
        R.matEntry L ν D g Γ B T n (Sum.inl (some x)) r := by
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort R.Iplus]
    apply Finset.sum_congr rfl
    intro b _
    rw [AffineData.periodCoeffMap_eq_sum r L _ (hdeg b b.2) (periodCoeff_const_eq_zero _ _ hl),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp only [matEntry, BlockSystem.entry, rowBlock, id, zero_mul, mul_zero, pow_zero, one_mul,
      normEntry, appr, α]
    ring
  simp_rw [hcomb, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x _
  have h := R.sum_matEntry_mul_cof L ν D g Γ B T (Sum.inl (some x)) (by simp) n
  calc
    _ = algebraMap F (KInf F) (α x) *
        ∑ r : Fin (R.dim L D Γ B T + 1),
          (R.matEntry L ν D g Γ B T n (Sum.inl (some x)) r.val * R.cof L ν D g Γ B T n r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = 0 := by rw [h, mul_zero]

variable {R L ν D g Γ B T}

/-- [P, (5.20)]: the first surviving period coefficient fixes the valuation of `U_per`. -/
theorem eventually_w_auxPer (hν : ν ≠ 0)
    (hlow : ∀ l < ν, ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L)
    {c : KInf F} (hc : c ≠ 0)
    (hlim : Tendsto (fun n => ∑ r : Fin (R.dim L D Γ B T + 1),
      R.matEntry L ν D g Γ B T n (Sum.inl none) r.val * R.cof L ν D g Γ B T n r) atTop (𝓝 c))
    (hcof : ∀ r, ∃ C : ℤ, ∀ᶠ n in atTop, w (R.cof L ν D g Γ B T n r) ≤ exp C)
    (happr : ∀ r b, ∃ C : ℤ, ∀ᶠ n in atTop, w (R.appr D g n r b) ≤ exp C) :
    ∀ᶠ n in atTop, w (R.auxPer L ν D g Γ B T n) = exp ((w c).log - (scale F n * ν : ℕ)) := by
  classical
  obtain ⟨Cc, hCc⟩ := exists_eventually_w_le_all (F := F) hcof
  obtain ⟨Ca, hCa⟩ := exists_eventually_w_le_all (F := F)
    (f := fun (x : Fin (R.dim L D Γ B T + 1) × {b // b ∈ R.P.support}) n =>
      R.appr D g n x.1.val x.2) (fun x => happr x.1.val x.2)
  apply eventually_w_period_series (a := R.perCoeff L ν D g Γ B T) (C := Cc + Ca)
    (D := (q F ^ R.dim L D Γ B T : ℕ)) AffineData.tendsto_scale hc
  · refine hlim.congr (fun n => ?_)
    simp only [perCoeff, hν, ↓reduceIte, R.sum_support_eq_sum_Iplus D g n _ ν hν]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
    simp only [matEntry, BlockSystem.entry, rowBlock, id, zero_mul, mul_zero, pow_zero, one_mul,
      normEntry, appr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · refine Eventually.of_forall (fun n l hl => ?_)
    by_cases hl0 : l = 0
    · simp [perCoeff, hl0]
    · simp only [perCoeff, hl0, ↓reduceIte, R.sum_support_eq_sum_Iplus D g n _ l hl0]
      exact R.sum_cof_period_eq_zero L ν D g Γ B T n l hl0 (hlow l hl)
  · filter_upwards [hCc, hCa] with n hn hna l
    by_cases hl0 : l = 0
    · simp [perCoeff, hl0]
    simp only [perCoeff, hl0, ↓reduceIte]
    apply w.map_sum_le
    intro r _
    rw [map_mul, show Cc + Ca + ((q F ^ R.dim L D Γ B T : ℕ) : ℤ) * l =
      Cc + (Ca + ((q F ^ R.dim L D Γ B T : ℕ) : ℤ) * l) by ring, exp_add]
    apply mul_le_mul' (hn r)
    apply w.map_sum_le
    intro b hb
    rw [map_mul, map_mul, map_pow, w_prefixPow, one_pow, mul_one, exp_add]
    apply mul_le_mul' (hna (r, ⟨b, hb⟩))
    refine (w_periodCoeffMap_le r.val (periodCoeff_natDegree_le_index b l)).trans
      (exp_le_exp.mpr ?_)
    have hq : 0 < q F := Fintype.card_pos
    have h := Nat.mul_le_mul_right l
      (Nat.pow_le_pow_right hq (Nat.lt_succ_iff.mp r.isLt))
    push_cast at h ⊢
    linarith
  · filter_upwards [eventually_ge_atTop (R.dim L D Γ B T)] with n hn
    exact R.hasSum_auxPer L ν D g Γ B T n hn

end KernelRel

end

end Carlitz
