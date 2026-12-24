module

public import UnifiedDrinfeldSchanuel.Carlitz.Assembly.Combinations
public import UnifiedDrinfeldSchanuel.Carlitz.Cancellation.PeriodDominance

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # The rational auxiliary value and its valuation (Note 15, §8)

`x_n = -∑_r c_r A_r` with `A_r = ∑_{b ∈ I} X_{b,r} b_r^b`. Under the relation,
`x_n = U_per + U_exp`. The period part has valuation exactly `νM + O(1)`;
the exponential part, including all cross terms, is strictly smaller.
Hence (11): `w(x_n) = exp(log w(λ) - νM)` for all large `n`.
-/

namespace Carlitz

open Polynomial Filter Topology WithZero
open MonoidWithZeroHom.ValueGroup₀

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Finitely many eventually bounded sequences are eventually bounded together. -/
theorem exists_eventually_w_le_all {ι : Type*} [Fintype ι] {f : ι → ℕ → KInf F}
    (h : ∀ i, ∃ C : ℤ, ∀ᶠ n in atTop, w (f i n) ≤ exp C) :
    ∃ C : ℤ, ∀ᶠ n in atTop, ∀ i, w (f i n) ≤ exp C := by
  classical
  choose C hC using h
  refine ⟨∑ i, |C i|, ?_⟩
  rw [eventually_all]
  intro i
  filter_upwards [hC i] with n hn
  refine hn.trans (exp_le_exp.mpr ?_)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

namespace AffineData

variable (R : AffineData F)

/-- `A_r = ∑_{b ∈ I} X_{b,r} b_r^b`. -/
def alignedSum (n r : ℕ) : KInf F := ∑ b ∈ R.I, R.approx b r n * prefixPow n r ^ b

/-- The auxiliary value `x_n`. -/
def aux (L ν g n : ℕ) : KInf F :=
  -∑ r : Fin (R.dim L g + 1), R.coeffVec L ν g n r * R.alignedSum n r.val

/-- The period part `U_per`. -/
def auxPer (L ν g n : ℕ) : KInf F :=
  ∑ r : Fin (R.dim L g + 1), R.coeffVec L ν g n r *
    ∑ b ∈ R.I, R.approx b r.val n * prefixPow n r.val ^ b * (periodTail b r.val n - 1)

/-- The exponential part `U_exp`, with all cross terms. -/
def auxExp (L ν g n : ℕ) : KInf F :=
  ∑ r : Fin (R.dim L g + 1), R.coeffVec L ν g n r *
    ∑ b ∈ R.I, (R.value b ^ (q F ^ r.val) - R.approx b r.val n) * prefixPow n r.val ^ b *
      periodTail b r.val n

/-- Under the relation, `x_n = U_per + U_exp`. -/
theorem aux_eq (L ν g n : ℕ) (hn : R.dim L g ≤ n)
    (hrel : ∑ b ∈ R.I, R.value b * H ^ b = 0) :
    R.aux L ν g n = R.auxPer L ν g n + R.auxExp L ν g n := by
  rw [aux, auxPer, auxExp, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hr : r.val ≤ scaleIndex F n := by
    have := r.isLt
    simp only [scaleIndex]
    omega
  have hzero : ∑ b ∈ R.I, R.value b ^ (q F ^ r.val) * prefixPow n r.val ^ b *
      periodTail b r.val n = 0 := by
    have h := congrArg (tailFrobenius (F := F) r.val) hrel
    rw [map_sum, map_zero] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_mul, map_pow, tailFrobenius_apply, tailFrobenius_apply,
      mul_assoc, ← H_pow_eq_prefix_mul_tail b r.val n hr]
  rw [← mul_neg, ← mul_add, alignedSum, ← Finset.sum_add_distrib]
  congr 1
  have key : ∑ b ∈ R.I, (R.approx b r.val n * prefixPow n r.val ^ b * (periodTail b r.val n - 1) +
      (R.value b ^ (q F ^ r.val) - R.approx b r.val n) * prefixPow n r.val ^ b *
        periodTail b r.val n) =
      ∑ b ∈ R.I, R.value b ^ (q F ^ r.val) * prefixPow n r.val ^ b * periodTail b r.val n -
        ∑ b ∈ R.I, R.approx b r.val n * prefixPow n r.val ^ b := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [key, hzero, zero_sub]

/-- The coefficient of `θ^{-lM}` in `U_per`. -/
def perCoeff (L ν g n l : ℕ) : KInf F :=
  if l = 0 then 0 else
    ∑ r : Fin (R.dim L g + 1), R.coeffVec L ν g n r *
      ∑ b ∈ R.I, R.approx b r.val n * prefixPow n r.val ^ b *
        periodCoeffMap r.val (periodCoeff F b l)

theorem hasSum_auxPer (L ν g n : ℕ) (hn : R.dim L g ≤ n) :
    HasSum (fun l => R.perCoeff L ν g n l * (u : KInf F) ^ (scale F n * l))
      (R.auxPer L ν g n) := by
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
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin (R.dim L g + 1)))) (fun r _ =>
    (hasSum_sum (s := R.I) (fun b _ =>
      (hone b r.val (by have := r.isLt; simp only [scaleIndex]; omega)).mul_left
        (R.approx b r.val n * prefixPow n r.val ^ b))).mul_left (R.coeffVec L ν g n r))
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

theorem sum_I_eq_sum_Iplus (h0 : 0 ∉ R.Iplus) (n r l : ℕ) (hl : l ≠ 0) :
    ∑ b ∈ R.I, R.approx b r n * prefixPow n r ^ b * periodCoeffMap r (periodCoeff F b l) =
      ∑ b ∈ R.Iplus, R.approx b r n * prefixPow n r ^ b * periodCoeffMap r (periodCoeff F b l) := by
  rw [I, Finset.sum_insert h0, periodCoeff_zero_power l hl, map_zero, mul_zero, zero_add]

theorem tendsto_scale : Tendsto (scale F) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  have hq : 1 < q F := Fintype.one_lt_card
  calc
    n ≤ scaleIndex F n + 1 := by simp only [scaleIndex]; omega
    _ ≤ scale F n := (Nat.lt_pow_self hq).le

/-- The valuation of the period part, from the first surviving coefficient. -/
theorem eventually_w_auxPer (L ν g : ℕ) (h0 : 0 ∉ R.Iplus) (hν : ν ≠ 0)
    (hlow : ∀ l < ν, ∀ b ∈ R.Iplus, (periodCoeff F b l).natDegree ≤ L)
    {c : KInf F} (hc : c ≠ 0)
    (hlim : Tendsto (fun n => ∑ r : Fin (R.dim L g + 1),
      R.entry L ν g n (Sum.inl none) r.val * R.coeffVec L ν g n r) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, w (R.auxPer L ν g n) = exp ((w c).log - (scale F n * ν : ℕ)) := by
  classical
  obtain ⟨Cc, hCc⟩ := exists_eventually_w_le_all (F := F)
    (fun r : Fin (R.dim L g + 1) => R.coeffVec_bounded L ν g r)
  obtain ⟨Ca, hCa⟩ := exists_eventually_w_le_all (F := F)
    (f := fun (x : Fin (R.dim L g + 1) × {b // b ∈ R.I}) n => R.approx x.2 x.1.val n)
    (fun x => eventually_w_le_exp_of_tendsto (R.tendsto_approx x.2 x.1.val))
  apply eventually_w_period_series (a := R.perCoeff L ν g) (C := Cc + Ca)
    (D := (q F ^ R.dim L g : ℕ)) tendsto_scale hc
  · refine hlim.congr (fun n => ?_)
    simp only [perCoeff, hν, ↓reduceIte, R.sum_I_eq_sum_Iplus h0 n _ ν hν]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
    rfl
  · refine Eventually.of_forall (fun n l hl => ?_)
    by_cases hl0 : l = 0
    · simp [perCoeff, hl0]
    · simp only [perCoeff, hl0, ↓reduceIte, R.sum_I_eq_sum_Iplus h0 n _ l hl0]
      exact R.sum_coeffVec_period_eq_zero L ν g l n hl0 (hlow l hl)
  · filter_upwards [hCc, hCa] with n hn hna l
    by_cases hl0 : l = 0
    · simp [perCoeff, hl0]
    simp only [perCoeff, hl0, ↓reduceIte]
    apply w.map_sum_le
    intro r _
    rw [map_mul, show Cc + Ca + ((q F ^ R.dim L g : ℕ) : ℤ) * l =
      Cc + (Ca + ((q F ^ R.dim L g : ℕ) : ℤ) * l) by ring, exp_add]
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
  · filter_upwards [eventually_ge_atTop (R.dim L g)] with n hn
    exact R.hasSum_auxPer L ν g n hn

end AffineData

end

end Carlitz
