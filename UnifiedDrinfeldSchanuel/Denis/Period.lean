module

public import UnifiedDrinfeldSchanuel.Exponential.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Period contraction for rank-one Drinfeld modules (`Q₀`-Carlitz exponential, `κ₁ = 1`)

Auxiliary file for D2 (`Denis/Basic`, `exists_carlitz_period`). The main result
`exists_period_base` constructs a nonzero period `π = θ w` of the rank-one exponential
`e_φ(Z) = ∑ c_n Z^{Q₀^n}` with `(θ^{Q₀^n} - θ) c_{n+1} = c_n^{Q₀}` by contraction on the disc
of radius `‖λ‖`, where `λ^{Q₀-1} = -θ`. The contraction estimate uses the explicit coefficient
norms `‖c_n‖ = q^{-n Q₀^n}`.
-/

namespace DenisAxSchanuel

open PowerSeries
open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- The rank-one Carlitz module `φ_T(Z) = θZ + Z^q` (`s = 1`, `r = 1`, `κ₁ = 1`). -/
noncomputable def baseData (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) [NormedField K]
    [Algebra (RatFunc Fq) K] : DrinfeldData Fq K where
  s := 1
  s_pos := Nat.one_pos
  r := 1
  r_pos := Nat.one_pos
  κ := fun j => if j = 1 then 1 else 0
  κ_alg := fun j => by
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  κ_top := by simp
  κ_supp := fun j hj => by
    rcases hj with h | h
    · simp [h]
    · have : j ≠ 1 := by omega
      simp [this]

variable [CinfField Fq K]

/-! ### Helpers for B4: contraction to a Carlitz period of `C^{(r)}` -/

private lemma baseData_Q0_eq (r : ℕ) (hr : 0 < r) :
    (baseData Fq K).Q0 = Fintype.card Fq := by simp [DrinfeldData.Q0, baseData]

private lemma baseData_two_le_Q0 (r : ℕ) (hr : 0 < r) :
    2 ≤ (baseData Fq K).Q0 := by
  have hq : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  rw [baseData_Q0_eq r hr]; exact hq

private lemma carlitzRank_norm_theta_pow_Q0_sub {r : ℕ} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m) :
    ‖theta Fq K ^ ((baseData Fq K).Q0 ^ m) - theta Fq K‖ =
      (Fintype.card Fq : ℝ) ^ ((baseData Fq K).Q0 ^ m) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set q : ℕ := Fintype.card Fq with hqdef
  set Q0 : ℕ := (baseData Fq K).Q0 with hQdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hQ2 : 2 ≤ Q0 := baseData_two_le_Q0 r hr
  have hQm2 : 2 ≤ Q0 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      _ ≤ Q0 ^ m := Nat.pow_le_pow_left hQ2 m
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hpow_gt : (q : ℝ) < (q : ℝ) ^ (Q0 ^ m) := by
    simpa using pow_lt_pow_right₀ hqR (by omega : 1 < Q0 ^ m)
  have hna : ‖theta Fq K ^ (Q0 ^ m)‖ = (q : ℝ) ^ (Q0 ^ m) := by
    rw [norm_pow, CinfField.norm_theta]
  have hnb : ‖theta Fq K‖ = (q : ℝ) := CinfField.norm_theta
  have hne : ‖theta Fq K ^ (Q0 ^ m)‖ ≠ ‖-theta Fq K‖ := by
    rw [norm_neg, hna, hnb]
    exact ne_of_gt hpow_gt
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (x := theta Fq K ^ (Q0 ^ m)) (y := -theta Fq K) hne
  have hsub : theta Fq K ^ (Q0 ^ m) - theta Fq K =
      theta Fq K ^ (Q0 ^ m) + (-theta Fq K) := by ring
  rw [hsub, hmax, max_eq_left]
  · rw [hna]
  · rw [norm_neg, hna, hnb]
    exact le_of_lt hpow_gt

private lemma carlitzRank_expCoeff_norm (r : ℕ) (hr : 0 < r) (m : ℕ) :
    ‖(baseData Fq K).expCoeff m‖ =
      ((Fintype.card Fq : ℝ) ^ (m * (baseData Fq K).Q0 ^ m))⁻¹ := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set φ := baseData Fq K with hφ
  set q : ℕ := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · simp [hφ, DrinfeldData.expCoeff]
    · have hrec : φ.expCoeff (k + 1) =
          (theta Fq K ^ (φ.Q0 ^ (k + 1)) - theta Fq K)⁻¹ * (φ.expCoeff k) ^ φ.Q0 := by
        simp [hφ, DrinfeldData.expCoeff, baseData, Finset.sum_range_one]
      rw [hrec, norm_mul, norm_inv, norm_pow,
        carlitzRank_norm_theta_pow_Q0_sub (Fq := Fq) (K := K) (r := r) hr (m := k + 1) (by omega),
        ih k (by omega)]
      have hQpos : 0 < φ.Q0 :=
        lt_of_lt_of_le (by norm_num : 0 < 2) (baseData_two_le_Q0 (Fq := Fq) (K := K) r hr)
      -- target arithmetic
      have h1 : ((q : ℝ) ^ (k * φ.Q0 ^ k))⁻¹ ^ φ.Q0 =
          ((q : ℝ) ^ (k * φ.Q0 ^ k * φ.Q0))⁻¹ := by
        rw [inv_pow, ← pow_mul]
      rw [h1, ← mul_inv, ← pow_add]
      congr 1
      have hpow : φ.Q0 ^ (k + 1) = φ.Q0 ^ k * φ.Q0 := pow_succ _ _
      rw [hpow]
      ring


private lemma norm_sum_le_of_forall_le_aux {ι : Type*} [DecidableEq ι] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      exact max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma norm_pow_sub_pow_le_aux [IsUltrametricDist K] {x y : K} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hR : 0 ≤ R) (N : ℕ) :
    ‖x ^ N - y ^ N‖ ≤ ‖x - y‖ * R ^ (N - 1) := by
  have hfactor : x ^ N - y ^ N =
      (x - y) * ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i) :=
    ((Commute.all x y).mul_geom_sum₂ N).symm
  rw [hfactor, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hN : N = 0
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact pow_nonneg hR 0
  · have hsum_bound :
        ‖∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)‖ ≤ R ^ (N - 1) := by
      refine norm_sum_le_of_forall_le_aux _ _ (pow_nonneg hR _) ?_
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow, norm_pow]
      have hxi : ‖x‖ ^ i ≤ R ^ i := pow_le_pow_left₀ (norm_nonneg _) hx i
      have hyi : ‖y‖ ^ (N - 1 - i) ≤ R ^ (N - 1 - i) :=
        pow_le_pow_left₀ (norm_nonneg _) hy (N - 1 - i)
      have hprod :
          ‖x‖ ^ i * ‖y‖ ^ (N - 1 - i) ≤ R ^ i * R ^ (N - 1 - i) :=
        mul_le_mul hxi hyi (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR _)
      refine hprod.trans ?_
      have hexp : i + (N - 1 - i) = N - 1 := by omega
      rw [← pow_add, hexp]
    exact hsum_bound

private lemma geom_sum_Q0_mul {Q0 m : ℕ} (hQ : 1 ≤ Q0) :
    (Q0 - 1) * (∑ j ∈ Finset.range m, Q0 ^ j) = Q0 ^ m - 1 := by
  have hZ : ((Q0 : ℤ) - 1) * (∑ j ∈ Finset.range m, ((Q0 : ℤ) ^ j)) =
      (Q0 : ℤ) ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpowpos : 1 ≤ Q0 ^ m := Nat.one_le_pow m Q0 (by omega)
  have hcast : (((Q0 - 1) * (∑ j ∈ Finset.range m, Q0 ^ j) : ℕ) : ℤ) =
      ((Q0 ^ m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hQ, Nat.cast_sum, Nat.cast_sub hpowpos]
    simp only [Nat.cast_pow] at hZ ⊢
    exact hZ
  exact_mod_cast hcast

private lemma two_mul_sub_one_le (m : ℕ) (hm : 2 ≤ m) :
    2 * m - 1 ≤ (m - 1) * 2 ^ m + 1 := by
  have hpow : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : (m - 1) * 2 ≤ (m - 1) * 2 ^ m := Nat.mul_le_mul_left _ hpow
  have h2 : (m - 1) * 2 = 2 * m - 2 := by omega
  omega


private lemma carlitzRank_expCoeff_succ_step (r : ℕ) (hr : 0 < r) (k : ℕ) :
    (baseData Fq K).expCoeff (k + 1) =
      (theta Fq K ^ ((baseData Fq K).Q0 ^ (k + 1)) -
          theta Fq K)⁻¹ *
        ((baseData Fq K).expCoeff k) ^
          (baseData Fq K).Q0 := by
  simp [DrinfeldData.expCoeff, baseData]

private lemma carlitzRank_expCoeff_succ_mul (r : ℕ) (hr : 0 < r) (k : ℕ) :
    (theta Fq K ^ ((baseData Fq K).Q0 ^ (k + 1)) -
        theta Fq K) *
      (baseData Fq K).expCoeff (k + 1) =
      ((baseData Fq K).expCoeff k) ^
        (baseData Fq K).Q0 := by
  rw [carlitzRank_expCoeff_succ_step r hr k]
  have hden_ne : theta Fq K ^ ((baseData Fq K).Q0 ^ (k + 1)) -
      theta Fq K ≠ 0 := by
    intro h0
    have hn := carlitzRank_norm_theta_pow_Q0_sub (Fq := Fq) (K := K) (r := r) hr
      (m := k + 1) (by omega)
    rw [h0, norm_zero] at hn
    have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      have := Fintype.one_lt_card (α := Fq)
      exact_mod_cast (by omega : 0 < Fintype.card Fq)
    have hpos : (0 : ℝ) < ((Fintype.card Fq : ℝ) ^
        ((baseData Fq K).Q0 ^ (k + 1))) := pow_pos hq _
    linarith
  rw [← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]

private lemma finset_sum_pow_char {ι : Type*} (p k : ℕ) [CharP K p] [Fact (Nat.Prime p)]
    (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
      simp [zero_pow (pow_pos hp0 k).ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow _ _ p k, ih]

private lemma carlitzRank_expVal_theta_mul (r : ℕ) (hr : 0 < r) (u : K) :
    (baseData Fq K).expVal (theta Fq K * u) =
      theta Fq K * (baseData Fq K).expVal u +
        ((baseData Fq K).expVal u) ^ (Fintype.card Fq) := by
  set φ := baseData Fq K with hφ
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  have hQ2 : 2 ≤ φ.Q0 := by
    simpa [φ] using baseData_two_le_Q0 (Fq := Fq) (K := K) r hr
  have hQ0eq : φ.Q0 = Fintype.card Fq := baseData_Q0_eq r hr
  obtain ⟨C₂, hC₂⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  let f : ℕ → K := fun n => φ.expCoeff n * u ^ (φ.Q0 ^ n)
  let g : ℕ → K := fun n => (f n) ^ φ.Q0
  have hsum_f : Summable f :=
    DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC₂ u
  have hsum_ftu : Summable (fun n => φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n)) :=
    DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC₂ (theta Fq K * u)
  have hsum_g : Summable g := by
    have hshift1 : Summable (fun n => φ.expCoeff (n + 1) * (theta Fq K * u) ^ (φ.Q0 ^ (n + 1))) :=
      (summable_nat_add_iff 1).mpr hsum_ftu
    have hshift2 : Summable (fun n => theta Fq K * (φ.expCoeff (n + 1) * u ^ (φ.Q0 ^ (n + 1)))) :=
      ((summable_nat_add_iff 1).mpr hsum_f).mul_left (theta Fq K)
    have hsub := hshift1.sub hshift2
    refine hsub.congr fun n => ?_
    have hrec := carlitzRank_expCoeff_succ_mul (Fq := Fq) (K := K) (r := r) hr n
    have hpow_split : (theta Fq K * u) ^ (φ.Q0 ^ (n + 1)) =
        theta Fq K ^ (φ.Q0 ^ (n + 1)) * u ^ (φ.Q0 ^ (n + 1)) := mul_pow _ _ _
    change φ.expCoeff (n + 1) * (theta Fq K * u) ^ (φ.Q0 ^ (n + 1)) -
        theta Fq K * (φ.expCoeff (n + 1) * u ^ (φ.Q0 ^ (n + 1))) = (f n) ^ φ.Q0
    rw [hpow_split]
    have hcalc : (f n) ^ φ.Q0 =
        ((theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K) * φ.expCoeff (n + 1)) *
            u ^ (φ.Q0 ^ (n + 1)) := by
      simp only [f, g]
      rw [mul_pow, ← pow_mul, ← pow_succ, hrec]
    rw [hcalc]
    ring
  have hpow_tsum : (∑' n, f n) ^ φ.Q0 = ∑' n, g n := by
    haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k0, _, hk0⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    haveI : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    have hQ0pk : φ.Q0 = ringChar Fq ^ (k0 : ℕ) := by
      rw [hQ0eq, hk0]
    have hcont : Continuous fun x : K => x ^ φ.Q0 := continuous_id.pow φ.Q0
    have h1 : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ φ.Q0)
        Filter.atTop (nhds ((∑' n, f n) ^ φ.Q0)) :=
      (hcont.tendsto (∑' n, f n)).comp hsum_f.hasSum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n)
        Filter.atTop (nhds (∑' n, g n)) := hsum_g.hasSum.tendsto_sum_nat
    have hfun : (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ φ.Q0) =
        fun N : ℕ => ∑ n ∈ Finset.range N, g n := by
      funext N
      simp only [g]
      rw [hQ0pk]
      exact finset_sum_pow_char (ringChar Fq) (k0 : ℕ) (Finset.range N) f
    rw [hfun] at h1
    exact tendsto_nhds_unique h1 h2
  have hθ : theta Fq K ≠ 0 := by
    intro h0
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h0, norm_zero] at hn
    have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
      have := Fintype.one_lt_card (α := Fq)
      exact_mod_cast (by omega : 0 < Fintype.card Fq)
    linarith
  let k : ℕ → K := fun n => if n = 0 then 0 else g (n - 1)
  have hterm : ∀ n : ℕ,
      φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n) = theta Fq K * f n + k n := by
    intro n
    rcases n with _ | n
    · simp [f, k, DrinfeldData.expCoeff]
    · simp only [k, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      have hrec := carlitzRank_expCoeff_succ_mul (Fq := Fq) (K := K) (r := r) hr n
      have hpow_split : (theta Fq K * u) ^ (φ.Q0 ^ (n + 1)) =
          theta Fq K ^ (φ.Q0 ^ (n + 1)) * u ^ (φ.Q0 ^ (n + 1)) := mul_pow _ _ _
      rw [hpow_split]
      calc φ.expCoeff (n + 1) * (theta Fq K ^ (φ.Q0 ^ (n + 1)) * u ^ (φ.Q0 ^ (n + 1)))
          = ((theta Fq K ^ (φ.Q0 ^ (n + 1)) - theta Fq K) * φ.expCoeff (n + 1) +
              theta Fq K * φ.expCoeff (n + 1)) * u ^ (φ.Q0 ^ (n + 1)) := by ring
        _ = ((φ.expCoeff n) ^ φ.Q0 + theta Fq K * φ.expCoeff (n + 1)) *
              u ^ (φ.Q0 ^ (n + 1)) := by rw [hrec]
        _ = theta Fq K * (φ.expCoeff (n + 1) * u ^ (φ.Q0 ^ (n + 1))) +
              (φ.expCoeff n * u ^ (φ.Q0 ^ n)) ^ φ.Q0 := by
              rw [mul_pow, ← pow_mul, pow_succ]
              ring
  have hsum_k : Summable k := by
    have hshift : Summable (fun n : ℕ => k (n + 1)) := by
      have : (fun n : ℕ => k (n + 1)) = g := by
        funext n; simp [k]
      rw [this]; exact hsum_g
    exact (summable_nat_add_iff 1).mp hshift
  have htsum_k : (∑' n, k n) = ∑' n, g n := by
    rw [hsum_k.tsum_eq_zero_add]
    have : (fun n : ℕ => k (n + 1)) = g := by funext n; simp [k]
    simp [k, this]
  rw [← hQ0eq]
  change (∑' n, φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n)) =
    theta Fq K * (∑' n, f n) + (∑' n, f n) ^ φ.Q0
  rw [hpow_tsum]
  calc (∑' n, φ.expCoeff n * (theta Fq K * u) ^ (φ.Q0 ^ n))
      = ∑' n, (theta Fq K * f n + k n) := tsum_congr fun n => hterm n
    _ = (∑' n, theta Fq K * f n) + ∑' n, k n :=
        Summable.tsum_add (hsum_f.mul_left _) hsum_k
    _ = theta Fq K * (∑' n, f n) + ∑' n, g n := by rw [tsum_mul_left, htsum_k]

/-- A period of the rank-one exponential `e_φ(Z) = ∑ c_n Z^{Q0^n}` (`r = 1`, `κ₁ = 1`),
obtained by contraction to a root of `λ^{Q0-1} = -θ`; also returns the preimage `w` with
`π = θ w`. -/
theorem exists_period_base (r : ℕ) (hr : 0 < r) :
    ∃ (w π : K), w ≠ 0 ∧ π = theta Fq K * w ∧ (baseData Fq K).expVal π = 0 ∧
      (baseData Fq K).expVal w ≠ 0 := by
  classical
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set φ := baseData Fq K with hφ
  have hQ2 : 2 ≤ φ.Q0 := by
    simpa [φ] using baseData_two_le_Q0 (Fq := Fq) (K := K) r hr
  have hQ0eq : φ.Q0 = Fintype.card Fq := baseData_Q0_eq r hr
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := lt_trans zero_lt_one hq1
  have hθ_ne : theta Fq K ≠ 0 := by
    intro h0
    have hn := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h0, norm_zero] at hn
    linarith
  have hQ1pos : 0 < φ.Q0 - 1 := by omega
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq (-theta Fq K) hQ1pos
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hneg : -theta Fq K = 0 := by
      rw [← hlam, h0, zero_pow hQ1pos.ne']
    exact hθ_ne (neg_eq_zero.mp hneg)
  have hRpos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  set R : ℝ := ‖lam‖ with hRdef
  have hRpow : R ^ (φ.Q0 - 1) = (Fintype.card Fq : ℝ) := by
    have h := congrArg norm hlam
    rw [norm_pow, norm_neg, CinfField.norm_theta] at h
    change ‖lam‖ ^ (φ.Q0 - 1) = (Fintype.card Fq : ℝ) at h
    simpa [hRdef] using h
  -- Tail coefficients `c` of the exponential: `e_r(u) = u + addConst Q0 c u`.
  let c : ℕ → K := fun m => if m = 0 then 0 else φ.expCoeff m
  obtain ⟨C₂, hC₂⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  have hc_bound : ∀ m, ‖c m‖ ≤ (Fintype.card Fq : ℝ) ^
      ((φ.Q0 : ℝ) ^ m * (C₂ - m / φ.r)) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp [c]
      exact (Real.rpow_pos_of_pos hqpos _).le
    · simp [c, hm]
      exact hC₂ m
  have h_expVal_eq : ∀ x : K, φ.expVal x = x + addConst φ.Q0 c x := by
    intro x
    have hsum_f := DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hC₂ x
    have hsum_h : Summable (fun m : ℕ => if m = 0 then x else (0 : K)) := by
      refine summable_of_ne_finset_zero (s := {0}) ?_
      intro m hm
      have : m ≠ 0 := by simpa using hm
      simp [this]
    have hsum_g : Summable (fun m => c m * x ^ (φ.Q0 ^ m)) := by
      refine (hsum_f.sub hsum_h).congr ?_
      intro m
      by_cases hm : m = 0
      · subst hm
        have hc0 : φ.expCoeff 0 = 1 := by rw [DrinfeldData.expCoeff]
        simp [c, hc0]
      · simp [c, hm]
    have hpoint : ∀ m : ℕ, φ.expCoeff m * x ^ (φ.Q0 ^ m) =
        c m * x ^ (φ.Q0 ^ m) + (if m = 0 then x else (0 : K)) := by
      intro m
      by_cases hm : m = 0
      · subst hm
        have hc0 : φ.expCoeff 0 = 1 := by rw [DrinfeldData.expCoeff]
        simp [c, hc0]
      · simp [c, hm]
    have htsum_h : (∑' m : ℕ, (if m = 0 then x else (0 : K))) = x := by
      rw [tsum_eq_single 0]
      · simp
      · intro b hb
        simp [hb]
    rw [DrinfeldData.expVal]
    unfold addConst
    calc ∑' m, φ.expCoeff m * x ^ (φ.Q0 ^ m)
        = ∑' m, (c m * x ^ (φ.Q0 ^ m) + (if m = 0 then x else (0 : K))) :=
            tsum_congr hpoint
      _ = (∑' m, c m * x ^ (φ.Q0 ^ m)) + ∑' m, (if m = 0 then x else (0 : K)) :=
            Summable.tsum_add hsum_g hsum_h
      _ = x + ∑' m, c m * x ^ (φ.Q0 ^ m) := by rw [htsum_h, add_comm]
  have h_c_sub : ∀ x y : K, addConst φ.Q0 c x - addConst φ.Q0 c y =
      ∑' m, c m * (x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m)) := by
    intro x y
    have hx := DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hc_bound x
    have hy := DrinfeldData.summable_addConst_of_growth hQ2 φ.r_pos hc_bound y
    unfold addConst
    rw [← hx.tsum_sub hy]
    refine tsum_congr fun m => ?_
    ring
  have h_c_zero : addConst φ.Q0 c 0 = 0 := by
    unfold addConst
    have hzero : (fun m => c m * (0 : K) ^ (φ.Q0 ^ m)) = fun _ => 0 := by
      funext m
      have hQpos : 0 < φ.Q0 := by omega
      by_cases hm : m = 0
      · subst hm
        simp [c]
      · have h1 : 0 < φ.Q0 ^ m := pow_pos hQpos m
        simp [c, hm, zero_pow h1.ne']
    rw [hzero, tsum_zero]
  -- Bound for the contraction factor at radius `R = ‖λ‖`.
  have hcoef : ∀ m : ℕ, 1 ≤ m →
      ((Fintype.card Fq : ℝ) ^ (m * φ.Q0 ^ m))⁻¹ * R ^ (φ.Q0 ^ m - 1) ≤
        2 * (1 / 4 : ℝ) ^ m := by
    intro m hm
    set qR : ℝ := (Fintype.card Fq : ℝ) with hqRdef
    have hqR2 : (2 : ℝ) ≤ qR := by
      have h : 2 ≤ Fintype.card Fq := by
        have := Fintype.one_lt_card (α := Fq)
        omega
      rw [hqRdef]; exact_mod_cast h
    have hqRpos : 0 < qR := lt_of_lt_of_le (by norm_num) hqR2
    let t : ℕ := ∑ j ∈ Finset.range m, φ.Q0 ^ j
    have hgeom := geom_sum_Q0_mul (Q0 := φ.Q0) (m := m) (by omega : 1 ≤ φ.Q0)
    have hRpow_m : R ^ (φ.Q0 ^ m - 1) = qR ^ t := by
      have hexp : φ.Q0 ^ m - 1 = (φ.Q0 - 1) * t := hgeom.symm
      rw [hexp, pow_mul]
      have hR : R ^ (φ.Q0 - 1) = qR := by simpa [qR] using hRpow
      rw [hR]
    have hQm1 : 1 ≤ φ.Q0 - 1 := by omega
    have ht_le_Qm : t ≤ φ.Q0 ^ m - 1 := by
      have hle1 : t ≤ (φ.Q0 - 1) * t := by
        calc t = 1 * t := (one_mul t).symm
          _ ≤ (φ.Q0 - 1) * t := Nat.mul_le_mul_right t hQm1
      exact hle1.trans_eq hgeom
    have ht_le_m : t ≤ m * φ.Q0 ^ m := by
      have hpow_le : φ.Q0 ^ m - 1 ≤ φ.Q0 ^ m := Nat.sub_le _ _
      have hmul : φ.Q0 ^ m ≤ m * φ.Q0 ^ m := by
        calc φ.Q0 ^ m = 1 * φ.Q0 ^ m := (one_mul _).symm
          _ ≤ m * φ.Q0 ^ m := Nat.mul_le_mul_right _ hm
      exact ht_le_Qm.trans (hpow_le.trans hmul)
    let d : ℕ := m * φ.Q0 ^ m - t
    have htd : t + d = m * φ.Q0 ^ m := Nat.add_sub_of_le ht_le_m
    have hd_ge : 2 * m - 1 ≤ d := by
      have hmA : m * φ.Q0 ^ m = (m - 1) * φ.Q0 ^ m + φ.Q0 ^ m := by
        have hm1 : m = (m - 1) + 1 := by omega
        calc m * φ.Q0 ^ m = ((m - 1) + 1) * φ.Q0 ^ m := by nth_rewrite 1 [hm1]; rfl
          _ = (m - 1) * φ.Q0 ^ m + φ.Q0 ^ m := by ring
      have htA : t ≤ φ.Q0 ^ m := ht_le_Qm.trans (Nat.sub_le _ _)
      have hQm_ge2 : 2 ≤ φ.Q0 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          _ ≤ φ.Q0 ^ m := Nat.pow_le_pow_left hQ2 m
      have hd_form : d = (m - 1) * φ.Q0 ^ m + (φ.Q0 ^ m - t) := by
        unfold d
        rw [hmA]
        omega
      have hpos : 1 ≤ φ.Q0 ^ m - t := by omega
      have hd_ge1 : (m - 1) * φ.Q0 ^ m + 1 ≤ d := by
        rw [hd_form]
        omega
      by_cases hm1 : m = 1
      · subst m
        simpa using hd_ge1
      · have hm2' : 2 ≤ m := by omega
        have hA_ge : 2 ^ m ≤ φ.Q0 ^ m := Nat.pow_le_pow_left hQ2 m
        have h3 : (m - 1) * 2 ^ m + 1 ≤ (m - 1) * φ.Q0 ^ m + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (m - 1) hA_ge) 1
        exact (two_mul_sub_one_le m hm2').trans (h3.trans hd_ge1)
    have hqpow_eq : qR ^ (m * φ.Q0 ^ m) = qR ^ t * qR ^ d := by
      rw [← pow_add, htd]
    have hstep : ((qR) ^ (m * φ.Q0 ^ m))⁻¹ * qR ^ t = (qR ^ d)⁻¹ := by
      rw [hqpow_eq, mul_inv]
      have hne : qR ^ t ≠ 0 := pow_ne_zero _ (ne_of_gt hqRpos)
      field_simp
    rw [hRpow_m, hstep]
    have hpow2 : (2 : ℝ) ^ (2 * m - 1) = 2 * (4 : ℝ) ^ (m - 1) := by
      have h : 2 * m - 1 = 1 + 2 * (m - 1) := by omega
      rw [h, pow_add, pow_one, pow_mul]
      norm_num
    have h4eq : ((4 : ℝ) ^ (m - 1))⁻¹ = 4 * ((1 / 4 : ℝ) ^ m) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      calc ((4 : ℝ) ^ (m - 1))⁻¹ = ((4 : ℝ)⁻¹) ^ (m - 1) := by rw [inv_pow]
        _ = (1 / 4 : ℝ) ^ (m - 1) := by norm_num
        _ = 4 * ((1 / 4 : ℝ) ^ m) := by
            conv_rhs => rw [hm_eq]
            rw [pow_succ]
            ring
    have hpow2inv : ((2 : ℝ) ^ (2 * m - 1))⁻¹ = 2 * (1 / 4 : ℝ) ^ m := by
      rw [hpow2, mul_inv, h4eq]
      norm_num
      ring
    have hqd : (2 : ℝ) ^ (2 * m - 1) ≤ qR ^ d := by
      calc (2 : ℝ) ^ (2 * m - 1) ≤ (2 : ℝ) ^ d :=
            pow_le_pow_right₀ (by norm_num) hd_ge
        _ ≤ qR ^ d := pow_le_pow_left₀ (by norm_num) hqR2 d
    calc (qR ^ d)⁻¹ ≤ ((2 : ℝ) ^ (2 * m - 1))⁻¹ :=
          (inv_le_inv₀ (pow_pos hqRpos d) (pow_pos (by norm_num) _)).mpr hqd
      _ = 2 * (1 / 4 : ℝ) ^ m := hpow2inv
  -- Lipschitz bound for the tail series on the disc of radius `R`.
  have h_lip : ∀ x y : K, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖addConst φ.Q0 c x - addConst φ.Q0 c y‖ ≤ (2 / 3 : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    rw [h_c_sub x y]
    have hgeo : HasSum (fun m : ℕ => (2 : ℝ) * (1 / 4 : ℝ) ^ m) (8 / 3) := by
      have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_left (2 : ℝ)
      convert h using 1
      norm_num
    have hdelta : HasSum (fun m : ℕ => if m = 0 then (2 : ℝ) else 0) 2 := by
      simpa using (hasSum_ite_eq (b := (0 : ℕ)) (a := (2 : ℝ)))
    have hG : HasSum (fun m : ℕ => if m = 0 then (0 : ℝ) else 2 * (1 / 4 : ℝ) ^ m)
        (2 / 3) := by
      have hsub := hgeo.sub hdelta
      convert hsub using 1
      · ext m
        by_cases hm : m = 0
        · simp [hm]
        · simp [hm]
      · norm_num
    have hbound : ∀ m : ℕ, ‖c m * (x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m))‖ ≤
        (if m = 0 then (0 : ℝ) else 2 * (1 / 4 : ℝ) ^ m) * ‖x - y‖ := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp [c]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        simp only [if_neg hm]
        rw [norm_mul]
        have hcval : ‖c m‖ = ((Fintype.card Fq : ℝ) ^ (m * φ.Q0 ^ m))⁻¹ := by
          have := carlitzRank_expCoeff_norm (Fq := Fq) (K := K) r hr m
          simpa [c, hm, φ] using this
        have hpow_sub := norm_pow_sub_pow_le_aux hx hy hRpos.le (φ.Q0 ^ m)
        calc ‖c m‖ * ‖x ^ (φ.Q0 ^ m) - y ^ (φ.Q0 ^ m)‖
            ≤ ‖c m‖ * (‖x - y‖ * R ^ (φ.Q0 ^ m - 1)) :=
              mul_le_mul_of_nonneg_left hpow_sub (norm_nonneg _)
          _ = (‖c m‖ * R ^ (φ.Q0 ^ m - 1)) * ‖x - y‖ := by ring
          _ ≤ (2 * (1 / 4 : ℝ) ^ m) * ‖x - y‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [hcval]
              exact hcoef m hm1
    have hG' := hG.mul_right ‖x - y‖
    exact tsum_of_norm_bounded hG' hbound
  -- Fixed point on the closed ball of radius `R`.
  let s : Set K := Metric.closedBall (0 : K) R
  have hmem_iff : ∀ x : K, x ∈ s ↔ ‖x‖ ≤ R := by
    intro x
    simp [s, Metric.mem_closedBall, dist_zero_right]
  have h0mem : (0 : K) ∈ s := by
    rw [hmem_iff]
    simpa using hRpos.le
  have hFmem : Set.MapsTo (fun x => lam - addConst φ.Q0 c x) s s := by
    intro x hx
    rw [hmem_iff] at hx ⊢
    have hlip := h_lip x 0 hx (by simpa using hRpos.le)
    simp only [h_c_zero, sub_zero] at hlip
    have hgx_le : ‖addConst φ.Q0 c x‖ ≤ R := by
      calc ‖addConst φ.Q0 c x‖ ≤ (2 / 3 : ℝ) * ‖x‖ := hlip
        _ ≤ (2 / 3 : ℝ) * R := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ ≤ R := by nlinarith [hRpos]
    calc ‖lam - addConst φ.Q0 c x‖
        = ‖lam + (-(addConst φ.Q0 c x))‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖lam‖ ‖-(addConst φ.Q0 c x)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max R ‖addConst φ.Q0 c x‖ := by
          rw [norm_neg]
      _ ≤ R := max_le le_rfl hgx_le
  let Knn : NNReal := ⟨2 / 3, by norm_num⟩
  have hKnn_lt : Knn < 1 := by
    rw [← NNReal.coe_lt_coe]
    show (2 / 3 : ℝ) < 1
    norm_num
  let Fs : s → s := fun a => ⟨lam - addConst φ.Q0 c a.1, hFmem a.2⟩
  have hFs_lip : LipschitzWith Knn Fs := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have ha := (hmem_iff a.1).mp a.2
    have hb := (hmem_iff b.1).mp b.2
    have hlip := h_lip a.1 b.1 ha hb
    have hdist : dist (Fs a) (Fs b) =
        ‖addConst φ.Q0 c a.1 - addConst φ.Q0 c b.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hneg : (Fs a).1 - (Fs b).1 =
          -(addConst φ.Q0 c a.1 - addConst φ.Q0 c b.1) := by
        simp only [Fs]
        ring
      rw [hneg, norm_neg]
    have hdistab : dist a b = ‖a.1 - b.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
    rw [hdist, hdistab]
    have hKcoe : (Knn : ℝ) = 2 / 3 := rfl
    rw [hKcoe]
    exact hlip
  have hcontr : ContractingWith Knn Fs := ⟨hKnn_lt, hFs_lip⟩
  haveI : CompleteSpace s :=
    (Metric.isClosed_closedBall (x := (0 : K)) (ε := R)).isComplete.completeSpace_coe
  obtain ⟨a, hafix, _⟩ := hcontr.exists_fixedPoint ⟨0, h0mem⟩ (by
    rw [edist_dist]
    exact ENNReal.ofReal_ne_top)
  have hval : lam - addConst φ.Q0 c a.1 = a.1 := by
    simpa [Fs] using congrArg Subtype.val hafix
  have hexp : φ.expVal a.1 = lam := by
    rw [h_expVal_eq a.1]
    have hsum : a.1 + addConst φ.Q0 c a.1 = lam := by
      have h2 : (lam - addConst φ.Q0 c a.1) + addConst φ.Q0 c a.1 = lam := by ring
      rw [hval] at h2
      exact h2
    exact hsum
  have ha_ne : a.1 ≠ 0 := by
    intro h0
    have h0exp : φ.expVal 0 = 0 := by
      rw [h_expVal_eq 0, h_c_zero, add_zero]
    rw [h0, h0exp] at hexp
    exact hlam_ne hexp.symm
  refine ⟨a.1, theta Fq K * a.1, ha_ne, rfl, ?_, ?_⟩
  · rw [carlitzRank_expVal_theta_mul r hr a.1]
    rw [hexp, ← hQ0eq]
    have hpow : lam ^ φ.Q0 = (-theta Fq K) * lam := by
      conv_lhs => rw [show φ.Q0 = (φ.Q0 - 1) + 1 by omega, pow_succ]
      rw [hlam]
    rw [hpow]
    ring
  · rw [hexp]
    exact hlam_ne


/-- Explicit norms of the exponential coefficients of `baseData` (`‖c_m‖ = q^{-m Q₀^m}`). -/
theorem baseData_expCoeff_norm (m : ℕ) :
    ‖(baseData Fq K).expCoeff m‖ =
      ((Fintype.card Fq : ℝ) ^ (m * (baseData Fq K).Q0 ^ m))⁻¹ :=
  carlitzRank_expCoeff_norm (Fq := Fq) (K := K) 1 Nat.one_pos m

end DenisAxSchanuel
