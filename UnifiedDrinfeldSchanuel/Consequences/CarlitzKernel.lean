module

public import UnifiedDrinfeldSchanuel.Drinfeld.Basic
public import UnifiedDrinfeldSchanuel.Denis.Basic
public import UnifiedDrinfeldSchanuel.Denis.Supporting

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase E, PE-P7c-2: the kernel of the Carlitz exponential in a `CinfField`

Owner `claude-formal`; worker `opus-p7b`. For a `C_∞`-like field `K` and `π ∈ K` with
`e_C(π) = 0` and `‖π‖^{q-1} = q^q`, every zero of `e_C` lies in `𝔽_q[θ] π`
(`carlitz_kernel_eq_proof`, used for `carlitz_kernel_eq` in `HyperDerivExistence.lean`).

Route. `e_C = carlitzHyperExp 0` is the exponential `expVal` of the Carlitz module
`carlitzData` (rank one, `s = 1`), whose kernel is `𝔽_q[θ] ω` for some `ω`
(`exists_basis_kerExp`). On the ball `‖u‖^{q-1} ≤ q` one has `‖e_C(u) - u‖ ≤ ‖u‖/q`
(`‖D_n‖ = q^{n q^n}`), so the ball contains no nonzero period. Writing `π = a ω`, this forces
`deg a = 0`, so `π` also generates the kernel.
-/

namespace DenisAxSchanuel

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

theorem ck_expCoeff_pow_card (a : ℕ) :
    CarlitzAxSchanuel.expCoeff Fq (Fintype.card Fq ^ a) =
      (CarlitzAxSchanuel.Dk Fq a)⁻¹ := by
  classical
  unfold CarlitzAxSchanuel.expCoeff
  have hex : ∃ k : ℕ, Fintype.card Fq ^ a = Fintype.card Fq ^ k := ⟨a, rfl⟩
  rw [dif_pos hex]
  have hq2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hfind : Nat.find hex = a := by
    apply Nat.pow_right_injective hq2
    exact (Nat.find_spec hex).symm
  rw [hfind]

theorem ck_carlitzData_expCoeff_eq (m : ℕ) :
    (carlitzData (Fq := Fq) (K := K)).expCoeff m =
      algebraMap (RatFunc Fq) K (CarlitzAxSchanuel.Dk Fq m)⁻¹ := by
  induction m with
  | zero =>
      simp [DrinfeldData.expCoeff, CarlitzAxSchanuel.Dk, Carlitz.D_zero]
  | succ m ih =>
      rw [show (carlitzData (Fq := Fq) (K := K)).expCoeff (m + 1) =
          (theta Fq K ^ (Fintype.card Fq ^ (m + 1)) - theta Fq K)⁻¹ *
            (carlitzData (Fq := Fq) (K := K)).expCoeff m ^ Fintype.card Fq by
        simp [DrinfeldData.expCoeff, carlitzData, DrinfeldData.Q0]]
      rw [ih]
      have hDk_succ := Carlitz.D_succ (Fq := Fq) m
      have hDk_inv : (CarlitzAxSchanuel.Dk Fq (m + 1))⁻¹ =
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket Fq (m + 1)))⁻¹ *
            (CarlitzAxSchanuel.Dk Fq m)⁻¹ ^ Fintype.card Fq := by
        unfold CarlitzAxSchanuel.Dk
        rw [hDk_succ, map_mul, map_pow]
        simp only [Carlitz.q]
        rw [mul_inv, inv_pow, mul_comm]
      rw [hDk_inv, map_mul, map_pow]
      simp only [map_inv₀]
      have hbr : algebraMap (RatFunc Fq) K
          (algebraMap (Polynomial Fq) (RatFunc Fq) (Carlitz.bracket Fq (m + 1))) =
            theta Fq K ^ (Fintype.card Fq ^ (m + 1)) - theta Fq K := by
        simp [Carlitz.bracket, theta, map_sub, map_pow, RatFunc.algebraMap_X, Carlitz.q]
      rw [hbr]

variable [CinfField Fq K]

omit [CinfField Fq K] in
/-- `e_C = carlitzHyperExp 0` is the exponential of the Carlitz module `carlitzData`. -/
theorem carlitzHyperExp_zero_eq_carlitzData_expVal (u : K) :
    carlitzHyperExp (Fq := Fq) 0 u = (carlitzData (Fq := Fq) (K := K)).expVal u := by
  classical
  have hq2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  let f : ℕ → K := fun m => algebraMap (RatFunc Fq) K
    (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m) * u ^ m
  have hsupp : Function.support f ⊆ Set.range (fun a : ℕ => Fintype.card Fq ^ a) := by
    intro m hm
    by_contra hnot
    have hzero : CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m = 0 := by
      apply CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 0 m
      rintro ⟨a, ha⟩
      apply hnot
      refine ⟨a, ?_⟩
      simpa [CarlitzAxSchanuelB.qRank] using ha.symm
    exact hm (by simp [f, hzero])
  change (∑' m, f m) = _
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  rw [tsum_range f (fun a b h => Nat.pow_right_injective hq2 h)]
  unfold DrinfeldData.expVal addConst
  apply tsum_congr
  intro a
  dsimp [f]
  rw [CarlitzAxSchanuelB.expRankCoeff_one_zero_eq_expCoeff]
  rw [ck_expCoeff_pow_card]
  rw [ck_carlitzData_expCoeff_eq (K := K) a]
  congr 1
  simp [carlitzData, DrinfeldData.Q0]

/-- `e_C(u) = ∑_n D_n^{-1} u^{q^n}` as a `HasSum`. -/
theorem hasSum_carlitzHyperExp_zero (u : K) :
    HasSum (fun n : ℕ => algebraMap (RatFunc Fq) K (CarlitzAxSchanuel.Dk Fq n)⁻¹ *
      u ^ (Fintype.card Fq ^ n)) (carlitzHyperExp (Fq := Fq) 0 u) := by
  classical
  have hq2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hinj : Function.Injective (fun n : ℕ => Fintype.card Fq ^ n) :=
    fun a b h => Nat.pow_right_injective hq2 h
  have hS := (carlitzHyperExp_summable (Fq := Fq) (K := K) 0 u).hasSum
  have h := (hinj.hasSum_iff (f := fun m => algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m) * u ^ m) (a := carlitzHyperExp (Fq := Fq) 0 u)
    (fun m hm => by
      have hnot : ¬ ∃ a : ℕ, m = CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ a := by
        rintro ⟨a, rfl⟩
        exact hm ⟨a, by simp [CarlitzAxSchanuelB.qRank]⟩
      simp [CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 0 m hnot])).2 hS
  convert h using 1
  funext n
  simp only [Function.comp_apply]
  rw [CarlitzAxSchanuelB.expRankCoeff_one_zero_eq_expCoeff, ck_expCoeff_pow_card]

/-- `‖D_n‖ = q^{n q^n}`. -/
theorem norm_algebraMap_Dk (n : ℕ) :
    ‖algebraMap (RatFunc Fq) K (CarlitzAxSchanuel.Dk Fq n)‖ =
      (Fintype.card Fq : ℝ) ^ (n * Fintype.card Fq ^ n) := by
  have hq : 1 < Carlitz.q Fq := Fintype.one_lt_card
  unfold CarlitzAxSchanuel.Dk
  rw [CinfField.norm_algebraMap_polynomial _ (Carlitz.D_ne_zero hq n), Carlitz.D_natDegree]
  rfl

/-- The terms `n ≥ 1` of `e_C(u)` on the ball `‖u‖^{q-1} ≤ q` have norm at most `‖u‖/q`. -/
theorem norm_carlitz_term_le {u : K} (hu : ‖u‖ ^ (Fintype.card Fq - 1) ≤ Fintype.card Fq)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖algebraMap (RatFunc Fq) K (CarlitzAxSchanuel.Dk Fq n)⁻¹ * u ^ (Fintype.card Fq ^ n)‖ ≤
      ‖u‖ / Fintype.card Fq := by
  set q := Fintype.card Fq
  set t := ‖u‖
  have hq : 1 < q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have ht0 : 0 ≤ t := norm_nonneg _
  rw [norm_mul, map_inv₀, norm_inv, norm_algebraMap_Dk, norm_pow]
  set N := n * q ^ n
  have hX1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have hXN : q ^ n ≤ N := Nat.le_mul_of_pos_left _ hn
  -- `t^{q^n} ≤ t q^{N-1}`
  have hkey : t ^ q ^ n ≤ t * (q : ℝ) ^ (N - 1) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · calc t ^ q ^ n ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 hX1
        _ = t * 1 := by ring
        _ ≤ t * (q : ℝ) ^ (N - 1) := mul_le_mul_of_nonneg_left (one_le_pow₀ hqR.le) ht0
    · have hle : q ^ n - 1 ≤ (q - 1) * (N - 1) := by
        have : N - 1 ≤ (q - 1) * (N - 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hsplit : t ^ q ^ n = t * t ^ (q ^ n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hX1]
      rw [hsplit]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      calc t ^ (q ^ n - 1) ≤ t ^ ((q - 1) * (N - 1)) := pow_le_pow_right₀ ht1.le hle
        _ = (t ^ (q - 1)) ^ (N - 1) := by rw [pow_mul]
        _ ≤ (q : ℝ) ^ (N - 1) := pow_le_pow_left₀ (by positivity) hu _
  have hNpos : 1 ≤ N := le_trans hX1 hXN
  have hsplitN : (q : ℝ) ^ N = q * (q : ℝ) ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hNpos]
  rw [hsplitN, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hq0]
  calc t ^ q ^ n * q ≤ t * (q : ℝ) ^ (N - 1) * q := mul_le_mul_of_nonneg_right hkey hq0.le
    _ = t * (q * (q : ℝ) ^ (N - 1)) := by ring

/-- **No nonzero period in the ball `‖u‖^{q-1} ≤ q`.** -/
theorem carlitzHyperExp_zero_ne_zero_of_small {u : K} (hu0 : u ≠ 0)
    (hu : ‖u‖ ^ (Fintype.card Fq - 1) ≤ Fintype.card Fq) :
    carlitzHyperExp (Fq := Fq) 0 u ≠ 0 := by
  have : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set q := Fintype.card Fq
  have hq : 1 < q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have h0 := hasSum_carlitzHyperExp_zero (Fq := Fq) u
  have h1 : HasSum (fun n : ℕ => algebraMap (RatFunc Fq) K (CarlitzAxSchanuel.Dk Fq (n + 1))⁻¹ *
      u ^ (q ^ (n + 1))) (carlitzHyperExp (Fq := Fq) 0 u - u) := by
    have := (hasSum_nat_add_iff' 1).mpr h0
    simpa [CarlitzAxSchanuel.Dk, Carlitz.D_zero] using this
  have hpart : ∀ N, ‖∑ i ∈ Finset.range N, algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuel.Dk Fq (i + 1))⁻¹ * u ^ (q ^ (i + 1))‖ ≤ ‖u‖ / q := fun N =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun i _ => norm_carlitz_term_le hu (by omega)
  have hle : ‖carlitzHyperExp (Fq := Fq) 0 u - u‖ ≤ ‖u‖ / q :=
    le_of_tendsto' (continuous_norm.tendsto _ |>.comp h1.tendsto_sum_nat) hpart
  have hlt : ‖carlitzHyperExp (Fq := Fq) 0 u - u‖ < ‖u‖ :=
    hle.trans_lt (div_lt_self hupos hqR)
  intro he
  rw [he, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- **PE-P7c-2. `ker e_C = 𝔽_q[θ] π` for a period `π` with `‖π‖^{q-1} = q^q`.** -/
theorem carlitz_kernel_eq_proof (π : K) (hπ : carlitzHyperExp (Fq := Fq) 0 π = 0)
    (hπn : ‖π‖ ^ (Fintype.card Fq - 1) = (Fintype.card Fq : ℝ) ^ Fintype.card Fq)
    (ϖ : K) (hper : carlitzHyperExp (Fq := Fq) 0 ϖ = 0) :
    ∃ a : Polynomial Fq,
      ϖ = algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) * π := by
  classical
  have : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set q := Fintype.card Fq
  have hq : 1 < q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  set ι : Polynomial Fq → K := fun a =>
    algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) with hιdef
  obtain ⟨ω, -, hker⟩ := exists_basis_kerExp (carlitzData (Fq := Fq) (K := K)) rfl
  have hmem : ∀ z : K, carlitzHyperExp (Fq := Fq) 0 z = 0 →
      ∃ c : Polynomial Fq, z = ι c * ω ⟨0, by simp [carlitzData]⟩ := by
    intro z hz
    have hz' : z ∈ (carlitzData (Fq := Fq) (K := K)).kerExp := by
      show (carlitzData (Fq := Fq) (K := K)).expVal z = 0
      rw [← carlitzHyperExp_zero_eq_carlitzData_expVal]; exact hz
    rw [hker] at hz'
    obtain ⟨c, hc⟩ := hz'
    refine ⟨c ⟨0, by simp [carlitzData]⟩, ?_⟩
    rw [hc]
    show ∑ i : Fin 1, ι (c i) * ω i = _
    rw [Fin.sum_univ_one]
    rfl
  set ω0 := ω ⟨0, by simp [carlitzData]⟩
  obtain ⟨a, ha⟩ := hmem π hπ
  obtain ⟨b, hb⟩ := hmem ϖ hper
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at hπn
    have : (0 : ℝ) < (q : ℝ) ^ q := by positivity
    linarith
  have ha0 : a ≠ 0 := by rintro rfl; apply hπ0; rw [ha]; simp [ι]
  have hω0 : ω0 ≠ 0 := by rintro h; apply hπ0; rw [ha, h, mul_zero]
  -- `deg a = 0`
  have hdeg : a.natDegree = 0 := by
    by_contra hd
    have hω0per : carlitzHyperExp (Fq := Fq) 0 ω0 = 0 := by
      rw [carlitzHyperExp_zero_eq_carlitzData_expVal]
      have : ω0 ∈ (carlitzData (Fq := Fq) (K := K)).kerExp := by
        rw [hker]
        refine ⟨fun _ => 1, ?_⟩
        show ω0 = ∑ i : Fin 1, ι 1 * ω i
        rw [Fin.sum_univ_one]
        simp [ι, ω0]
        rfl
      exact this
    refine carlitzHyperExp_zero_ne_zero_of_small hω0 ?_ hω0per
    have hna : ‖ι a‖ = (q : ℝ) ^ a.natDegree := CinfField.norm_algebraMap_polynomial a ha0
    have hnorm : ‖π‖ = (q : ℝ) ^ a.natDegree * ‖ω0‖ := by rw [ha, norm_mul, hna]
    have hω0le : ‖ω0‖ * q ≤ ‖π‖ := by
      rw [hnorm, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ a.natDegree := pow_le_pow_right₀ hqR.le (by omega)
    have h1 : (‖ω0‖ * q) ^ (q - 1) ≤ (q : ℝ) ^ q := by
      rw [← hπn]; exact pow_le_pow_left₀ (by positivity) hω0le _
    rw [mul_pow] at h1
    have hqq : (q : ℝ) ^ q = q * (q : ℝ) ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hqq] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  -- `a = C c` with `c ≠ 0`, so `ϖ = (b c⁻¹) π`
  obtain ⟨c, rfl⟩ : ∃ c : Fq, a = Polynomial.C c :=
    ⟨a.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  have hc : c ≠ 0 := by rintro rfl; exact ha0 (by simp)
  refine ⟨b * Polynomial.C c⁻¹, ?_⟩
  rw [hb, ha]
  have hιmul : ι (b * Polynomial.C c⁻¹) * ι (Polynomial.C c) = ι b := by
    simp only [ι, ← map_mul, mul_assoc, inv_mul_cancel₀ hc, Polynomial.C_1,
      mul_one]
  rw [← mul_assoc, hιmul]

end DenisAxSchanuel
