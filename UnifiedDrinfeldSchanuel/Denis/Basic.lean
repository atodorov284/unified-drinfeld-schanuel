module

public import UnifiedDrinfeldSchanuel.Exponential.Basic
public import UnifiedDrinfeldSchanuel.Foundations.CompletedClosure
public import UnifiedDrinfeldSchanuel.Denis.Period
public import UnifiedDrinfeldSchanuel.Denis.Difference
public import UnifiedDrinfeldSchanuel.MixedRank.RankFactorial

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Denis's conjecture: the functional side for the Carlitz module (owner task S4; tasks D1–D9)

Preprint `body.tex`, §`sec:scalar` with `𝓡 = {1}` (so `s = 1`, `Q = q`, `𝔽 = 𝔽_q`, `m_r = 1`,
`a_1(t) = t - θ`), and Lemma `tri` (rank one). `M` is a `CinfField` (complete, algebraically
closed, contains `k_∞`). `σ = σ_q` is the coefficient Frobenius. `𝖡 = M(t)` (`RatFunc M`,
acting on `LaurentSeries M` by the scoped instance), `𝖪 = 𝔽_q(t)`.

Frozen definitions (owner): `carlitzData`, `σL` (Frobenius on Laurent series), `IsFrobFixedRat`.
The torsor lemma D7 gets its statements in `Denis/Torsor.lean` (owner task S4b).
-/

namespace DenisAxSchanuel

open PowerSeries
open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- The Carlitz module `φ_T(Z) = θZ + Z^q` as `DrinfeldData` (`s = 1`, `r = 1`, `κ_1 = 1`). -/
noncomputable def carlitzData : DrinfeldData Fq K where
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

/-- Coefficients `c` of a Laurent series lie in `𝔽_q` (`c^q = c`). -/
def HasConstCoeffs (f : LaurentSeries K) : Prop :=
  ∀ n, f.coeff n ^ Fintype.card Fq = f.coeff n

/-- `f ∈ 𝔽_q(t)` inside `K((t))`: `R f = P` for polynomials `P, R ≠ 0` with coefficients in
`𝔽_q` (i.e. fixed by `c ↦ c^q`). -/
def IsConstRat (f : LaurentSeries K) : Prop :=
  ∃ P R : Polynomial K, R ≠ 0 ∧ (∀ n, P.coeff n ^ Fintype.card Fq = P.coeff n) ∧
    (∀ n, R.coeff n ^ Fintype.card Fq = R.coeff n) ∧
    (HahnSeries.ofPowerSeries ℤ K (R : PowerSeries K)) * f = HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K)

variable (Fq) in
/-- `x ↦ x^q` as a zero-preserving map (coefficientwise Frobenius on Laurent series). -/
def qPowZeroHom : ZeroHom K K where
  toFun x := x ^ Fintype.card Fq
  map_zero' := zero_pow Fintype.card_ne_zero

variable [CinfField Fq K]

/-- D1 helper: the `Fq`-constants `{x : K | x^q = x}` form a subfield of `K`. -/
def constSubfield (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : Subfield K where
  carrier := {x : K | x ^ Fintype.card Fq = x}
  mul_mem' {a b} ha hb := by
    change (a * b) ^ Fintype.card Fq = a * b
    rw [mul_pow, ha, hb]
  one_mem' := by change (1 : K) ^ Fintype.card Fq = 1; exact one_pow _
  add_mem' {a b} ha hb := by
    change (a + b) ^ Fintype.card Fq = a + b
    haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    haveI : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    rw [hk, add_pow_char_pow, ← hk, ha, hb]
  zero_mem' := by change (0 : K) ^ Fintype.card Fq = 0; exact zero_pow Fintype.card_ne_zero
  neg_mem' {a} ha := by
    change (-a) ^ Fintype.card Fq = -a
    haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    haveI : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    have hadd := add_pow_char_pow (-a) a (p := ringChar Fq) (n := k)
    rw [neg_add_cancel, ← hk, zero_pow Fintype.card_ne_zero, ha] at hadd
    exact eq_neg_of_add_eq_zero_left hadd.symm
  inv_mem' {a} ha := by
    change a⁻¹ ^ Fintype.card Fq = a⁻¹
    rw [inv_pow, ha]

/-- D1 helper: nonzero elements of `constSubfield` have norm `1`. -/
private lemma norm_le_one_of_const {x : K} (hx : x ^ Fintype.card Fq = x) : ‖x‖ ≤ 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  · have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
    have hpow : ‖x‖ ^ (Fintype.card Fq - 1) = 1 := by
      have h1 : ‖x‖ ^ Fintype.card Fq = ‖x‖ := by rw [← norm_pow, hx]
      have h2 : ‖x‖ ^ Fintype.card Fq = ‖x‖ ^ (Fintype.card Fq - 1) * ‖x‖ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hxpos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      exact mul_right_cancel₀ hxpos (by linarith)
    have h1 : ‖x‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_one₀ (norm_nonneg x) hlt (by omega : Fintype.card Fq - 1 ≠ 0)
        linarith
      · have := one_lt_pow₀ hgt (by omega : Fintype.card Fq - 1 ≠ 0)
        linarith
    linarith

/-- D1 helper: in an ultrametric normed field, if a finite matrix over a subfield `F` has a
nonzero vector in its kernel over an extension field `κ`, then it has a nonzero vector in its
kernel over `F`. -/
private lemma exists_ne_zero_mulVec_of_ext {F κ : Type*} [Field F] [Field κ] [Algebra F κ]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (v : Fin n → κ) (hv : v ≠ 0)
    (hMv : (M.map (algebraMap F κ)).mulVec v = 0) :
    ∃ u : Fin n → F, u ≠ 0 ∧ M.mulVec u = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu0
    exact h u hu0 hu
  -- Since `M.mulVecLin` is injective, `M.rank = n`, so `M` has a left inverse `N`.
  have hrank : M.rank = n := by
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hker : Module.finrank F (LinearMap.ker M.mulVecLin) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    rw [hker, add_zero, Module.finrank_pi, Fintype.card_fin] at hdim
    exact hdim
  -- By surjectivity of transpose or left inverse linear map, extend to `κ`.
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  let N : Matrix (Fin n) (Fin m) F := LinearMap.toMatrix' L
  have hNM : N * M = 1 := by
    apply (Matrix.toLin' : Matrix (Fin n) (Fin n) F ≃ₗ[F] _).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, show Matrix.toLin' N = L from Matrix.toLin'_toMatrix' L]
    exact hL
  have hNMκ : (N.map (algebraMap F κ)) * (M.map (algebraMap F κ)) = 1 := by
    rw [← Matrix.map_mul, hNM]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin n) (Fin n) κ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((N.map (algebraMap F κ)) * (M.map (algebraMap F κ))).mulVec v := by rw [hNMκ]
      _ = (N.map (algebraMap F κ)).mulVec ((M.map (algebraMap F κ)).mulVec v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  exact hv hv0

/-- D1a (`lem:rational`). If `λ` has coefficients in `𝔽_q` and `λ h ∈ K⟨t⟩` for some nonzero
`h ∈ K⟨t⟩`, then `λ ∈ 𝔽_q(t)`. -/
theorem isConstRat_of_mul_restricted (lam : LaurentSeries K)
    (hlam : HasConstCoeffs (Fq := Fq) lam) (h : PowerSeries K) (hh : h ≠ 0)
    (hhr : PowerSeries.IsRestricted 1 h)
    (hprod : ∃ g : PowerSeries K, PowerSeries.IsRestricted 1 g ∧
      lam * HahnSeries.ofPowerSeries ℤ K h = HahnSeries.ofPowerSeries ℤ K g) :
    IsConstRat (Fq := Fq) lam := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  obtain ⟨g, hgr, hprod_eq⟩ := hprod
  -- Step 1: shift `lam` by `t^m` so `lam_shift = ofPowerSeries lam₀` with `lam₀ ∈ F₀⟦t⟧`.
  let m : ℕ := (-lam.order).toNat
  let lam_shift : LaurentSeries K := HahnSeries.single (m : ℤ) (1 : K) * lam
  let lam₀ : PowerSeries K := PowerSeries.mk fun n => lam_shift.coeff (n : ℤ)
  have hshift_eq : lam_shift = HahnSeries.ofPowerSeries ℤ K lam₀ := by
    ext k
    cases k with
    | ofNat n =>
      change lam_shift.coeff (n : ℤ) = (HahnSeries.ofPowerSeries ℤ K lam₀).coeff (n : ℤ)
      simp [lam₀, HahnSeries.ofPowerSeries_apply_coeff]
    | negSucc n =>
      have hnotin : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
        rintro ⟨j, hj⟩
        change (j : ℤ) = Int.negSucc n at hj
        omega
      have hR : (HahnSeries.ofPowerSeries ℤ K lam₀).coeff (Int.negSucc n) = 0 := by
        rw [HahnSeries.ofPowerSeries_apply]
        exact HahnSeries.embDomain_of_notMem_range hnotin
      rw [hR]
      change (HahnSeries.single (m : ℤ) (1 : K) * lam).coeff (Int.negSucc n) = 0
      rw [HahnSeries.coeff_single_mul, one_mul]
      by_cases hlam0 : lam = 0
      · simp [hlam0]
      · refine HahnSeries.coeff_eq_zero_of_lt_order ?_
        have : (Int.negSucc n - (m : ℤ) : ℤ) < lam.order := by omega
        exact this
  have hlam₀_const : ∀ n, PowerSeries.coeff n lam₀ ^ Fintype.card Fq = PowerSeries.coeff n lam₀ := by
    intro n
    rw [show PowerSeries.coeff n lam₀ = lam_shift.coeff (n : ℤ) from PowerSeries.coeff_mk n _]
    change (HahnSeries.single (m : ℤ) (1 : K) * lam).coeff (n : ℤ) ^ Fintype.card Fq =
      (HahnSeries.single (m : ℤ) (1 : K) * lam).coeff (n : ℤ)
    rw [HahnSeries.coeff_single_mul, one_mul]
    exact hlam _
  -- Step 2: `lam₀ * h = g_shift` where `g_shift = t^m * g ∈ K⟨t⟩`.
  let g_shift : PowerSeries K := PowerSeries.X ^ m * g
  have hsingle_eq_Xpow : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ m : PowerSeries K)) =
      HahnSeries.single (m : ℤ) (1 : K) := by
    rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  have hgs_eq : lam₀ * h = g_shift := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [map_mul, ← hshift_eq]
    calc lam_shift * HahnSeries.ofPowerSeries ℤ K h
        = HahnSeries.single (m : ℤ) (1 : K) * (lam * HahnSeries.ofPowerSeries ℤ K h) := mul_assoc _ _ _
      _ = HahnSeries.single (m : ℤ) (1 : K) * HahnSeries.ofPowerSeries ℤ K g := by rw [hprod_eq]
      _ = HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ m * g) := by
          rw [map_mul, hsingle_eq_Xpow]
  have hgsr : PowerSeries.IsRestricted 1 g_shift :=
    ((PowerSeries.isRestricted_monomial 1 m (1 : K)).mul hgr) |> fun hm => by
      have hX : PowerSeries.monomial m (1 : K) = PowerSeries.X ^ m := by
        ext n; simp [PowerSeries.coeff_monomial, PowerSeries.coeff_X_pow]
      rwa [hX] at hm
  -- Step 3: scale `h` so `‖h‖₁ = 1`.
  have hpos : ∃ i₀ : ℕ, ‖PowerSeries.coeff i₀ h‖ = discNorm 1 h ∧ 0 < discNorm 1 h := by
    have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) 1 h :=
      ((PowerSeries.isRestricted_iff' 1 h).mp hhr).bddAbove_range
    have hdn_pos : 0 < discNorm 1 h := by
      have hnn := PowerSeries.gaussNorm_nonneg (fun x => ‖x‖) 1 h (fun _ => norm_nonneg _)
      have hne : discNorm 1 h ≠ 0 := fun h0 =>
        hh ((PowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero (fun _ => norm_nonneg _)
          (fun _ => norm_eq_zero.mp) one_pos hbd).mp h0)
      exact lt_of_le_of_ne hnn hne.symm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (((PowerSeries.isRestricted_iff' 1 h).mp hhr).eventually (gt_mem_nhds (half_pos hdn_pos)))
    have hNpos : 0 < N := by
      by_contra h0
      have : N = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      have hdn : discNorm 1 h = ⨆ i : ℕ, ‖PowerSeries.coeff i h‖ * (1 : ℝ) ^ i :=
        PowerSeries.gaussNorm_eq _ _ _
      have hle : discNorm 1 h ≤ discNorm 1 h / 2 := by
        rw [hdn]
        exact Real.iSup_le (fun i => by rw [← hdn]; exact (hN i (by omega)).le)
          (by rw [← hdn]; exact (half_pos hdn_pos).le)
      linarith
    have hS : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    obtain ⟨k, _, hmax⟩ := (Finset.range N).exists_mem_eq_sup' hS (fun i => ‖PowerSeries.coeff i h‖ * (1 : ℝ) ^ i)
    refine ⟨k, ?_, hdn_pos⟩
    have hle : ‖PowerSeries.coeff k h‖ * (1 : ℝ) ^ k ≤ discNorm 1 h :=
      PowerSeries.le_gaussNorm _ _ _ hbd k
    have hge : discNorm 1 h ≤ ‖PowerSeries.coeff k h‖ * (1 : ℝ) ^ k := by
      rw [← hmax]
      have hdn : discNorm 1 h = ⨆ i : ℕ, ‖PowerSeries.coeff i h‖ * (1 : ℝ) ^ i :=
        PowerSeries.gaussNorm_eq _ _ _
      rw [hdn]
      refine Real.iSup_le (fun i => ?_)
        (le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg zero_le_one 0))
          (Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j h‖ * (1 : ℝ) ^ j)
            (Finset.mem_range.mpr hNpos)))
      by_cases hi : i < N
      · exact Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j h‖ * (1 : ℝ) ^ j)
          (Finset.mem_range.mpr hi)
      · have h1 := hN i (not_lt.mp hi)
        by_contra hgt
        push Not at hgt
        have hbad : discNorm 1 h ≤ discNorm 1 h / 2 := by
          rw [hdn]
          refine Real.iSup_le (fun j => ?_) (by rw [← hdn]; exact (half_pos hdn_pos).le)
          by_cases hj : j < N
          · exact (Finset.le_sup' (f := fun j => ‖PowerSeries.coeff j h‖ * (1 : ℝ) ^ j)
              (Finset.mem_range.mpr hj)).trans (hgt.le.trans (by rw [← hdn]; exact h1.le))
          · rw [← hdn]; exact (hN j (not_lt.mp hj)).le
        linarith
    simpa using le_antisymm hle hge
  obtain ⟨i₀, hi₀, hdn_pos⟩ := hpos
  let c₀ : K := (PowerSeries.coeff i₀ h)⁻¹
  have hc₀_ne : c₀ ≠ 0 := inv_ne_zero (norm_pos_iff.mp (hi₀.symm ▸ hdn_pos))
  let h' : PowerSeries K := PowerSeries.C c₀ * h
  let g' : PowerSeries K := PowerSeries.C c₀ * g_shift
  have hmul' : lam₀ * h' = g' := by
    calc lam₀ * (PowerSeries.C c₀ * h) = PowerSeries.C c₀ * (lam₀ * h) := by ring
      _ = PowerSeries.C c₀ * g_shift := by rw [hgs_eq]
  have hh'_le : ∀ n, ‖PowerSeries.coeff n h'‖ ≤ 1 := by
    intro n
    have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) 1 h :=
      ((PowerSeries.isRestricted_iff' 1 h).mp hhr).bddAbove_range
    have hn : ‖PowerSeries.coeff n h‖ ≤ discNorm 1 h := by
      simpa [discNorm] using PowerSeries.le_gaussNorm (fun x => ‖x‖) 1 h hbd n
    rw [PowerSeries.coeff_C_mul, norm_mul, norm_inv, hi₀]
    exact (inv_mul_le_iff₀ hdn_pos).mpr (by linarith)
  have hh'_i₀ : ‖PowerSeries.coeff i₀ h'‖ = 1 := by
    have hne : ‖PowerSeries.coeff i₀ h‖ ≠ 0 := norm_pos_iff.mp (hi₀.symm ▸ hdn_pos) |> norm_ne_zero_iff.mpr
    rw [PowerSeries.coeff_C_mul, norm_mul, norm_inv, inv_mul_cancel₀ hne]
  have hg'_le : ∀ n, ‖PowerSeries.coeff n g'‖ ≤ 1 := by
    intro n
    rw [← hmul', PowerSeries.coeff_mul]
    have hne : (Finset.HasAntidiagonal.antidiagonal n).Nonempty :=
      ⟨(n, 0), Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)⟩
    refine (hne.norm_sum_le_sup'_norm _).trans (Finset.sup'_le hne _ fun p _ => ?_)
    rw [norm_mul]
    calc ‖PowerSeries.coeff p.1 lam₀‖ * ‖PowerSeries.coeff p.2 h'‖
        ≤ 1 * 1 := mul_le_mul (norm_le_one_of_const (hlam₀_const p.1)) (hh'_le p.2)
          (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  -- Step 4: choose cutoffs `d, d'` where coefficients of `h', g'` drop strictly below `1`.
  have hh'_tend : Filter.Tendsto (fun n => ‖PowerSeries.coeff n h'‖) Filter.atTop (nhds 0) := by
    have ht := (PowerSeries.isRestricted_iff' 1 ((PowerSeries.C c₀) * h)).mp
      ((PowerSeries.isRestricted_C 1 c₀).mul hhr)
    simpa [h', PowerSeries.coeff_C_mul, norm_mul] using ht
  have hg'_tend : Filter.Tendsto (fun n => ‖PowerSeries.coeff n g'‖) Filter.atTop (nhds 0) := by
    have ht := (PowerSeries.isRestricted_iff' 1 ((PowerSeries.C c₀) * g_shift)).mp
      ((PowerSeries.isRestricted_C 1 c₀).mul hgsr)
    simpa [g', PowerSeries.coeff_C_mul, norm_mul] using ht
  obtain ⟨d0, hd0⟩ := Filter.eventually_atTop.mp (hh'_tend.eventually (gt_mem_nhds one_pos))
  obtain ⟨d', hd'⟩ := Filter.eventually_atTop.mp (hg'_tend.eventually (gt_mem_nhds one_pos))
  let d : ℕ := max d0 i₀
  -- Step 5: reduce modulo the maximal ideal of the valuation subring `𝒪` of `K`.
  let 𝒪 : Subring K :=
    { carrier := {x : K | ‖x‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        change ‖a * b‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg b) hb
      one_mem' := by change ‖(1 : K)‖ ≤ 1; simp
      add_mem' := fun {a b} ha hb => by
        change ‖a + b‖ ≤ 1; exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      zero_mem' := by change ‖(0 : K)‖ ≤ 1; simp
      neg_mem' := fun {a} ha => by change ‖-a‖ ≤ 1; simpa using ha }
  let 𝔪 : Ideal 𝒪 :=
    { carrier := {x : 𝒪 | ‖x.1‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖a.1 + b.1‖ < 1
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a.1 b.1) (max_lt ha hb)
      zero_mem' := by change ‖(0 : K)‖ < 1; simp
      smul_mem' := fun r {x} hx => by
        change ‖r.1 * x.1‖ < 1
        have hx0 : 0 ≤ ‖x.1‖ := norm_nonneg _
        rw [norm_mul]
        calc ‖r.1‖ * ‖x.1‖ ≤ 1 * ‖x.1‖ := mul_le_mul_of_nonneg_right r.2 hx0
          _ = ‖x.1‖ := one_mul _
          _ < 1 := hx }
  haveI : 𝔪.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨by change ¬ ‖(1 : K)‖ < 1; simp, fun I x _ hx_not hxI => ?_⟩
    have hx_norm : ‖x.1‖ = 1 := le_antisymm x.2 (not_lt.mp hx_not)
    have hx_ne : x.1 ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ one_pos)
    have hinv_mem : x.1⁻¹ ∈ 𝒪 := by
      change ‖x.1⁻¹‖ ≤ 1; rw [norm_inv, hx_norm, inv_one]
    have h1 : (⟨x.1⁻¹, hinv_mem⟩ : 𝒪) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx_ne)
    rw [← h1]
    exact I.mul_mem_left _ hxI
  letI : Field (𝒪 ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let F₀ : Subfield K := constSubfield Fq K
  let ιF : F₀ →+* (𝒪 ⧸ 𝔪) :=
    (Ideal.Quotient.mk 𝔪).comp
      { toFun := fun x => ⟨x.1, norm_le_one_of_const x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  letI : Algebra F₀ (𝒪 ⧸ 𝔪) := ιF.toAlgebra
  -- Step 6: build the infinite `F₀`-linear system for `b` of degree `≤ d` with `deg (b * lam₀) ≤ d'`.
  let coeffF (k : ℕ) : F₀ := ⟨PowerSeries.coeff k lam₀, hlam₀_const k⟩
  let matR (R : ℕ) : Matrix (Fin R) (Fin (d + 1)) F₀ :=
    fun r j => if j.1 ≤ d' + 1 + r.1 then coeffF (d' + 1 + r.1 - j.1) else 0
  let vκ : Fin (d + 1) → (𝒪 ⧸ 𝔪) :=
    fun j => Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff j.1 h', hh'_le j.1⟩
  have hvκ_ne : vκ ≠ 0 := by
    intro h0
    have hi := congr_fun h0 ⟨i₀, Nat.lt_succ_of_le (le_max_right _ _)⟩
    rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at hi
    change ‖PowerSeries.coeff i₀ h'‖ < 1 at hi
    linarith
  have hmat_ker : ∀ R : ℕ, ((matR R).map (algebraMap F₀ (𝒪 ⧸ 𝔪))).mulVec vκ = 0 := by
    intro R
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    let n : ℕ := d' + 1 + r.1
    let elemSum : 𝒪 := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (⟨PowerSeries.coeff p.1 lam₀, norm_le_one_of_const (hlam₀_const p.1)⟩ : 𝒪) *
        ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩
    have helem_val : elemSum.1 = PowerSeries.coeff n g' := by
      rw [show elemSum.1 = (𝒪.subtype) elemSum from rfl, map_sum 𝒪.subtype]
      change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 lam₀ * PowerSeries.coeff p.2 h' = PowerSeries.coeff n g'
      rw [← hmul', PowerSeries.coeff_mul]
    have hgn : Ideal.Quotient.mk 𝔪 elemSum = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change ‖elemSum.1‖ < 1
      rw [helem_val]
      exact hd' n (by omega)
    rw [← hgn]
    have hRHS_sum :
        Ideal.Quotient.mk 𝔪 elemSum =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.1 lam₀, norm_le_one_of_const (hlam₀_const p.1)⟩ *
            Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩ := by
      dsimp only [elemSum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => map_mul _ _ _
    have hterm_eq : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.1 lam₀, norm_le_one_of_const (hlam₀_const p.1)⟩ *
          Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩ =
        if hp : p.2 ≤ d then
          (algebraMap F₀ (𝒪 ⧸ 𝔪) (matR R r ⟨p.2, Nat.lt_succ_of_le hp⟩)) *
            vκ ⟨p.2, Nat.lt_succ_of_le hp⟩
        else 0 := by
      intro p hp
      have hsum_p : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      split_ifs with hp2
      · have hle : p.2 ≤ d' + 1 + r.1 := by omega
        have heq1 : p.1 = d' + 1 + r.1 - p.2 := by omega
        simp [matR, hle, heq1, coeffF, vκ, ιF, RingHom.algebraMap_toAlgebra]
      · have hlt : ‖PowerSeries.coeff p.2 h'‖ < 1 := hd0 p.2 (by omega)
        have hz : Ideal.Quotient.mk 𝔪 ⟨PowerSeries.coeff p.2 h', hh'_le p.2⟩ = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hlt
        rw [hz, mul_zero]
    rw [hRHS_sum, Finset.sum_congr rfl hterm_eq]
    symm
    have hflt : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        if hp : p.2 ≤ d then
          (algebraMap F₀ (𝒪 ⧸ 𝔪) (matR R r ⟨p.2, Nat.lt_succ_of_le hp⟩)) *
            vκ ⟨p.2, Nat.lt_succ_of_le hp⟩
        else 0) =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.2 ≤ d),
        if hp : p.2 ≤ d then
          (algebraMap F₀ (𝒪 ⧸ 𝔪) (matR R r ⟨p.2, Nat.lt_succ_of_le hp⟩)) *
            vκ ⟨p.2, Nat.lt_succ_of_le hp⟩
        else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro p hp hnot
      have hnp : ¬ p.2 ≤ d := fun hle => hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
      exact dite_eq_right hnp
    rw [hflt]
    refine Finset.sum_bij_ne_zero (fun p hp _ => ⟨p.2, Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2⟩)
      ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ _ p₂ hp₂ _ heq
      have h1 : p₁.1 + p₁.2 = n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₁).1
      have h2 : p₂.1 + p₂.2 = n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₂).1
      have hsnd : p₁.2 = p₂.2 := congr_arg Fin.val heq
      exact Prod.ext (by omega) hsnd
    · intro j _ hnz
      have hle : j.1 ≤ n := by
        by_contra hnot
        exact hnz (by simp [matR, show ¬ j.1 ≤ d' + 1 + r.1 by omega])
      have hjd : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
      refine ⟨(n - j.1, j.1),
        Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), hjd⟩,
        ?_, ?_⟩
      · rwa [dite_eq_left hjd]
      · apply Fin.ext; rfl
    · intro p hp _
      exact dite_eq_left (Finset.mem_filter.mp hp).2
  -- Step 7: stabilize `ker (matR R)` over `F₀` to extract a nonzero solution `b ∈ F₀[t]`.
  let kerR (R : ℕ) : Submodule F₀ (Fin (d + 1) → F₀) := LinearMap.ker (matR R).mulVecLin
  have hanti : ∀ R₁ R₂ : ℕ, R₁ ≤ R₂ → kerR R₂ ≤ kerR R₁ := by
    intro R₁ R₂ hle u hu
    ext r
    have h0 : ((matR R₂).mulVecLin u) ⟨r.1, lt_of_lt_of_le r.2 hle⟩ = 0 :=
      congr_fun hu ⟨r.1, lt_of_lt_of_le r.2 hle⟩
    exact congr_arg Subtype.val h0
  have hne : Set.Nonempty (Set.range fun R => Module.finrank F₀ (kerR R)) :=
    ⟨Module.finrank F₀ (kerR 0), 0, rfl⟩
  obtain ⟨R₀, hR₀⟩ := Nat.sInf_mem hne
  dsimp at hR₀
  obtain ⟨u, hu_ne, hu_ker⟩ :=
    exists_ne_zero_mulVec_of_ext (matR R₀) vκ hvκ_ne (hmat_ker R₀)
  have hu_all : ∀ R : ℕ, u ∈ kerR R := by
    intro R
    rcases le_total R R₀ with hle | hge
    · exact hanti R R₀ hle hu_ker
    · have hle_sub : kerR R ≤ kerR R₀ := hanti R₀ R hge
      have hmin : Module.finrank F₀ (kerR R₀) ≤ Module.finrank F₀ (kerR R) := by
        rw [hR₀]; exact Nat.sInf_le ⟨R, rfl⟩
      rw [Submodule.eq_of_le_of_finrank_le hle_sub hmin]
      exact hu_ker
  -- Step 8: assemble the polynomials `R_poly, P_poly ∈ F₀[t]`.
  let b_poly : Polynomial K := ∑ j : Fin (d + 1), Polynomial.C (u j).1 * Polynomial.X ^ j.1
  have hb_ne : b_poly ≠ 0 := by
    intro hb0
    apply hu_ne
    funext j
    apply Subtype.ext
    have h := congr_arg (Polynomial.lcoeff K j.1) hb0
    simp only [b_poly, map_sum, map_zero, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul_X_pow] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro j' _ hne; exact ite_eq_right (fun heq => hne (Fin.ext heq.symm))
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hb_const : ∀ n, b_poly.coeff n ^ Fintype.card Fq = b_poly.coeff n := by
    intro n
    have : b_poly.coeff n ∈ F₀ := by
      rw [show b_poly.coeff n = (Polynomial.lcoeff K n) b_poly from rfl]
      simp only [b_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      refine sum_mem fun j _ => ?_
      split_ifs
      · exact (u j).2
      · exact F₀.zero_mem
    exact this
  let a_poly : Polynomial K :=
    ∑ n ∈ Finset.range (d' + 1),
      Polynomial.C (PowerSeries.coeff n ((b_poly : PowerSeries K) * lam₀)) * Polynomial.X ^ n
  have ha_const : ∀ n, a_poly.coeff n ^ Fintype.card Fq = a_poly.coeff n := by
    intro n
    have : a_poly.coeff n ∈ F₀ := by
      rw [show a_poly.coeff n = (Polynomial.lcoeff K n) a_poly from rfl]
      simp only [a_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      refine sum_mem fun k _ => ?_
      split_ifs
      · rw [PowerSeries.coeff_mul]
        exact sum_mem fun p _ =>
          F₀.mul_mem (by rw [Polynomial.coeff_coe]; exact hb_const p.1) (hlam₀_const p.2)
      · exact F₀.zero_mem
    exact this
  have hba_eq : (b_poly : PowerSeries K) * lam₀ = (a_poly : PowerSeries K) := by
    ext n
    by_cases hn : n ≤ d'
    · rw [Polynomial.coeff_coe]
      have : a_poly.coeff n = PowerSeries.coeff n ((b_poly : PowerSeries K) * lam₀) := by
        rw [show a_poly.coeff n = (Polynomial.lcoeff K n) a_poly from rfl]
        simp only [a_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hne; exact ite_eq_right (fun heq => hne heq.symm)
        · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hm
      exact this.symm
    · rw [Polynomial.coeff_coe]
      have hR_zero : a_poly.coeff n = 0 := by
        rw [show a_poly.coeff n = (Polynomial.lcoeff K n) a_poly from rfl]
        simp only [a_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        refine Finset.sum_eq_zero fun k hk => ?_
        have := Finset.mem_range.mp hk
        exact ite_eq_right (by omega)
      rw [hR_zero]
      have hidx := congr_fun (hu_all (n - d')) ⟨n - (d' + 1), by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hidx
      have hidxK : ∑ j : Fin (d + 1), (matR (n - d') ⟨n - (d' + 1), by omega⟩ j).1 * (u j).1 = 0 := by
        have hcoe := map_sum F₀.subtype
          (fun j : Fin (d + 1) => matR (n - d') ⟨n - (d' + 1), by omega⟩ j * u j) Finset.univ
        calc ∑ j : Fin (d + 1), (matR (n - d') ⟨n - (d' + 1), by omega⟩ j).1 * (u j).1
            = F₀.subtype (∑ j : Fin (d + 1), matR (n - d') ⟨n - (d' + 1), by omega⟩ j * u j) :=
              hcoe.symm
          _ = F₀.subtype 0 := by rw [hidx]
          _ = 0 := map_zero _
      rw [PowerSeries.coeff_mul, ← hidxK]
      have hsum_b : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (b_poly : PowerSeries K) * PowerSeries.coeff p.2 lam₀ =
          if hp : p.1 ≤ d then
            (matR (n - d') ⟨n - (d' + 1), by omega⟩ ⟨p.1, Nat.lt_succ_of_le hp⟩).1 *
              (u ⟨p.1, Nat.lt_succ_of_le hp⟩).1
          else 0 := by
        intro p hp
        have hsum_p : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [Polynomial.coeff_coe]
        split_ifs with hp1
        · have hbc : b_poly.coeff p.1 = (u ⟨p.1, Nat.lt_succ_of_le hp1⟩).1 := by
            rw [show b_poly.coeff p.1 = (Polynomial.lcoeff K p.1) b_poly from rfl]
            simp only [b_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_eq_single ⟨p.1, Nat.lt_succ_of_le hp1⟩]
            · simp
            · intro j' _ hne; exact ite_eq_right (fun heq => hne (Fin.ext heq.symm))
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hle : p.1 ≤ d' + 1 + (n - (d' + 1)) := by omega
          have heq1 : d' + 1 + (n - (d' + 1)) - p.1 = p.2 := by omega
          simp [matR, hle, heq1, coeffF, hbc, mul_comm]
        · have hbc : b_poly.coeff p.1 = 0 := by
            rw [show b_poly.coeff p.1 = (Polynomial.lcoeff K p.1) b_poly from rfl]
            simp only [b_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            refine Finset.sum_eq_zero fun j' _ => ?_
            exact ite_eq_right (by omega)
          rw [hbc, zero_mul]
      rw [Finset.sum_congr rfl hsum_b]
      refine Finset.sum_bij_ne_zero (fun p hp hnz => ⟨p.1, by
        by_contra hnot; exact hnz (dif_neg (by omega))⟩) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        have h1 : p₁.1 + p₁.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁
        have h2 : p₂.1 + p₂.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂
        have hfst : p₁.1 = p₂.1 := congr_arg Fin.val heq
        exact Prod.ext hfst (by omega)
      · intro j _ hnz
        have hle : j.1 ≤ n := by
          by_contra hnot
          exact hnz (by simp [matR, show ¬ j.1 ≤ d' + 1 + (n - (d' + 1)) by omega])
        refine ⟨(j.1, n - j.1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, ?_⟩
        · rwa [dif_pos (Nat.lt_succ_iff.mp j.2)]
        · apply Fin.ext; rfl
      · intro p _ hnz
        have hp1 : p.1 ≤ d := by
          by_contra hnot; exact hnz (dif_neg hnot)
        rw [dif_pos hp1]
  -- Step 9: unshift by `t^m`.
  refine ⟨a_poly, Polynomial.X ^ m * b_poly,
    mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero) hb_ne, ha_const, ?_, ?_⟩
  · intro n
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hb_const _
    · simp
  · calc HahnSeries.ofPowerSeries ℤ K ((Polynomial.X ^ m * b_poly : Polynomial K) : PowerSeries K) * lam
        = HahnSeries.ofPowerSeries ℤ K (b_poly : PowerSeries K) * lam_shift := by
          rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, map_mul, hsingle_eq_Xpow]
          ring
      _ = HahnSeries.ofPowerSeries ℤ K ((b_poly : PowerSeries K) * lam₀) := by
          rw [hshift_eq, ← map_mul]
      _ = HahnSeries.ofPowerSeries ℤ K (a_poly : PowerSeries K) := by rw [hba_eq]

/-- D1b (`lem:fixed`). A quotient `a/b` of elements of `K⟨t⟩` (`b ≠ 0`) whose Laurent expansion
has coefficients in `𝔽_q` lies in `𝔽_q(t)`. -/
theorem isConstRat_of_frac (f : LaurentSeries K) (hf : HasConstCoeffs (Fq := Fq) f)
    (a b : PowerSeries K) (ha : PowerSeries.IsRestricted 1 a) (hb : PowerSeries.IsRestricted 1 b)
    (hb0 : b ≠ 0) (hab : f * HahnSeries.ofPowerSeries ℤ K b = HahnSeries.ofPowerSeries ℤ K a) :
    IsConstRat (Fq := Fq) f :=
  isConstRat_of_mul_restricted f hf b hb0 hb ⟨a, ha, hab⟩


/-- Helper for D2: exact exponential coefficient norms of the Carlitz module. -/
private lemma carlitz_expCoeff_norm (m : ℕ) :
    ‖(carlitzData (Fq := Fq) (K := K)).expCoeff m‖ =
      ((Fintype.card Fq : ℝ) ^ (m * Fintype.card Fq ^ m))⁻¹ := by
  have hbase : carlitzData (Fq := Fq) (K := K) = baseData Fq K := rfl
  rw [hbase]
  have h := baseData_expCoeff_norm (Fq := Fq) (K := K) m
  simpa [DrinfeldData.Q0, baseData] using h

/-- Helper for D2: `m ≤ q^m` when `q ≥ 2`. -/
private lemma nat_le_pow_of_two_le {q : ℕ} (hq : 2 ≤ q) : ∀ m : ℕ, m ≤ q ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have h2 : q ^ k + 1 ≤ q ^ k * q := by
      have hpos : 1 ≤ q - 1 := by omega
      have hmul : q ^ k ≤ q ^ k * (q - 1) := by
        calc q ^ k = q ^ k * 1 := (mul_one _).symm
          _ ≤ q ^ k * (q - 1) := Nat.mul_le_mul_left _ hpos
      have hsub : q ^ k * (q - 1) = q ^ k * q - q ^ k := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : q ^ k ≤ q ^ k * q := Nat.le_mul_of_pos_right _ (by omega)
      have hge : 1 ≤ q ^ k * q - q ^ k := by
        rw [← hsub]
        exact le_trans h1 hmul
      omega
    calc k + 1 ≤ q ^ k + 1 := by omega
      _ ≤ q ^ k * q := h2
      _ = q ^ (k + 1) := by rw [pow_succ]

/-- Helper for D2: real summability of `‖c_m‖ S^{q^m}`. -/
private lemma summable_norm_expCoeff_mul_pow (S : ℝ) (hS : 1 ≤ S) :
    Summable (fun m : ℕ => ‖(carlitzData (Fq := Fq) (K := K)).expCoeff m‖ *
      S ^ (Fintype.card Fq ^ m)) := by
  set q : ℕ := Fintype.card Fq with hqdef
  have hq2 : 2 ≤ q := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hqR
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * S) hqR
  let M : ℕ := max n 1
  have htail : Summable (fun k : ℕ => ‖(carlitzData (Fq := Fq) (K := K)).expCoeff (k + M)‖ *
      S ^ (q ^ (k + M))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) ?_
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    · exact mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith) _)
    · intro k
      have hm : n ≤ k + M := by omega
      have hqm_gt : 2 * S < (q : ℝ) ^ (k + M) := by
        refine lt_of_lt_of_le hn ?_
        exact pow_le_pow_right₀ hqR.le hm
      have hqm_pos : (0 : ℝ) < (q : ℝ) ^ (k + M) := pow_pos hqpos _
      have hSnonneg : 0 ≤ S := by linarith
      have hratio_nonneg : 0 ≤ S / (q : ℝ) ^ (k + M) := div_nonneg hSnonneg hqm_pos.le
      have hratio : S / (q : ℝ) ^ (k + M) ≤ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ hqm_pos]
        linarith
      have hmul1 : S ^ (q ^ (k + M)) / ((q : ℝ) ^ (k + M)) ^ (q ^ (k + M)) ≤
          (1 / 2 : ℝ) ^ (q ^ (k + M)) := by
        rw [← div_pow]
        exact pow_le_pow_left₀ hratio_nonneg hratio _
      have hden : ((q : ℝ) ^ (k + M)) ^ (q ^ (k + M)) = (q : ℝ) ^ ((k + M) * q ^ (k + M)) := by
        rw [← pow_mul]
      have hm_le_exp : ‖(carlitzData (Fq := Fq) (K := K)).expCoeff (k + M)‖ *
          S ^ (q ^ (k + M)) = S ^ (q ^ (k + M)) / (q : ℝ) ^ ((k + M) * q ^ (k + M)) := by
        rw [carlitz_expCoeff_norm]
        simp only [← hqdef]
        rw [div_eq_mul_inv, mul_comm]
      have hle1 : ‖(carlitzData (Fq := Fq) (K := K)).expCoeff (k + M)‖ *
          S ^ (q ^ (k + M)) ≤ (1 / 2 : ℝ) ^ (q ^ (k + M)) := by
        rw [hm_le_exp]
        calc S ^ (q ^ (k + M)) / (q : ℝ) ^ ((k + M) * q ^ (k + M))
            = S ^ (q ^ (k + M)) / ((q : ℝ) ^ (k + M)) ^ (q ^ (k + M)) := by rw [hden]
          _ ≤ (1 / 2 : ℝ) ^ (q ^ (k + M)) := hmul1
      have hle2 : (1 / 2 : ℝ) ^ (q ^ (k + M)) ≤ (1 / 2 : ℝ) ^ k := by
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        calc k ≤ q ^ k := nat_le_pow_of_two_le hq2 k
          _ ≤ q ^ (k + M) := Nat.pow_le_pow_right (by omega) (by omega)
      exact hle1.trans hle2
  exact (summable_nat_add_iff M).mp htail

/-- Helper for D2: the Carlitz `f`-series of every `u` lies in `K⟨t⟩`. -/
private lemma carlitz_fSeries_isRestricted_one (u : K) :
    PowerSeries.IsRestricted 1 ((carlitzData (Fq := Fq) (K := K)).fSeries u) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  set φ := carlitzData (Fq := Fq) (K := K) with hφ
  rw [PowerSeries.isRestricted_iff']
  set q : ℕ := Fintype.card Fq with hqdef
  have hq2 : 2 ≤ q := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq1
  set S : ℝ := max ‖u‖ 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 ≤ S := le_trans zero_le_one hS1
  have hsumm_norm : Summable (fun m : ℕ => ‖(carlitzData (Fq := Fq) (K := K)).expCoeff m‖ *
      S ^ (q ^ m)) := by
    simpa [hqdef, hφ] using summable_norm_expCoeff_mul_pow (Fq := Fq) (K := K) S hS1
  set C : ℝ := ∑' m, ‖(carlitzData (Fq := Fq) (K := K)).expCoeff m‖ * S ^ (q ^ m) with hCdef
  have hC0 : 0 ≤ C := tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hS0 _)
  have hbound : ∀ b : ℕ, ‖PowerSeries.coeff b (φ.fSeries u)‖ ≤
      C * ((q : ℝ)⁻¹) ^ (b + 1) := by
    intro b
    have hcoeff : PowerSeries.coeff b (φ.fSeries u) = addConst φ.Q0 (φ.funCoeff b) u := by
      simp [DrinfeldData.fSeries, addConst]
    rw [hcoeff]
    unfold addConst
    have hqinv0 : 0 ≤ ((q : ℝ)⁻¹) := inv_nonneg.mpr hqpos.le
    have hqinv1 : ((q : ℝ)⁻¹) ≤ 1 := by
      rw [inv_le_one₀ hqpos]; linarith
    have hHas : HasSum (fun m : ℕ =>
        (‖(carlitzData (Fq := Fq) (K := K)).expCoeff m‖ * S ^ (q ^ m)) *
          ((q : ℝ)⁻¹) ^ (b + 1)) (C * ((q : ℝ)⁻¹) ^ (b + 1)) := by
      exact hsumm_norm.hasSum.mul_right _
    refine tsum_of_norm_bounded hHas fun m => ?_
    have hQ0 : φ.Q0 = q := by simp [hφ, carlitzData, DrinfeldData.Q0, hqdef]
    have hterm : φ.funCoeff b m * u ^ (φ.Q0 ^ m) =
        φ.expCoeff m * (theta Fq K)⁻¹ ^ ((b + 1) * φ.Q0 ^ m) * u ^ (φ.Q0 ^ m) := rfl
    rw [hterm, norm_mul, norm_mul, norm_pow, norm_inv, CinfField.norm_theta, norm_pow]
    rw [hQ0, ← hqdef]
    -- combine
    have hfactor1 : (((q : ℝ)⁻¹) ^ ((b + 1) * q ^ m)) ≤ ((q : ℝ)⁻¹) ^ (b + 1) := by
      refine pow_le_pow_of_le_one hqinv0 hqinv1 ?_
      have : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
      calc b + 1 = (b + 1) * 1 := (mul_one _).symm
        _ ≤ (b + 1) * q ^ m := Nat.mul_le_mul_left _ this
    have hu : ‖u‖ ^ (q ^ m) ≤ S ^ (q ^ m) :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
    -- rebuild with explicit norms
    calc ‖φ.expCoeff m‖ * (((q : ℝ)⁻¹) ^ ((b + 1) * q ^ m)) * ‖u‖ ^ (q ^ m)
        ≤ ‖φ.expCoeff m‖ * (((q : ℝ)⁻¹) ^ (b + 1)) * S ^ (q ^ m) := by
          gcongr
      _ = (‖(carlitzData (Fq := Fq) (K := K)).expCoeff m‖ * S ^ (q ^ m)) *
            ((q : ℝ)⁻¹) ^ (b + 1) := by
          simp [hφ]; ring
  -- squeeze to zero
  have htend : Filter.Tendsto (fun b : ℕ => C * ((q : ℝ)⁻¹) ^ (b + 1))
      Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun b : ℕ => ((q : ℝ)⁻¹) ^ b) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hqpos.le)
        (inv_lt_one_of_one_lt₀ hq1)
    have h0 : Filter.Tendsto (fun b : ℕ => ((q : ℝ)⁻¹) ^ (b + 1)) Filter.atTop (nhds 0) := by
      have := hb.mul_const ((q : ℝ)⁻¹)
      simpa [pow_succ] using this
    simpa using h0.const_mul C
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun b => by
      simpa using mul_nonneg (norm_nonneg (PowerSeries.coeff b (φ.fSeries u))) zero_le_one)
    (Filter.Eventually.of_forall fun b => by simpa using hbound b) htend

/-- D2 (Carlitz period). There is `π ≠ 0` with `e_C(π) = 0` (contraction to a root of
`λ^{q-1} = -θ`); then `ω = f_π ≠ 0`, `ω ∈ K⟨t⟩` and `σω = (t - θ) ω`. -/
theorem exists_carlitz_period :
    ∃ π : K, π ≠ 0 ∧ (carlitzData (Fq := Fq) (K := K)).expVal π = 0 ∧
      (carlitzData (Fq := Fq) (K := K)).fSeries π ≠ 0 ∧
      PowerSeries.IsRestricted 1 ((carlitzData (Fq := Fq) (K := K)).fSeries π) ∧
      coeffPow (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).fSeries π) =
        (PowerSeries.X - PowerSeries.C (theta Fq K)) * (carlitzData (Fq := Fq) (K := K)).fSeries π := by
  classical
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  set φ := carlitzData (Fq := Fq) (K := K) with hφ
  have hφbase : φ = baseData Fq K := rfl
  obtain ⟨w, π, hw_ne, hπeq, hπ_exp0, hw_exp0⟩ :=
    exists_period_base (Fq := Fq) (K := K) 1 Nat.one_pos
  have hπ_exp : φ.expVal π = 0 := by
    rw [hφbase]; exact hπ_exp0
  have hw_exp : φ.expVal w ≠ 0 := by
    rw [hφbase]; exact hw_exp0
  refine ⟨π, ?_, hπ_exp, ?_, ?_, ?_⟩
  · rw [hπeq]; exact mul_ne_zero (by
      intro h0
      have hn := CinfField.norm_theta (Fq := Fq) (K := K)
      rw [h0, norm_zero] at hn
      have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
        have := Fintype.one_lt_card (α := Fq)
        exact_mod_cast (by omega : 0 < Fintype.card Fq)
      linarith) hw_ne
  · have h0 : PowerSeries.coeff 0 (φ.fSeries π) = φ.expVal w := by
      rw [hπeq, DrinfeldData.fSeries_theta_mul (φ := φ) w]
      simp
    intro hzero
    have := congrArg (fun f : PowerSeries K => PowerSeries.coeff 0 f) hzero
    rw [h0] at this
    exact hw_exp (by simpa using this)
  · simpa [hφ] using carlitz_fSeries_isRestricted_one (Fq := Fq) (K := K) π
  · let j0 : Fin φ.r := ⟨0, φ.r_pos⟩
    have hsum : (∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol π j) =
        PowerSeries.C (φ.κ 1) * φ.Gcol π j0 := by
      refine Finset.sum_eq_single j0 ?_ ?_
      · intro j _ hj
        have hj0 : j.1 = 0 := by
          have hr1 : φ.r = 1 := rfl
          have := j.2
          omega
        exact absurd (Fin.ext hj0) hj
      · intro hnot
        exact absurd (Finset.mem_univ j0) hnot
    have hκ1 : φ.κ 1 = 1 := by simp [φ, carlitzData]
    have hG : φ.Gcol π j0 = coeffPow (Fintype.card Fq) (φ.fSeries π) := by
      have hQj : φ.Q0 ^ (j0.1 + 1) = Fintype.card Fq := by
        simp [j0, φ, carlitzData, DrinfeldData.Q0]
      show coeffPow (φ.Q0 ^ (j0.1 + 1)) (φ.fSeries π) =
        coeffPow (Fintype.card Fq) (φ.fSeries π)
      rw [hQj]
    have htel := DrinfeldData.tel_series (φ := φ) π
    rw [hsum] at htel
    rw [hκ1] at htel
    have hC1 : PowerSeries.C (1 : K) = 1 := map_one _
    rw [hC1, one_mul, hG] at htel
    simp [hπ_exp] at htel
    exact htel.symm

/-- D3 helper: `x ↦ x^q` as a ring homomorphism on `K`. -/
noncomputable def qPowRingHom_Denis_Basic (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : K →+* K where
  toFun x := x ^ Fintype.card Fq
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' a b := by
    haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    haveI : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    rw [hk, add_pow_char_pow]

/-- D3 helper: `coeffPow q` on a polynomial equals `Polynomial.map (qPowRingHom_Denis_Basic Fq K)`. -/
private lemma coeffPow_coe_polynomial (P : Polynomial K) :
    coeffPow (Fintype.card Fq) (P : PowerSeries K) =
      ((P.map (qPowRingHom_Denis_Basic Fq K) : Polynomial K) : PowerSeries K) := by
  ext n
  rw [coeffPow, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_map]
  rfl

/-- D3 helper: `coeffPow q` is multiplicative (it equals `PowerSeries.map (qPowRingHom_Denis_Basic Fq K)`). -/
private lemma coeffPow_eq_map (f : PowerSeries K) :
    coeffPow (Fintype.card Fq) f = PowerSeries.map (qPowRingHom_Denis_Basic Fq K) f := by
  ext n
  rw [coeffPow, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  rfl

/-- D3a (`lem:weights`, `𝓡 = {1}`). If `h ∈ K(t)^×` and `σ(h)/h = (t - θ)^d` with `d ∈ ℤ`
(`σ` raising coefficients to the `q`-th power), then `d = 0`. Stated with numerator and
denominator: `σ(P) R = (t-θ)^d P σ(R)` for `d ≥ 0`, and symmetrically. -/
theorem weights_eq_zero (P R : Polynomial K) (hP : P ≠ 0) (hR : R ≠ 0) (d : ℕ)
    (h : coeffPow (Fintype.card Fq) (P : PowerSeries K) * (R : PowerSeries K) =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) ^ d * (P : PowerSeries K) *
        coeffPow (Fintype.card Fq) (R : PowerSeries K)) :
    d = 0 := by
  have hpoly : P.map (qPowRingHom_Denis_Basic Fq K) * R =
      (Polynomial.X - Polynomial.C (theta Fq K)) ^ d * P * R.map (qPowRingHom_Denis_Basic Fq K) := by
    apply Polynomial.coe_injective
    simpa [coeffPow_coe_polynomial, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] using h
  have hinj : Function.Injective (qPowRingHom_Denis_Basic Fq K) := (qPowRingHom_Denis_Basic Fq K).injective
  have hPmap_ne : P.map (qPowRingHom_Denis_Basic Fq K) ≠ 0 := by
    intro h0; exact hP (Polynomial.map_injective _ hinj (by simpa using h0))
  have hRmap_ne : R.map (qPowRingHom_Denis_Basic Fq K) ≠ 0 := by
    intro h0; exact hR (Polynomial.map_injective _ hinj (by simpa using h0))
  have ht_ne : (Polynomial.X - Polynomial.C (theta Fq K) : Polynomial K) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hdeg := congr_arg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul hPmap_ne hR,
      Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero d ht_ne) hP) hRmap_ne,
      Polynomial.natDegree_mul (pow_ne_zero d ht_ne) hP,
      Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one,
      Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at hdeg
  omega

/-- D3b (`lem:norat`). If `f_w ∈ K(t)` (i.e. `R f_w = P` for polynomials, `R ≠ 0`) then `w = 0`. -/
theorem eq_zero_of_fSeries_rat (w : K) (P R : Polynomial K) (hR : R ≠ 0)
    (h : (R : PowerSeries K) * (carlitzData (Fq := Fq) (K := K)).fSeries w = (P : PowerSeries K)) :
    w = 0 := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  let φ := carlitzData (Fq := Fq) (K := K)
  let f := φ.fSeries w
  -- Step 1: reduce to coprime `P₀, R₀` with `R₀` monic.
  let g := EuclideanDomain.gcd P R
  have hg_ne : g ≠ 0 := fun h0 => hR (by
    have hdvd := EuclideanDomain.gcd_dvd_right P R
    change g ∣ R at hdvd
    rw [h0, zero_dvd_iff] at hdvd; exact hdvd)
  obtain ⟨P₁, hP₁⟩ := EuclideanDomain.gcd_dvd_left P R
  obtain ⟨R₁, hR₁⟩ := EuclideanDomain.gcd_dvd_right P R
  have hR₁_ne : R₁ ≠ 0 := fun h0 => hR (by rw [hR₁, h0, mul_zero])
  have hcop₁ : IsCoprime P₁ R₁ := by
    refine ⟨EuclideanDomain.gcdA P R, EuclideanDomain.gcdB P R, ?_⟩
    apply mul_left_cancel₀ hg_ne
    have hbez := (EuclideanDomain.gcd_eq_gcd_ab P R).symm
    calc g * (EuclideanDomain.gcdA P R * P₁ + EuclideanDomain.gcdB P R * R₁)
        = (g * P₁) * EuclideanDomain.gcdA P R + (g * R₁) * EuclideanDomain.gcdB P R := by ring
      _ = P * EuclideanDomain.gcdA P R + R * EuclideanDomain.gcdB P R := by rw [← hP₁, ← hR₁]
      _ = g := hbez
      _ = g * 1 := (mul_one g).symm
  let lc := R₁.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR₁_ne
  let P₀ : Polynomial K := Polynomial.C lc⁻¹ * P₁
  let R₀ : Polynomial K := Polynomial.C lc⁻¹ * R₁
  have hR₀_monic : R₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hR₀_ne : R₀ ≠ 0 := hR₀_monic.ne_zero
  have hcop₀ : IsCoprime P₀ R₀ := by
    have hu : IsUnit (Polynomial.C lc⁻¹ : Polynomial K) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
    exact (isCoprime_mul_unit_left_left hu P₁ R₀).mpr
      ((isCoprime_mul_unit_left_right hu P₁ R₁).mpr hcop₁)
  have h0_eq : (R₀ : PowerSeries K) * f = (P₀ : PowerSeries K) := by
    have h1 : (g : PowerSeries K) * ((R₁ : PowerSeries K) * f) =
        (g : PowerSeries K) * (P₁ : PowerSeries K) := by
      calc (g : PowerSeries K) * ((R₁ : PowerSeries K) * f)
          = ((g * R₁ : Polynomial K) : PowerSeries K) * f := by rw [Polynomial.coe_mul]; ring
        _ = (R : PowerSeries K) * f := by rw [← hR₁]
        _ = (P : PowerSeries K) := h
        _ = ((g * P₁ : Polynomial K) : PowerSeries K) := by rw [hP₁]
        _ = (g : PowerSeries K) * (P₁ : PowerSeries K) := Polynomial.coe_mul _ _
    have hg_ps_ne : (g : PowerSeries K) ≠ 0 := by
      intro h0
      apply hg_ne
      ext n
      have := congr_arg (PowerSeries.coeff n) h0
      simpa [Polynomial.coeff_coe] using this
    have h2 : (R₁ : PowerSeries K) * f = (P₁ : PowerSeries K) :=
      mul_left_cancel₀ hg_ps_ne h1
    calc (R₀ : PowerSeries K) * f
        = PowerSeries.C lc⁻¹ * ((R₁ : PowerSeries K) * f) := by
          simp only [R₀, Polynomial.coe_mul, Polynomial.coe_C]; ring
      _ = PowerSeries.C lc⁻¹ * (P₁ : PowerSeries K) := by rw [h2]
      _ = (P₀ : PowerSeries K) := by
          simp only [P₀, Polynomial.coe_mul, Polynomial.coe_C]
  -- Step 2: apply `σ = coeffPow q` and use (tel) `σ f = (t - θ) f + e_C(w)`.
  have htel : coeffPow (Fintype.card Fq) f =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * f + PowerSeries.C (φ.expVal w) := by
    have ht := φ.tel_series w
    have hsum : ∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j =
        coeffPow (Fintype.card Fq) f := by
      have : φ.Gcol w ⟨0, Nat.one_pos⟩ = coeffPow (Fintype.card Fq) f := by
        ext n
        simp [DrinfeldData.Gcol, DrinfeldData.Q0, φ, carlitzData, coeffPow]
        rfl
      rw [show (∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j) =
          PowerSeries.C (φ.κ 1) * φ.Gcol w ⟨0, Nat.one_pos⟩ from by
        change ∑ j : Fin 1, _ = _
        rw [Fin.sum_univ_one]; rfl]
      rw [this, show φ.κ 1 = 1 by simp [φ, carlitzData], map_one, one_mul]
    rw [hsum] at ht
    exact eq_add_of_sub_eq ht.symm
  have hpoly_frob : R₀.map (qPowRingHom_Denis_Basic Fq K) *
      ((Polynomial.X - Polynomial.C (theta Fq K)) * P₀ + Polynomial.C (φ.expVal w) * R₀) =
      R₀ * P₀.map (qPowRingHom_Denis_Basic Fq K) := by
    apply Polynomial.coe_injective
    have hsig : coeffPow (Fintype.card Fq) ((R₀ : PowerSeries K) * f) =
        coeffPow (Fintype.card Fq) (P₀ : PowerSeries K) := by rw [h0_eq]
    rw [coeffPow_eq_map, map_mul, ← coeffPow_eq_map, ← coeffPow_eq_map,
      coeffPow_coe_polynomial, coeffPow_coe_polynomial, htel] at hsig
    have hmul := congr_arg (fun z : PowerSeries K => (R₀ : PowerSeries K) * z) hsig
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_C]
    calc ((R₀.map (qPowRingHom_Denis_Basic Fq K) : Polynomial K) : PowerSeries K) *
          ((PowerSeries.X - PowerSeries.C (theta Fq K)) * (P₀ : PowerSeries K) +
            PowerSeries.C (φ.expVal w) * (R₀ : PowerSeries K))
        = (R₀ : PowerSeries K) * (((R₀.map (qPowRingHom_Denis_Basic Fq K) : Polynomial K) : PowerSeries K) *
            ((PowerSeries.X - PowerSeries.C (theta Fq K)) * f + PowerSeries.C (φ.expVal w))) := by
          rw [← h0_eq]; ring
      _ = (R₀ : PowerSeries K) * ((P₀.map (qPowRingHom_Denis_Basic Fq K) : Polynomial K) : PowerSeries K) :=
          hmul
  -- Step 3: `σ(R₀) = R₀` since `σ(P₀), σ(R₀)` are coprime and both monic of the same degree.
  have hcop_sig : IsCoprime (P₀.map (qPowRingHom_Denis_Basic Fq K)) (R₀.map (qPowRingHom_Denis_Basic Fq K)) := by
    obtain ⟨u, v, huv⟩ := hcop₀
    refine ⟨u.map (qPowRingHom_Denis_Basic Fq K), v.map (qPowRingHom_Denis_Basic Fq K), ?_⟩
    rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv, Polynomial.map_one]
  have hdvd : R₀.map (qPowRingHom_Denis_Basic Fq K) ∣ R₀ := by
    have hd1 : R₀.map (qPowRingHom_Denis_Basic Fq K) ∣ R₀ * P₀.map (qPowRingHom_Denis_Basic Fq K) :=
      ⟨_, hpoly_frob.symm⟩
    exact hcop_sig.symm.dvd_of_dvd_mul_right hd1
  have hR₀_map_monic : (R₀.map (qPowRingHom_Denis_Basic Fq K)).Monic := hR₀_monic.map _
  have hR₀_fixed : R₀.map (qPowRingHom_Denis_Basic Fq K) = R₀ := by
    have hdeg_eq : (R₀.map (qPowRingHom_Denis_Basic Fq K)).natDegree = R₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (qPowRingHom_Denis_Basic Fq K).injective R₀
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 => hR₀_ne (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hR₀_map_monic.ne_zero hq_ne, hdeg_eq] at this
      omega
    have hq_eq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hq_lc : q.coeff 0 = 1 := by
      have hlc := congr_arg Polynomial.leadingCoeff hq
      rw [hR₀_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hR₀_map_monic.leadingCoeff,
        one_mul, hq_eq_C, Polynomial.leadingCoeff_C] at hlc
      exact hlc.symm
    rw [hq_eq_C, hq_lc, map_one, mul_one] at hq
    exact hq.symm
  have hR₀_const : ∀ j, R₀.coeff j ^ Fintype.card Fq = R₀.coeff j := by
    intro j
    have := congr_arg (Polynomial.lcoeff K j) hR₀_fixed
    simpa [Polynomial.coeff_map, qPowRingHom_Denis_Basic] using this
  -- Step 4: if `w ≠ 0`, use local isometry (E3) and strict ultrametric inequality.
  by_contra hw
  obtain ⟨ρ, hρ_pos, hiso, _⟩ := φ.exists_local_isometry
  have hq_gt : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hnorm_theta : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta
  have hnorm_w_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  -- Choose `N₀` so that for all `i ≥ N₀`, `‖w / θ^{i+1}‖ ≤ ρ`.
  have htend : Filter.Tendsto (fun i : ℕ => ‖w‖ / (Fintype.card Fq : ℝ) ^ (i + 1))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun i : ℕ => ((Fintype.card Fq : ℝ)⁻¹) ^ (i + 1))
        Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq_gt)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv, inv_pow] using hinv.const_mul ‖w‖
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hρ_pos))
  let D : ℕ := R₀.natDegree
  let N : ℕ := max (max (P₀.natDegree + 1) D) (N₀ + D)
  have hND : D ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNP : P₀.natDegree < N :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (le_max_left _ _) (le_max_left (max (P₀.natDegree + 1) D) (N₀ + D)))
  have hNN₀ : N₀ ≤ N - D := by
    have := le_max_right (max (P₀.natDegree + 1) D) (N₀ + D)
    omega
  have hcoeff_P : PowerSeries.coeff N (P₀ : PowerSeries K) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hNP
  have hcoeff_Rf : PowerSeries.coeff N ((R₀ : PowerSeries K) * f) =
      ∑ j ∈ Finset.range (D + 1), R₀.coeff j * PowerSeries.coeff (N - j) f := by
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (R₀ : PowerSeries K) * PowerSeries.coeff j f)]
    have hsub : Finset.range (D + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.succ_le_succ hND)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_coe]
    · intro j _ hj_not
      have hgt : D < j := by simp only [Finset.mem_range] at hj_not; omega
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hnorm_f : ∀ i : ℕ, N₀ ≤ i →
      ‖PowerSeries.coeff i f‖ = ‖w‖ / (Fintype.card Fq : ℝ) ^ (i + 1) := by
    intro i hi
    have harg : ‖w / theta Fq K ^ (i + 1)‖ = ‖w‖ / (Fintype.card Fq : ℝ) ^ (i + 1) := by
      rw [norm_div, norm_pow, hnorm_theta]
    have hleρ : ‖w / theta Fq K ^ (i + 1)‖ ≤ ρ := harg.symm ▸ (hN₀ i hi).le
    have hiso_i := hiso (w / theta Fq K ^ (i + 1)) 0 hleρ (by simp [hρ_pos.le])
    have he0 : φ.expVal 0 = 0 := by
      have hQ0 : φ.Q0 ≠ 0 := by
        dsimp [DrinfeldData.Q0, φ, carlitzData]
        simp [Fintype.card_ne_zero]
      unfold DrinfeldData.expVal addConst
      have hterm : ∀ m : ℕ, φ.expCoeff m * (0 : K) ^ φ.Q0 ^ m = 0 := fun m => by
        rw [zero_pow (pow_ne_zero m hQ0), mul_zero]
      simp [hterm]
    rw [he0, sub_zero, sub_zero] at hiso_i
    rw [show PowerSeries.coeff i f = φ.expVal (w / theta Fq K ^ (i + 1)) by
      unfold f DrinfeldData.fSeries DrinfeldData.expVal addConst
      rw [PowerSeries.coeff_mk]
      congr 1; funext m
      dsimp [DrinfeldData.funCoeff]
      rw [div_pow, ← pow_mul, mul_comm (i + 1), pow_mul]
      ring]
    rw [hiso_i, harg]
  have hdom : ∀ j ∈ Finset.range (D + 1), j ≠ D →
      ‖R₀.coeff j * PowerSeries.coeff (N - j) f‖ <
        ‖R₀.coeff D * PowerSeries.coeff (N - D) f‖ := by
    intro j hj hne
    have hj_lt : j < D := by simp only [Finset.mem_range] at hj; omega
    have hD_norm : ‖R₀.coeff D‖ = 1 := by
      change ‖R₀.leadingCoeff‖ = 1
      rw [hR₀_monic.leadingCoeff, norm_one]
    have hNj_ge : N₀ ≤ N - j := by omega
    rw [norm_mul, norm_mul, hD_norm, one_mul,
      hnorm_f (N - j) hNj_ge, hnorm_f (N - D) hNN₀]
    have hpow_lt : (Fintype.card Fq : ℝ) ^ (N - D + 1) < (Fintype.card Fq : ℝ) ^ (N - j + 1) :=
      pow_lt_pow_right₀ hq_gt (by omega)
    have hfrac_lt : ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1) <
        ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - D + 1) :=
      div_lt_div_of_pos_left hnorm_w_pos (pow_pos (by linarith) _) hpow_lt
    calc ‖R₀.coeff j‖ * (‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1))
        ≤ 1 * (‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1)) :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_const (hR₀_const j)) (by positivity)
      _ = ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - j + 1) := one_mul _
      _ < ‖w‖ / (Fintype.card Fq : ℝ) ^ (N - D + 1) := hfrac_lt
  have hna : IsNonarchimedean (fun x : K => ‖x‖) := IsUltrametricDist.norm_add_le_max
  have hnorm_sum : ‖PowerSeries.coeff N ((R₀ : PowerSeries K) * f)‖ =
      ‖R₀.coeff D * PowerSeries.coeff (N - D) f‖ := by
    rw [hcoeff_Rf]
    exact hna.apply_sum_eq_of_lt (fun j => R₀.coeff j * PowerSeries.coeff (N - j) f)
      (s := Finset.range (D + 1)) (k := D)
      (by simp) (Finset.mem_range.mpr (Nat.lt_succ_self D)) hdom
  have hpos_sum : 0 < ‖PowerSeries.coeff N ((R₀ : PowerSeries K) * f)‖ := by
    rw [hnorm_sum, norm_mul,
      show ‖R₀.coeff D‖ = 1 by change ‖R₀.leadingCoeff‖ = 1; rw [hR₀_monic.leadingCoeff, norm_one],
      one_mul, hnorm_f (N - D) hNN₀]
    exact div_pos hnorm_w_pos (pow_pos (by linarith) _)
  rw [h0_eq, hcoeff_P, norm_zero] at hpos_sum
  exact lt_irrefl 0 hpos_sum

/-! ### Helpers for `zeroth_algebraicIndependent` (DAS D4, `prop:zeroth`) -/

/-- D4 helper: `x ↦ x^q` as a ring automorphism of the algebraically closed field `K`. -/
noncomputable def qPowEquivD4 (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : K ≃+* K :=
  RingEquiv.ofBijective (qPowRingHom_Denis_Basic Fq K)
    ⟨(qPowRingHom_Denis_Basic Fq K).injective,
      fun y => by
        haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
        have hdeg : (Polynomial.X ^ Fintype.card Fq - Polynomial.C y).degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C Fintype.card_pos]
          exact_mod_cast Fintype.card_ne_zero
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
        refine ⟨x, ?_⟩
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
        exact hx⟩

/-- D4 helper: `algebraMap (Polynomial L) (RatFunc L) P = RatFunc.ofFractionRing (Localization.mk P 1)`. -/
lemma rf_alg_eq_mk_Denis_Basic {L : Type*} [Field L] (P : Polynomial L) :
    algebraMap (Polynomial L) (RatFunc L) P =
      RatFunc.ofFractionRing (Localization.mk P (1 : nonZeroDivisors (Polynomial L))) := by
  simp

/-- D4 helper: coefficientwise Frobenius automorphism `σ` of `K(t)`. -/
noncomputable def rfFrobD4 (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] :
    RatFunc K ≃+* RatFunc K :=
  let hφ : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap (Polynomial.mapRingHom (qPowEquivD4 Fq K).toRingHom)
        (nonZeroDivisors (Polynomial K)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff (qPowEquivD4 Fq K).injective).mpr (nonZeroDivisors.ne_zero hx))
  let hψ : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap (Polynomial.mapRingHom (qPowEquivD4 Fq K).symm.toRingHom)
        (nonZeroDivisors (Polynomial K)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff (qPowEquivD4 Fq K).symm.injective).mpr
        (nonZeroDivisors.ne_zero hx))
  let φ := RatFunc.mapRingHom (Polynomial.mapRingHom (qPowEquivD4 Fq K).toRingHom) hφ
  let ψ := RatFunc.mapRingHom (Polynomial.mapRingHom (qPowEquivD4 Fq K).symm.toRingHom) hψ
  { toFun := φ
    invFun := ψ
    left_inv := fun r => by
      have h : ψ.comp φ = RingHom.id (RatFunc K) := by
        apply IsFractionRing.ringHom_ext (A := Polynomial K)
        intro P
        simp only [RingHom.comp_apply, RingHom.id_apply, φ, ψ, rf_alg_eq_mk_Denis_Basic]
        change RatFunc.map _ hψ (RatFunc.map _ hφ (RatFunc.ofFractionRing (Localization.mk P 1))) = _
        rw [RatFunc.map_apply_ofFractionRing_mk, RatFunc.map_apply_ofFractionRing_mk]
        simp [Polynomial.map_map]
      exact DFunLike.congr_fun h r
    right_inv := fun r => by
      have h : φ.comp ψ = RingHom.id (RatFunc K) := by
        apply IsFractionRing.ringHom_ext (A := Polynomial K)
        intro P
        simp only [RingHom.comp_apply, RingHom.id_apply, φ, ψ, rf_alg_eq_mk_Denis_Basic]
        change RatFunc.map _ hφ (RatFunc.map _ hψ (RatFunc.ofFractionRing (Localization.mk P 1))) = _
        rw [RatFunc.map_apply_ofFractionRing_mk, RatFunc.map_apply_ofFractionRing_mk]
        simp [Polynomial.map_map]
      exact DFunLike.congr_fun h r
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

/-- D4 helper: `rfFrobD4` acts on polynomials by mapping coefficients via `qPowRingHom_Denis_Basic`. -/
private lemma rfFrobD4_poly (P : Polynomial K) :
    rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) P) =
      algebraMap (Polynomial K) (RatFunc K) (P.map (qPowRingHom_Denis_Basic Fq K)) := by
  have hφ : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap (Polynomial.mapRingHom (qPowEquivD4 Fq K).toRingHom)
        (nonZeroDivisors (Polynomial K)) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff (qPowEquivD4 Fq K).injective).mpr (nonZeroDivisors.ne_zero hx))
  change RatFunc.map (Polynomial.mapRingHom (qPowEquivD4 Fq K).toRingHom) hφ
    (algebraMap (Polynomial K) (RatFunc K) P) = _
  rw [rf_alg_eq_mk_Denis_Basic, RatFunc.map_apply_ofFractionRing_mk]
  have hr_eq : RatFunc.ofFractionRing
      (Localization.mk (P.map (qPowEquivD4 Fq K).toRingHom)
        ⟨Polynomial.mapRingHom (qPowEquivD4 Fq K).toRingHom ↑(1 : nonZeroDivisors (Polynomial K)),
          hφ (1 : nonZeroDivisors (Polynomial K)).2⟩) =
      algebraMap (Polynomial K) (RatFunc K) (P.map (qPowEquivD4 Fq K).toRingHom) :=
    (congr_arg (fun d => RatFunc.ofFractionRing
      (Localization.mk (P.map (qPowEquivD4 Fq K).toRingHom) d))
      (show (⟨Polynomial.mapRingHom (qPowEquivD4 Fq K).toRingHom ↑(1 : nonZeroDivisors (Polynomial K)),
          hφ (1 : nonZeroDivisors (Polynomial K)).2⟩ : nonZeroDivisors (Polynomial K)) = 1 from
        Subtype.ext (by simp))).trans (rf_alg_eq_mk_Denis_Basic _).symm
  exact hr_eq

/-- D4 helper: coefficientwise Frobenius automorphism `σ` of `K((t))`. -/
noncomputable def laurentFrobD4 (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] :
    LaurentSeries K ≃+* LaurentSeries K where
  toFun f := f.map (qPowEquivD4 Fq K).toRingHom
  invFun f := f.map (qPowEquivD4 Fq K).symm.toRingHom
  left_inv f := by ext z; simp [HahnSeries.map_coeff]
  right_inv f := by ext z; simp [HahnSeries.map_coeff]
  map_mul' f g := HahnSeries.map_mul (qPowEquivD4 Fq K).toRingHom.toNonUnitalRingHom
  map_add' f g := by ext z; simp [HahnSeries.map_coeff, map_add]

/-- D4 helper: `laurentFrobD4` intertwines `algebraMap K(t) K((t))` with `rfFrobD4`. -/
private lemma laurentFrobD4_rf (r : RatFunc K) :
    laurentFrobD4 Fq K (algebraMap (RatFunc K) (LaurentSeries K) r) =
      algebraMap (RatFunc K) (LaurentSeries K) (rfFrobD4 Fq K r) := by
  have h : (laurentFrobD4 Fq K).toRingHom.comp (algebraMap (RatFunc K) (LaurentSeries K)) =
      (algebraMap (RatFunc K) (LaurentSeries K)).comp (rfFrobD4 Fq K).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := Polynomial K)
    intro P
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, rfFrobD4_poly]
    rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K),
      ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
    ext z
    cases z with
    | ofNat m =>
      change qPowRingHom_Denis_Basic Fq K ((HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K)).coeff (m : ℤ)) =
        (HahnSeries.ofPowerSeries ℤ K ((P.map (qPowRingHom_Denis_Basic Fq K) : Polynomial K) : PowerSeries K)).coeff (m : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
    | negSucc m =>
      have hnotin : Int.negSucc m ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
        rintro ⟨j, hj⟩; change (j : ℤ) = Int.negSucc m at hj; omega
      change qPowRingHom_Denis_Basic Fq K ((HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K)).coeff (Int.negSucc m)) =
        (HahnSeries.ofPowerSeries ℤ K ((P.map (qPowRingHom_Denis_Basic Fq K) : Polynomial K) : PowerSeries K)).coeff (Int.negSucc m)
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range hnotin, HahnSeries.embDomain_of_notMem_range hnotin,
        map_zero]
  exact DFunLike.congr_fun h r

/-- D4 helper: `laurentFrobD4` applied to `ofPowerSeries f` is `ofPowerSeries (coeffPow q f)`. -/
private lemma laurentFrobD4_ofPowerSeries (f : PowerSeries K) :
    laurentFrobD4 Fq K (HahnSeries.ofPowerSeries ℤ K f) =
      HahnSeries.ofPowerSeries ℤ K (coeffPow (Fintype.card Fq) f) := by
  ext z
  cases z with
  | ofNat m =>
    rw [show (laurentFrobD4 Fq K (HahnSeries.ofPowerSeries ℤ K f)).coeff (Int.ofNat m) =
        ((HahnSeries.ofPowerSeries ℤ K f).coeff (Int.ofNat m)) ^ Fintype.card Fq from rfl]
    change ((HahnSeries.ofPowerSeries ℤ K f).coeff (m : ℤ)) ^ Fintype.card Fq =
      (HahnSeries.ofPowerSeries ℤ K (coeffPow (Fintype.card Fq) f)).coeff (m : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
    simp [coeffPow]
  | negSucc m =>
    have hnotin : Int.negSucc m ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
      rintro ⟨j, hj⟩; change (j : ℤ) = Int.negSucc m at hj; omega
    change ((HahnSeries.ofPowerSeries ℤ K f).coeff (Int.negSucc m)) ^ Fintype.card Fq =
      (HahnSeries.ofPowerSeries ℤ K (coeffPow (Fintype.card Fq) f)).coeff (Int.negSucc m)
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range hnotin, HahnSeries.embDomain_of_notMem_range hnotin,
      zero_pow Fintype.card_ne_zero]

/-- D4 helper: `a_rf := t - θ` in `RatFunc K`. -/
private noncomputable def aRF (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (theta Fq K))

private lemma aRF_ne_zero : aRF Fq K ≠ 0 := fun h0 =>
  Polynomial.X_sub_C_ne_zero (theta Fq K)
    (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact h0))

/-- D4 helper: `weights_eq_zero` in `RatFunc K`: if `r ≠ 0` satisfies
`a^m * σ(r) = a^w * r` (`m, w : ℕ`), then `m = w` and `σ(r) = r`. -/
private lemma rf_weights_eq {r : RatFunc K} (hr : r ≠ 0) {m w : ℕ}
    (h : aRF Fq K ^ m * rfFrobD4 Fq K r = aRF Fq K ^ w * r) :
    m = w ∧ rfFrobD4 Fq K r = r := by
  have hm_eq : m = w := by
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
    have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hp_ne : p ≠ 0 := fun hp => hr (by simp [hp])
    have hq_rf : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
      fun h0 => hq_ne (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact h0))
    have hσq_rf : rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) q) ≠ 0 :=
      fun h0 => hq_rf ((rfFrobD4 Fq K).injective (by rw [map_zero]; exact h0))
    have hcross : aRF Fq K ^ m * (algebraMap (Polynomial K) (RatFunc K) (p.map (qPowRingHom_Denis_Basic Fq K)) *
        algebraMap (Polynomial K) (RatFunc K) q) =
      aRF Fq K ^ w * (algebraMap (Polynomial K) (RatFunc K) p *
        algebraMap (Polynomial K) (RatFunc K) (q.map (qPowRingHom_Denis_Basic Fq K))) := by
      rw [← rfFrobD4_poly p, ← rfFrobD4_poly q]
      have h1 := congr_arg (fun z => z * (algebraMap (Polynomial K) (RatFunc K) q *
        rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) q))) h
      rw [map_div₀] at h1
      calc aRF Fq K ^ m * (rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) p) *
              algebraMap (Polynomial K) (RatFunc K) q)
          = aRF Fq K ^ m * (rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) p) /
              rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) q)) *
              (algebraMap (Polynomial K) (RatFunc K) q *
                rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) q)) := by
            field_simp [hσq_rf]
        _ = aRF Fq K ^ w * (algebraMap (Polynomial K) (RatFunc K) p /
              algebraMap (Polynomial K) (RatFunc K) q) *
              (algebraMap (Polynomial K) (RatFunc K) q *
                rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) q)) := h1
        _ = aRF Fq K ^ w * (algebraMap (Polynomial K) (RatFunc K) p *
              rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) q)) := by
            field_simp [hq_rf]
    have ha_ne : aRF Fq K ≠ 0 := aRF_ne_zero
    by_cases hle : m ≤ w
    · have hd : rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) p) *
          algebraMap (Polynomial K) (RatFunc K) q =
        aRF Fq K ^ (w - m) * algebraMap (Polynomial K) (RatFunc K) p *
          rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) q) := by
        apply mul_left_cancel₀ (pow_ne_zero m ha_ne)
        rw [rfFrobD4_poly p, rfFrobD4_poly q, hcross]
        calc aRF Fq K ^ w * (algebraMap (Polynomial K) (RatFunc K) p *
                algebraMap (Polynomial K) (RatFunc K) (q.map (qPowRingHom_Denis_Basic Fq K)))
            = (aRF Fq K ^ m * aRF Fq K ^ (w - m)) *
                (algebraMap (Polynomial K) (RatFunc K) p *
                  algebraMap (Polynomial K) (RatFunc K) (q.map (qPowRingHom_Denis_Basic Fq K))) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
          _ = aRF Fq K ^ m * (aRF Fq K ^ (w - m) *
                algebraMap (Polynomial K) (RatFunc K) p *
                algebraMap (Polynomial K) (RatFunc K) (q.map (qPowRingHom_Denis_Basic Fq K))) := by ring
      rw [rfFrobD4_poly p, rfFrobD4_poly q] at hd
      have hps : coeffPow (Fintype.card Fq) (p : PowerSeries K) * (q : PowerSeries K) =
          (PowerSeries.X - PowerSeries.C (theta Fq K)) ^ (w - m) * (p : PowerSeries K) *
            coeffPow (Fintype.card Fq) (q : PowerSeries K) := by
        have hpoly : p.map (qPowRingHom_Denis_Basic Fq K) * q =
            (Polynomial.X - Polynomial.C (theta Fq K)) ^ (w - m) * p * q.map (qPowRingHom_Denis_Basic Fq K) := by
          apply IsFractionRing.injective (Polynomial K) (RatFunc K)
          simpa [aRF, map_mul, map_pow] using hd
        simpa [coeffPow_coe_polynomial, Polynomial.coe_mul, Polynomial.coe_pow,
          Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] using
          congr_arg (fun P : Polynomial K => (P : PowerSeries K)) hpoly
      have h0 := weights_eq_zero p q hp_ne hq_ne (w - m) hps
      omega
    · have hgt : w ≤ m := le_of_not_ge hle
      have hd : (q.map (qPowRingHom_Denis_Basic Fq K) : PowerSeries K) |> fun _ =>
          coeffPow (Fintype.card Fq) (q : PowerSeries K) * (p : PowerSeries K) =
        (PowerSeries.X - PowerSeries.C (theta Fq K)) ^ (m - w) * (q : PowerSeries K) *
          coeffPow (Fintype.card Fq) (p : PowerSeries K) := by
        have hpoly : q.map (qPowRingHom_Denis_Basic Fq K) * p =
            (Polynomial.X - Polynomial.C (theta Fq K)) ^ (m - w) * q * p.map (qPowRingHom_Denis_Basic Fq K) := by
          apply IsFractionRing.injective (Polynomial K) (RatFunc K)
          apply mul_left_cancel₀ (pow_ne_zero w ha_ne)
          have h2 : aRF Fq K ^ w * (aRF Fq K ^ (m - w) *
              algebraMap (Polynomial K) (RatFunc K) q *
              algebraMap (Polynomial K) (RatFunc K) (p.map (qPowRingHom_Denis_Basic Fq K))) =
            aRF Fq K ^ w * (algebraMap (Polynomial K) (RatFunc K) (q.map (qPowRingHom_Denis_Basic Fq K)) *
              algebraMap (Polynomial K) (RatFunc K) p) := by
            calc aRF Fq K ^ w * (aRF Fq K ^ (m - w) *
                    algebraMap (Polynomial K) (RatFunc K) q *
                    algebraMap (Polynomial K) (RatFunc K) (p.map (qPowRingHom_Denis_Basic Fq K)))
                = (aRF Fq K ^ w * aRF Fq K ^ (m - w)) *
                    (algebraMap (Polynomial K) (RatFunc K) (p.map (qPowRingHom_Denis_Basic Fq K)) *
                      algebraMap (Polynomial K) (RatFunc K) q) := by ring
              _ = aRF Fq K ^ m *
                    (algebraMap (Polynomial K) (RatFunc K) (p.map (qPowRingHom_Denis_Basic Fq K)) *
                      algebraMap (Polynomial K) (RatFunc K) q) := by
                  rw [← pow_add, Nat.add_sub_of_le hgt]
              _ = aRF Fq K ^ w *
                    (algebraMap (Polynomial K) (RatFunc K) p *
                      algebraMap (Polynomial K) (RatFunc K) (q.map (qPowRingHom_Denis_Basic Fq K))) := hcross
              _ = aRF Fq K ^ w *
                    (algebraMap (Polynomial K) (RatFunc K) (q.map (qPowRingHom_Denis_Basic Fq K)) *
                      algebraMap (Polynomial K) (RatFunc K) p) := by ring
          simpa [aRF, map_mul, map_pow] using h2.symm
        simpa [coeffPow_coe_polynomial, Polynomial.coe_mul, Polynomial.coe_pow,
          Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] using
          congr_arg (fun P : Polynomial K => (P : PowerSeries K)) hpoly
      have h0 := weights_eq_zero q p hq_ne hp_ne (m - w) hd
      omega
  refine ⟨hm_eq, ?_⟩
  subst hm_eq
  exact mul_left_cancel₀ (pow_ne_zero m aRF_ne_zero) h

/-- D4 helper: an element `x ∈ K` with `x^q = x` lies in `𝔽_q`. -/
private lemma exists_fq_of_pow_q {x : K} (hx : x ^ Fintype.card Fq = x) :
    ∃ a : Fq, (algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) a) = x := by
  classical
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  let S : Finset K := Finset.univ.image emb
  have hcard : S.card = Fintype.card Fq := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
  let P : Polynomial K := Polynomial.X ^ Fintype.card Fq - Polynomial.X
  have hP_ne : P ≠ 0 := fun h0 => by
    have h1 := congr_arg (fun Q : Polynomial K => Q.coeff 1) h0
    have hq_ne1 : Fintype.card Fq ≠ 1 := by have := Fintype.one_lt_card (α := Fq); omega
    simp [P, Polynomial.coeff_X_pow, hq_ne1.symm] at h1
  have hS_sub : (S : Set K) ⊆ P.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, S] at hy
    obtain ⟨a, rfl⟩ := hy
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, P, sub_eq_zero, ← map_pow, FiniteField.pow_card]
  have hS_eq : S = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hS_sub
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ Fintype.card Fq :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
            (by simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := Fq))))
      _ = S.card := hcard.symm
  have hx_mem : x ∈ S := by
    rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hx]
  simpa [S, emb] using hx_mem

/-- D4 helper: `𝔽_q(t) → K(t)` (mapping `𝔽_q` into `K` and `t ↦ t`). -/
noncomputable def constToRF (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] : RatFunc Fq →+* RatFunc K :=
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  RatFunc.mapRingHom (Polynomial.mapRingHom emb) (fun x hx =>
    mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff emb.injective).mpr (nonZeroDivisors.ne_zero hx)))

/-- D4 helper: `constToRF` sends a polynomial `Q ∈ Fq[t]` to `Q.map emb ∈ K(t)`. -/
private lemma constToRF_poly (Q : Polynomial Fq) :
    constToRF Fq K (algebraMap (Polynomial Fq) (RatFunc Fq) Q) =
      algebraMap (Polynomial K) (RatFunc K)
        (Q.map ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))) := by
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  have hφ : nonZeroDivisors (Polynomial Fq) ≤
      Submonoid.comap (Polynomial.mapRingHom emb) (nonZeroDivisors (Polynomial K)) :=
    fun x hx => mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff emb.injective).mpr (nonZeroDivisors.ne_zero hx))
  change RatFunc.map (Polynomial.mapRingHom emb) hφ
    (algebraMap (Polynomial Fq) (RatFunc Fq) Q) = _
  rw [rf_alg_eq_mk_Denis_Basic, RatFunc.map_apply_ofFractionRing_mk]
  exact (congr_arg (fun d => RatFunc.ofFractionRing (Localization.mk (Q.map emb) d))
    (show (⟨Polynomial.mapRingHom emb ↑(1 : nonZeroDivisors (Polynomial Fq)),
        hφ (1 : nonZeroDivisors (Polynomial Fq)).2⟩ : nonZeroDivisors (Polynomial K)) = 1 from
      Subtype.ext (by simp))).trans (rf_alg_eq_mk_Denis_Basic _).symm

/-- D4 helper: a polynomial `P ∈ K[t]` fixed by `qPowRingHom_Denis_Basic` lifts to `𝔽_q[t]`. -/
private lemma lift_poly_fq (P : Polynomial K) (hP : ∀ m, P.coeff m ^ Fintype.card Fq = P.coeff m) :
    ∃ P₀ : Polynomial Fq,
      P₀.map ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))) = P := by
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  let P₀ : Polynomial Fq := ∑ m ∈ P.support, Polynomial.monomial m (exists_fq_of_pow_q (hP m)).choose
  refine ⟨P₀, ?_⟩
  ext m
  rw [Polynomial.coeff_map,
    show P₀.coeff m = ∑ k ∈ P.support,
        (Polynomial.monomial k (exists_fq_of_pow_q (hP k)).choose).coeff m
      from map_sum (Polynomial.lcoeff Fq m) _ _,
    map_sum]
  rw [Finset.sum_congr rfl (g := fun k => if k = m then P.coeff k else 0) (fun k _ => by
    rw [show (Polynomial.monomial k (exists_fq_of_pow_q (hP k)).choose).coeff m =
        if k = m then (exists_fq_of_pow_q (hP k)).choose else 0 by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]]
    split_ifs with hkm
    · exact (exists_fq_of_pow_q (hP k)).choose_spec
    · exact map_zero emb), Finset.sum_ite_eq']
  by_cases hm : m ∈ P.support
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact (Polynomial.notMem_support_iff.mp hm).symm

/-- D4 helper: every `σ`-fixed element of `K(t)` lies in `constToRF.range`. -/
private lemma rf_fixed_mem_const {r : RatFunc K} (hr : rfFrobD4 Fq K r = r) :
    r ∈ (constToRF Fq K).range := by
  classical
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
  have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
  let g := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := fun h0 => hq_ne (by
    have hdvd := EuclideanDomain.gcd_dvd_right p q
    change g ∣ q at hdvd; rw [h0, zero_dvd_iff] at hdvd; exact hdvd)
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hq₁_ne : q₁ ≠ 0 := fun h0 => hq_ne (by rw [hq₁, h0, mul_zero])
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hg_ne
    rw [mul_one, show g * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁) =
        EuclideanDomain.gcdA p q * (g * p₁) + EuclideanDomain.gcdB p q * (g * q₁) by ring,
      ← hp₁, ← hq₁, show g = EuclideanDomain.gcd p q from rfl,
      EuclideanDomain.gcd_eq_gcd_ab p q]
    ring
  let lc := q₁.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne
  let P₀ : Polynomial K := Polynomial.C lc⁻¹ * p₁
  let R₀ : Polynomial K := Polynomial.C lc⁻¹ * q₁
  have hR₀_monic : R₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hR₀_ne : R₀ ≠ 0 := hR₀_monic.ne_zero
  have hcop₀ : IsCoprime P₀ R₀ := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨Polynomial.C lc * u, Polynomial.C lc * v, by
      simp only [P₀, R₀]
      calc Polynomial.C lc * u * (Polynomial.C lc⁻¹ * p₁) +
              Polynomial.C lc * v * (Polynomial.C lc⁻¹ * q₁)
          = (Polynomial.C lc * Polynomial.C lc⁻¹) * (u * p₁ + v * q₁) := by ring
        _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, huv, mul_one]⟩
  have hreq : algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q =
      algebraMap (Polynomial K) (RatFunc K) P₀ / algebraMap (Polynomial K) (RatFunc K) R₀ := by
    have hg_rf : algebraMap (Polynomial K) (RatFunc K) g ≠ 0 :=
      fun h0 => hg_ne (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact h0))
    have hlc_rf : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C lc⁻¹) ≠ 0 :=
      fun h0 => (inv_ne_zero hlc_ne) (Polynomial.C_injective
        (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h0)))
    have hpq : algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q =
        algebraMap (Polynomial K) (RatFunc K) p₁ / algebraMap (Polynomial K) (RatFunc K) q₁ := by
      have hp' : p = g * p₁ := hp₁
      have hq' : q = g * q₁ := hq₁
      rw [hp', hq', map_mul, map_mul, mul_div_mul_left _ _ hg_rf]
    rw [hpq, show P₀ = Polynomial.C lc⁻¹ * p₁ from rfl, show R₀ = Polynomial.C lc⁻¹ * q₁ from rfl,
      map_mul, map_mul, mul_div_mul_left _ _ hlc_rf]
  rw [hreq] at hr ⊢
  have hR₀_rf : algebraMap (Polynomial K) (RatFunc K) R₀ ≠ 0 :=
    fun h0 => hR₀_ne (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact h0))
  have hσR₀_rf : algebraMap (Polynomial K) (RatFunc K) (R₀.map (qPowRingHom_Denis_Basic Fq K)) ≠ 0 := by
    rw [← rfFrobD4_poly]
    intro h0
    exact hR₀_rf ((rfFrobD4 Fq K).injective (by rw [map_zero]; exact h0))
  have hcross : P₀.map (qPowRingHom_Denis_Basic Fq K) * R₀ = P₀ * R₀.map (qPowRingHom_Denis_Basic Fq K) := by
    have hmul_eq : algebraMap (Polynomial K) (RatFunc K) (P₀.map (qPowRingHom_Denis_Basic Fq K)) *
        algebraMap (Polynomial K) (RatFunc K) R₀ =
        algebraMap (Polynomial K) (RatFunc K) P₀ *
          algebraMap (Polynomial K) (RatFunc K) (R₀.map (qPowRingHom_Denis_Basic Fq K)) := by
      have hσR_ne : rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) R₀) ≠ 0 := by
        rw [rfFrobD4_poly]; exact hσR₀_rf
      rw [map_div₀, div_eq_div_iff hσR_ne hR₀_rf] at hr
      rw [rfFrobD4_poly (Fq := Fq) P₀, rfFrobD4_poly (Fq := Fq) R₀] at hr
      exact hr
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    simpa only [map_mul, R₀] using hmul_eq
  have hRdvd : R₀ ∣ R₀.map (qPowRingHom_Denis_Basic Fq K) :=
    hcop₀.symm.dvd_of_dvd_mul_left ⟨P₀.map (qPowRingHom_Denis_Basic Fq K), by rw [← hcross, mul_comm]⟩
  have hR_eq : R₀.map (qPowRingHom_Denis_Basic Fq K) = R₀ := by
    have hσ_monic : (R₀.map (qPowRingHom_Denis_Basic Fq K)).Monic := hR₀_monic.map _
    obtain ⟨c, hc⟩ := hRdvd
    have hc_ne : c ≠ 0 := fun h0 => hσ_monic.ne_zero (by rw [hc, h0, mul_zero])
    have hdeg : c.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hc
      rw [Polynomial.natDegree_map_eq_of_injective (qPowRingHom_Denis_Basic Fq K).injective,
        Polynomial.natDegree_mul hR₀_ne hc_ne] at this
      omega
    have hc_C : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hlc_c : c.coeff 0 = 1 := by
      have := congr_arg Polynomial.leadingCoeff hc
      rw [hσ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hR₀_monic.leadingCoeff,
        one_mul, hc_C, Polynomial.leadingCoeff_C] at this
      exact this.symm
    rw [hc, hc_C, hlc_c, map_one, mul_one]
  have hP_eq : P₀.map (qPowRingHom_Denis_Basic Fq K) = P₀ := by
    rw [hR_eq] at hcross
    exact mul_right_cancel₀ hR₀_ne hcross
  obtain ⟨pF, hpF⟩ := lift_poly_fq P₀ (fun m => by
    have := congr_arg (fun Q : Polynomial K => Q.coeff m) hP_eq
    simpa [Polynomial.coeff_map, qPowRingHom_Denis_Basic] using this)
  obtain ⟨rF, hrF⟩ := lift_poly_fq R₀ (fun m => by
    have := congr_arg (fun Q : Polynomial K => Q.coeff m) hR_eq
    simpa [Polynomial.coeff_map, qPowRingHom_Denis_Basic] using this)
  refine ⟨algebraMap (Polynomial Fq) (RatFunc Fq) pF / algebraMap (Polynomial Fq) (RatFunc Fq) rF, ?_⟩
  rw [map_div₀, constToRF_poly, constToRF_poly, hpF, hrF]

/-- D4 helper: `σ` on `K(t)` preserves `constToRF.range` (fixes every element of `𝔽_q(t)`). -/
private lemma rfFrobD4_constToRF (c : RatFunc Fq) :
    rfFrobD4 Fq K (constToRF Fq K c) = constToRF Fq K c := by
  have h : (rfFrobD4 Fq K).toRingHom.comp (constToRF Fq K) = constToRF Fq K := by
    apply IsFractionRing.ringHom_ext (A := Polynomial Fq)
    intro Q
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      constToRF_poly, rfFrobD4_poly]
    congr 1
    ext m
    simp only [Polynomial.coeff_map, qPowRingHom_Denis_Basic, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, RingHom.comp_apply, ← map_pow, FiniteField.pow_card]
  exact DFunLike.congr_fun h c

/-- D4 helper: `p`-adic expansion of polynomials over a field of characteristic `p`
with surjective `p`-th power map. -/
private lemma poly_p_expansion (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (hroot : ∀ a : L, ∃ z : L, z ^ p = a) (P : Polynomial L) :
    ∃ Pl : Fin p → Polynomial L,
      P = ∑ l : Fin p, Polynomial.X ^ l.1 * (Pl l) ^ p := by
  classical
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  let Pl : Fin p → Polynomial L := fun l =>
    ∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j (hroot (P.coeff (l.1 + p * j))).choose
  refine ⟨Pl, ?_⟩
  have hpow_sum : ∀ l : Fin p, (Pl l) ^ p =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial (p * j) (P.coeff (l.1 + p * j)) := fun l => by
    have h1 : (Pl l) ^ p = ∑ j ∈ Finset.range (P.natDegree + 1),
        (Polynomial.monomial j (hroot (P.coeff (l.1 + p * j))).choose) ^ p := by
      dsimp only [Pl]
      exact sum_pow_char p _ _
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.monomial_pow, (hroot _).choose_spec, mul_comm j p]
  ext m
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ l : Fin p, (Polynomial.X ^ l.1 * (Pl l) ^ p).coeff m =
      if m % p = l.1 then P.coeff m else 0 := fun l => by
    rw [hpow_sum l, Finset.mul_sum]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hmod : m % p = l.1
    · simp only [hmod, ↓reduceIte]
      have hlt : m / p < P.natDegree + 1 ∨ P.coeff m = 0 := by
        by_cases hm : m ≤ P.natDegree
        · left
          have : m / p ≤ m := Nat.div_le_self m p
          omega
        · right; exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hm)
      rcases hlt with hmem | h0
      · rw [Finset.sum_eq_single (m / p)]
        · rw [Polynomial.coeff_X_pow_mul']
          have hle : l.1 ≤ m := by rw [← hmod]; exact Nat.mod_le m p
          rw [if_pos hle, Polynomial.coeff_monomial, Finsupp.single_apply,
            show p * (m / p) = m - l.1 by
              have := Nat.div_add_mod m p; omega,
            if_pos rfl, show l.1 + (m - l.1) = m by omega]
        · intro j _ hj
          rw [Polynomial.coeff_X_pow_mul']
          have hle : l.1 ≤ m := by rw [← hmod]; exact Nat.mod_le m p
          rw [if_pos hle, Polynomial.coeff_monomial, Finsupp.single_apply]
          have hne : p * j ≠ m - l.1 := fun heq => hj (by
            have := Nat.div_add_mod m p
            have h2 : p * j = p * (m / p) := by omega
            exact Nat.eq_of_mul_eq_mul_left hp_pos h2)
          simp [hne]
        · intro hnm; exact absurd (Finset.mem_range.mpr hmem) hnm
      · rw [h0]
        refine Finset.sum_eq_zero (f := fun j => (Polynomial.X ^ l.1 *
            Polynomial.monomial (p * j) (P.coeff (l.1 + p * j))).coeff m) fun j _ => ?_
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs with heq
          · rw [show l.1 + p * j = m by omega, h0]
          · rfl
        · rfl
    · simp only [hmod, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        have hne : p * j ≠ m - l.1 := fun heq => hmod (by
          have h1 : m = l.1 + p * j := by omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2])
        simp [hne]
      · rfl
  rw [Finset.sum_congr rfl fun l _ => hterm l]
  have hl0 : (⟨m % p, Nat.mod_lt m hp_pos⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨m % p, Nat.mod_lt m hp_pos⟩]
  · simp
  · intro l _ hl
    have : m % p ≠ l.1 := fun heq => hl (Fin.ext heq.symm)
    simp [this]
  · intro hnm; exact absurd hl0 hnm

/-- D4 helper: `p`-adic expansion in `RatFunc L`. -/
private lemma ratFunc_p_expansion (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (hroot : ∀ a : L, ∃ z : L, z ^ p = a) (x : RatFunc L) :
    ∃ xl : Fin p → RatFunc L,
      x = ∑ l : Fin p,
        algebraMap (Polynomial L) (RatFunc L) (Polynomial.X ^ l.1) * (xl l) ^ p := by
  classical
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial L) x
  have hden_rf : algebraMap (Polynomial L) (RatFunc L) den ≠ 0 :=
    fun h0 => nonZeroDivisors.ne_zero hden
      (IsFractionRing.injective (Polynomial L) (RatFunc L) (by rw [map_zero]; exact h0))
  obtain ⟨Pl, hPl⟩ := poly_p_expansion p hroot (num * den ^ (p - 1))
  refine ⟨fun l => algebraMap (Polynomial L) (RatFunc L) (Pl l) /
    algebraMap (Polynomial L) (RatFunc L) den, ?_⟩
  have hrew : algebraMap (Polynomial L) (RatFunc L) num / algebraMap (Polynomial L) (RatFunc L) den =
      algebraMap (Polynomial L) (RatFunc L) (num * den ^ (p - 1)) /
        (algebraMap (Polynomial L) (RatFunc L) den) ^ p := by
    rw [map_mul, map_pow]
    have hpow : (algebraMap (Polynomial L) (RatFunc L) den) ^ p =
        algebraMap (Polynomial L) (RatFunc L) den *
          (algebraMap (Polynomial L) (RatFunc L) den) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    rw [hpow]
    field_simp [hden_rf]
  rw [hrew, hPl, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_pow, div_pow, mul_div_assoc, map_pow]

/-- D4 helper: `p`-adic expansion in `K(t)`. -/
private lemma rf_p_expansion (x : RatFunc K) :
    let p := ringChar Fq
    ∃ xl : Fin p → RatFunc K,
      x = ∑ l : Fin p,
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ l.1) * (xl l) ^ p := by
  classical
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  set p := ringChar Fq
  have hch : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) p).mp inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) p).mp hch
  have hroot : ∀ y : K, ∃ z : K, z ^ p = y := fun y => by
    haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
    have hdeg : (Polynomial.X ^ p - Polynomial.C y).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (Fact.out : Nat.Prime p).pos]
      exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨z, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    exact hz
  exact ratFunc_p_expansion p hroot x

/-- D4 helper: uniqueness of `p`-adic expansion in `K(t)`. -/
private lemma rf_p_expansion_unique {xl : Fin (ringChar Fq) → RatFunc K}
    (h : ∑ l : Fin (ringChar Fq),
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ l.1) * (xl l) ^ ringChar Fq = 0) :
    ∀ l, xl l = 0 := by
  classical
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  let p := ringChar Fq
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hch : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) p).mp inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) p).mp hch
  let num : Fin p → Polynomial K := fun l => (IsFractionRing.div_surjective (A := Polynomial K) (xl l)).choose
  let den : Fin p → Polynomial K := fun l =>
    (IsFractionRing.div_surjective (A := Polynomial K) (xl l)).choose_spec.choose
  have hden_ne : ∀ l, den l ≠ 0 := fun l =>
    nonZeroDivisors.ne_zero (IsFractionRing.div_surjective (A := Polynomial K) (xl l)).choose_spec.choose_spec.1
  have hxl_eq : ∀ l, xl l = algebraMap (Polynomial K) (RatFunc K) (num l) /
      algebraMap (Polynomial K) (RatFunc K) (den l) := fun l =>
    (IsFractionRing.div_surjective (A := Polynomial K) (xl l)).choose_spec.choose_spec.2.symm
  let D : Polynomial K := ∏ l : Fin p, den l
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hden_ne l
  let prod : Fin p → Polynomial K := fun l => ∏ j ∈ Finset.univ.erase l, den j
  have hprod_ne : ∀ l, prod l ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let Ql : Fin p → Polynomial K := fun l => num l * prod l
  have hden_rf : ∀ l, algebraMap (Polynomial K) (RatFunc K) (den l) ≠ 0 := fun l h0 =>
    hden_ne l (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact h0))
  have hQD : ∀ l, algebraMap (Polynomial K) (RatFunc K) (Ql l) =
      xl l * algebraMap (Polynomial K) (RatFunc K) D := fun l => by
    have hD_split : D = den l * prod l :=
      (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ l)).symm
    rw [show Ql l = num l * prod l from rfl, map_mul, hxl_eq l, hD_split, map_mul]
    field_simp [hden_rf l]
  have hpoly0 : ∑ l : Fin p, Polynomial.X ^ l.1 * (Ql l) ^ p = 0 := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    rw [map_zero, map_sum]
    have hmul := congr_arg (fun z : RatFunc K => z * (algebraMap (Polynomial K) (RatFunc K) D) ^ p) h
    rw [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_pow]
    rw [hQD l]
    simp only [mul_pow]
    ring
  have hQl0 : ∀ l, Ql l = 0 := fun l => by
    ext j
    have hcoeff := congr_arg (fun P : Polynomial K => P.coeff (l.1 + p * j)) hpoly0
    rw [Polynomial.coeff_zero] at hcoeff
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hcoeff
    have hsum_single : ∑ k : Fin p, (Polynomial.X ^ k.1 * (Ql k) ^ p).coeff (l.1 + p * j) =
        ((Ql l) ^ p).coeff (p * j) := by
      rw [Finset.sum_eq_single l]
      · rw [Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      · intro k _ hk
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · have hQpow : (Ql k) ^ p =
              ∑ r ∈ (Ql k).support, Polynomial.monomial (p * r) ((Ql k).coeff r ^ p) := by
            conv_lhs => rw [(Ql k).as_sum_support_C_mul_X_pow]
            rw [sum_pow_char p (Ql k).support]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm r p, Polynomial.C_mul_X_pow_eq_monomial]
          rw [hQpow]
          simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          have hne : p * r ≠ l.1 + p * j - k.1 := fun heq => hk (Fin.ext (by
            have h1 : k.1 + p * r = l.1 + p * j := by omega
            have hmod := congr_arg (· % p) h1
            simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt l.2] at hmod
            exact hmod))
          simp [hne]
        · rfl
      · intro hnm; exact absurd (Finset.mem_univ l) hnm
    rw [hsum_single] at hcoeff
    have hpow_coeff : ((Ql l) ^ p).coeff (p * j) = ((Ql l).coeff j) ^ p := by
      have hQpow : (Ql l) ^ p =
          ∑ r ∈ (Ql l).support, Polynomial.monomial (p * r) ((Ql l).coeff r ^ p) := by
        conv_lhs => rw [(Ql l).as_sum_support_C_mul_X_pow]
        rw [sum_pow_char p (Ql l).support]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm r p, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hQpow]
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hj : j ∈ (Ql l).support
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_pos rfl]
        · intro r _ hr
          rw [Polynomial.coeff_monomial, Finsupp.single_apply,
            if_neg (fun heq => hr (Nat.eq_of_mul_eq_mul_left hp_pos heq))]
        · intro hnm; exact absurd hj hnm
      · have h0 := Polynomial.notMem_support_iff.mp hj
        rw [h0, zero_pow hp_pos.ne']
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        exact if_neg (fun heq => by
          have hrj : r = j := Nat.eq_of_mul_eq_mul_left hp_pos heq
          exact hj (hrj ▸ hr))
    rw [hpow_coeff] at hcoeff
    exact eq_zero_of_pow_eq_zero hcoeff
  intro l
  rw [hxl_eq l]
  have hnum0 : num l = 0 := (mul_eq_zero.mp (hQl0 l)).resolve_right (hprod_ne l)
  simp [hnum0]

/-- D4 helper: peel off `v` powers of `p` from `∑ c_i b_i^{p^v} = σ(g) - a^{p^v} g`. -/
private lemma peel_p_pow {n : ℕ} (b : Fin n → RatFunc K) :
    ∀ (v : ℕ) (c : Fin n → RatFunc Fq) (g : RatFunc K),
      (∃ i, c i ≠ 0) →
      ∑ i : Fin n, constToRF Fq K (c i) *
        (b i) ^ (ringChar Fq ^ v) =
        rfFrobD4 Fq K g - (aRF Fq K) ^ (ringChar Fq ^ v) * g →
      ∃ (c' : Fin n → RatFunc Fq) (g' : RatFunc K),
        (∃ i, c' i ≠ 0) ∧
        ∑ i : Fin n, constToRF Fq K (c' i) *
          b i =
          rfFrobD4 Fq K g' - aRF Fq K * g' := by
  intro v
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  set p := ringChar Fq
  have hch : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) p).mp inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) p).mp hch
  haveI : CharP (RatFunc K) p :=
    (RingHom.charP_iff_charP (algebraMap K (RatFunc K)) p).mp inferInstance
  induction v with
  | zero =>
    intro c g hc heq
    exact ⟨c, g, hc, by simpa using heq⟩
  | succ v ih =>
    intro c g ⟨i₀, hi₀⟩ heq
    obtain ⟨gl, hgl⟩ := rf_p_expansion (Fq := Fq) g
    have hcl : ∀ i : Fin n, ∃ cl : Fin p → RatFunc Fq,
        c i = ∑ l : Fin p,
          algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ l.1) * (cl l) ^ p := by
      intro i
      have hfq_surj : ∀ a : Fq, ∃ z : Fq, z ^ p = a := fun a => by
        have hinj : Function.Injective (frobenius Fq p) := (frobenius Fq p).injective
        exact (Finite.injective_iff_surjective.mp hinj) a
      exact ratFunc_p_expansion p hfq_surj (c i)
    let cl : Fin n → Fin p → RatFunc Fq := fun i => (hcl i).choose
    have hcl_eq : ∀ i, c i = ∑ l : Fin p,
        algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ l.1) * (cl i l) ^ p :=
      fun i => (hcl i).choose_spec
    have hsome : ∃ l : Fin p, ∃ i : Fin n, cl i l ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hi₀
      rw [hcl_eq i₀]
      exact Finset.sum_eq_zero fun l _ => by
        rw [hnone l i₀, zero_pow (Fact.out : Nat.Prime p).ne_zero, mul_zero]
    obtain ⟨l₀, i₁, hi₁⟩ := hsome
    have hdiff0 : ∑ l : Fin p,
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ l.1) *
          (∑ i : Fin n, constToRF Fq K (cl i l) *
            (b i) ^ (p ^ v) -
            (rfFrobD4 Fq K (gl l) - (aRF Fq K) ^ (p ^ v) * gl l)) ^ p = 0 := by
      have hLHS : ∑ i : Fin n, constToRF Fq K (c i) *
            (b i) ^ (p ^ (v + 1)) =
          ∑ l : Fin p, algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ l.1) *
            (∑ i : Fin n, constToRF Fq K (cl i l) *
              (b i) ^ (p ^ v)) ^ p := by
        simp_rw [hcl_eq, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [show (∑ i : Fin n, constToRF Fq K (cl i l) *
            (b i) ^ (p ^ v)) ^ p =
          ∑ i : Fin n, (constToRF Fq K (cl i l) *
            (b i) ^ (p ^ v)) ^ p from
          sum_pow_char p Finset.univ _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_mul, map_pow]
        have hX : constToRF Fq K (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) =
            algebraMap (Polynomial K) (RatFunc K) Polynomial.X := by
          rw [constToRF_poly]
          simp
        rw [hX]
        ring
      have hRHS : rfFrobD4 Fq K g - (aRF Fq K) ^ (p ^ (v + 1)) * g =
          ∑ l : Fin p, algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ l.1) *
            (rfFrobD4 Fq K (gl l) - (aRF Fq K) ^ (p ^ v) * gl l) ^ p := by
        rw [hgl, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hσX : rfFrobD4 Fq K (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) =
            algebraMap (Polynomial K) (RatFunc K) Polynomial.X := by
          rw [rfFrobD4_poly]; simp
        simp only [map_mul, map_pow]
        rw [hσX, sub_pow_char, mul_pow, ← pow_mul]
        rw [pow_succ p v]
        ring
      have := sub_eq_zero.mpr (hLHS.symm.trans (heq.trans hRHS))
      rw [← Finset.sum_sub_distrib] at this
      convert this using 2 with l _
      rw [sub_pow_char, mul_sub]
    have hcomp := rf_p_expansion_unique (Fq := Fq) hdiff0 l₀
    exact ih (fun i => cl i l₀) (gl l₀) ⟨i₁, hi₁⟩ (sub_eq_zero.mp hcomp)

/-- D4 helper: `X * fSeries v - fSeries (θ * v) = - C (expVal v)`. -/
private lemma carlitz_fSeries_X_mul (v : K) :
    PowerSeries.X * (carlitzData (Fq := Fq) (K := K)).fSeries v -
      (carlitzData (Fq := Fq) (K := K)).fSeries (theta Fq K * v) =
      -PowerSeries.C ((carlitzData (Fq := Fq) (K := K)).expVal v) := by
  have hθ_ne : theta Fq K ≠ 0 := by
    intro h0
    have hnorm := CinfField.norm_theta (Fq := Fq) (K := K)
    rw [h0, norm_zero] at hnorm
    have hpos : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos (α := Fq)
    linarith
  ext b
  cases b with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_zero_X_mul, map_neg, PowerSeries.coeff_zero_C,
      zero_sub, neg_inj, DrinfeldData.fSeries, PowerSeries.coeff_mk, DrinfeldData.expVal,
      addConst, DrinfeldData.funCoeff]
    congr 1; funext m
    rw [zero_add, one_mul, mul_pow, inv_pow]
    have hθp : theta Fq K ^ (carlitzData (Fq := Fq) (K := K)).Q0 ^ m ≠ 0 := pow_ne_zero _ hθ_ne
    field_simp [hθp]
  | succ b =>
    simp only [map_sub, PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_C,
      Nat.succ_ne_zero, ↓reduceIte, neg_zero, sub_eq_zero,
      DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst, DrinfeldData.funCoeff]
    congr 1; funext m
    rw [mul_pow, show (b + 1 + 1) * (carlitzData (Fq := Fq) (K := K)).Q0 ^ m =
        (b + 1) * (carlitzData (Fq := Fq) (K := K)).Q0 ^ m +
          (carlitzData (Fq := Fq) (K := K)).Q0 ^ m by ring,
      pow_add]
    have hθp : theta Fq K ^ (carlitzData (Fq := Fq) (K := K)).Q0 ^ m ≠ 0 := pow_ne_zero _ hθ_ne
    field_simp [hθp]
    rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hθ_ne, one_pow, mul_one]

/-- D4 helper: `fSeries` is `𝔽_q`-linear (uses `summable_addConst_of_growth` from E2a). -/
private lemma carlitz_fSeries_add (v₁ v₂ : K) :
    (carlitzData (Fq := Fq) (K := K)).fSeries (v₁ + v₂) =
      (carlitzData (Fq := Fq) (K := K)).fSeries v₁ +
        (carlitzData (Fq := Fq) (K := K)).fSeries v₂ := by
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  ext b
  simp only [map_add, DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst]
  obtain ⟨C, hC⟩ := (carlitzData (Fq := Fq) (K := K)).exists_growth_funCoeff b
  have hQ2 : 2 ≤ (carlitzData (Fq := Fq) (K := K)).Q0 := by
    simp [DrinfeldData.Q0, carlitzData]; exact Fintype.one_lt_card
  have hs₁ := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := K) hQ2
    (carlitzData (Fq := Fq) (K := K)).r_pos hC v₁
  have hs₂ := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := K) hQ2
    (carlitzData (Fq := Fq) (K := K)).r_pos hC v₂
  rw [← hs₁.tsum_add hs₂]
  congr 1; funext m
  have hQ0 : (carlitzData (Fq := Fq) (K := K)).Q0 = ringChar Fq ^ k.1 := by
    change Fintype.card Fq ^ 1 = ringChar Fq ^ k.1
    rw [pow_one, hk]
    rfl
  rw [show (v₁ + v₂) ^ (carlitzData (Fq := Fq) (K := K)).Q0 ^ m =
      v₁ ^ (carlitzData (Fq := Fq) (K := K)).Q0 ^ m +
        v₂ ^ (carlitzData (Fq := Fq) (K := K)).Q0 ^ m by
    rw [hQ0, ← pow_mul, add_pow_char_pow], mul_add]

/-- D4 helper: `fSeries (a • v) = C a * fSeries v` for `a ∈ Fq`. -/
private lemma carlitz_fSeries_fq_mul (a : Fq) (v : K) :
    (carlitzData (Fq := Fq) (K := K)).fSeries
        ((algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) a) * v) =
      PowerSeries.C ((algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) a)) *
        (carlitzData (Fq := Fq) (K := K)).fSeries v := by
  ext b
  simp only [PowerSeries.coeff_C_mul, DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst]
  rw [← tsum_mul_left]
  congr 1; funext m
  have ha_pow : ((algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) a)) ^
      ((carlitzData (Fq := Fq) (K := K)).Q0 ^ m) =
      (algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) a) := by
    have hQ0 : (carlitzData (Fq := Fq) (K := K)).Q0 = Fintype.card Fq := by
      simp [DrinfeldData.Q0, carlitzData]
    rw [hQ0]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, ← map_pow, ← map_pow, FiniteField.pow_card]
  rw [mul_pow, ha_pow]; ring

/-- D4 helper: for any `c : Polynomial Fq` and `v : K`,
`c.map emb * fSeries v - fSeries (c.eval θ * v)` is a polynomial. -/
private lemma carlitz_fSeries_poly_sub (c : Polynomial Fq) (v : K) :
    ∃ P : Polynomial K,
      ((c.map ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))) : PowerSeries K) *
        (carlitzData (Fq := Fq) (K := K)).fSeries v -
        (carlitzData (Fq := Fq) (K := K)).fSeries
          ((c.map ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq)))).eval
            (theta Fq K) * v)) = (P : PowerSeries K) := by
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  induction c using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨Pp + Pq, ?_⟩
    rw [Polynomial.map_add, Polynomial.eval_add, add_mul, carlitz_fSeries_add,
      Polynomial.coe_add, add_mul, Polynomial.coe_add, ← hPp, ← hPq]
    ring
  | monomial k a =>
    have hpow : ∀ (m : ℕ) (w : K),
        ∃ P : Polynomial K,
          (PowerSeries.X ^ m : PowerSeries K) * (carlitzData (Fq := Fq) (K := K)).fSeries w -
            (carlitzData (Fq := Fq) (K := K)).fSeries (theta Fq K ^ m * w) =
            (P : PowerSeries K) := fun m => by
      induction m with
      | zero => intro w; exact ⟨0, by simp⟩
      | succ m ih =>
        intro w
        obtain ⟨Pm, hPm⟩ := ih (theta Fq K * w)
        refine ⟨-Polynomial.X ^ m * Polynomial.C ((carlitzData (Fq := Fq) (K := K)).expVal w) + Pm, ?_⟩
        rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_pow,
          Polynomial.coe_X, Polynomial.coe_C, ← hPm,
          show theta Fq K ^ (m + 1) * w = theta Fq K ^ m * (theta Fq K * w) by ring]
        calc PowerSeries.X ^ (m + 1) * (carlitzData (Fq := Fq) (K := K)).fSeries w -
                (carlitzData (Fq := Fq) (K := K)).fSeries (theta Fq K ^ m * (theta Fq K * w))
            = PowerSeries.X ^ m * (PowerSeries.X * (carlitzData (Fq := Fq) (K := K)).fSeries w -
                (carlitzData (Fq := Fq) (K := K)).fSeries (theta Fq K * w)) +
              (PowerSeries.X ^ m * (carlitzData (Fq := Fq) (K := K)).fSeries (theta Fq K * w) -
                (carlitzData (Fq := Fq) (K := K)).fSeries (theta Fq K ^ m * (theta Fq K * w))) := by
              ring
          _ = _ := by rw [carlitz_fSeries_X_mul]; ring
    obtain ⟨Pk, hPk⟩ := hpow k v
    refine ⟨Polynomial.C (emb a) * Pk, ?_⟩
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      show emb a * theta Fq K ^ k * v = emb a * (theta Fq K ^ k * v) by ring,
      show emb a = (algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) a) from rfl,
      carlitz_fSeries_fq_mul a (theta Fq K ^ k * v),
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_mul, Polynomial.coe_C, ← hPk]
    ring

/-- D4 (`prop:zeroth`, `𝓡 = {1}`). If `π, u_1, …, u_n` are linearly independent over `k`
(`π` a nonzero period), then `ω = f_π` and `f_{u_1}, …, f_{u_n}` are algebraically independent
over `K(t)`. -/
private noncomputable def hasseDMv {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ)
    (G : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ γ ∈ G.support,
    if j ≤ γ i then
      MvPolynomial.monomial (γ - Finsupp.single i j) ((Nat.choose (γ i) j : R) * G.coeff γ)
    else 0

private lemma hasseDMv_coeff {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ)
    (G : MvPolynomial (Fin n) R) (δ : Fin n →₀ ℕ) :
    (hasseDMv i j G).coeff δ = (Nat.choose (δ i + j) j : R) * G.coeff (δ + Finsupp.single i j) := by
  rw [hasseDMv, MvPolynomial.coeff_sum]
  have hterm : ∀ γ ∈ G.support,
      (if j ≤ γ i then
        MvPolynomial.monomial (γ - Finsupp.single i j) ((Nat.choose (γ i) j : R) * G.coeff γ)
       else 0).coeff δ =
      if γ = δ + Finsupp.single i j then
        (Nat.choose (δ i + j) j : R) * G.coeff (δ + Finsupp.single i j)
      else 0 := fun γ _ => by
    by_cases hle : j ≤ γ i <;> by_cases heq : γ = δ + Finsupp.single i j
    · subst heq
      rw [if_pos hle, if_pos rfl, MvPolynomial.coeff_monomial]
      have hsub : δ + Finsupp.single i j - Finsupp.single i j = δ := by
        ext k
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [if_pos hsub]
      have hδi : (δ + Finsupp.single i j) i = δ i + j := by simp
      rw [hδi]
    · rw [if_pos hle, MvPolynomial.coeff_monomial]
      have hne : γ - Finsupp.single i j ≠ δ := by
        intro h'
        apply heq
        ext k
        have hk := congr_arg (fun g : Fin n →₀ ℕ => g k) h'
        by_cases hki : k = i
        · subst hki
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at hk ⊢
          omega
        · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hki, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hki, add_zero, tsub_zero] at hk ⊢
          exact hk
      rw [if_neg hne, if_neg heq]
    · subst heq
      exact absurd (by simp) hle
    · rw [if_neg hle, if_neg heq]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hm : δ + Finsupp.single i j ∈ G.support
  · simp [hm]
  · simp [hm, MvPolynomial.notMem_support_iff.mp hm]

private lemma hasseDMv_add {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ)
    (G1 G2 : MvPolynomial (Fin n) R) :
    hasseDMv i j (G1 + G2) = hasseDMv i j G1 + hasseDMv i j G2 := by
  ext δ
  simp [hasseDMv_coeff, mul_add]

private lemma hasseDMv_C_mul {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ)
    (r : R) (G : MvPolynomial (Fin n) R) :
    hasseDMv i j (MvPolynomial.C r * G) = MvPolynomial.C r * hasseDMv i j G := by
  ext δ
  simp [hasseDMv_coeff, MvPolynomial.coeff_C_mul]
  ring

private lemma hasseDMv_monomial {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (k : ℕ)
    (γ : Fin n →₀ ℕ) (c : R) :
    hasseDMv i k (MvPolynomial.monomial γ c) =
      if k ≤ γ i then
        MvPolynomial.monomial (γ - Finsupp.single i k) ((Nat.choose (γ i) k : R) * c)
      else 0 := by
  classical
  by_cases hk : k ≤ γ i
  · rw [if_pos hk]
    ext δ
    rw [hasseDMv_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hδ : δ = γ - Finsupp.single i k
    · subst hδ
      have hsum : (γ - Finsupp.single i k) + Finsupp.single i k = γ := by
        ext j
        by_cases hji : j = i
        · subst hji
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Nat.sub_add_cancel hk]
        · simp [Finsupp.single_apply, hji]
      rw [hsum, if_pos rfl]
      have hdi : (γ - Finsupp.single i k) i = γ i - k := by simp
      rw [hdi, Nat.sub_add_cancel hk]
      simp
    · rw [if_neg (Ne.symm hδ)]
      by_cases hγ : γ = δ + Finsupp.single i k
      · subst hγ
        have hδeq : (δ + Finsupp.single i k) - Finsupp.single i k = δ := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Finsupp.single_apply, hji]
        exact False.elim (hδ hδeq.symm)
      · simp [hγ]
  · rw [if_neg hk]
    ext δ
    rw [hasseDMv_coeff, MvPolynomial.coeff_monomial]
    by_cases hγ : γ = δ + Finsupp.single i k
    · subst hγ
      have hle : k ≤ (δ + Finsupp.single i k) i := by simp
      exact absurd hle hk
    · simp [hγ]

private lemma hasseDMv_monomial_mul {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ)
    (γ δ : Fin n →₀ ℕ) (c d : R) :
    hasseDMv i j (MvPolynomial.monomial γ c * MvPolynomial.monomial δ d) =
      ∑ k ∈ Finset.range (j + 1),
        hasseDMv i k (MvPolynomial.monomial γ c) *
          hasseDMv i (j - k) (MvPolynomial.monomial δ d) := by
  classical
  have hterm : ∀ k ∈ Finset.range (j + 1),
      hasseDMv i k (MvPolynomial.monomial γ c) *
        hasseDMv i (j - k) (MvPolynomial.monomial δ d) =
      MvPolynomial.monomial (γ + δ - Finsupp.single i j)
        ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
         (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d)) := by
    intro k hk
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hasseDMv_monomial, hasseDMv_monomial]
    by_cases h1 : k ≤ γ i <;> by_cases h2 : j - k ≤ δ i
    · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
      have hsubadd : (γ - Finsupp.single i k) + (δ - Finsupp.single i (j - k)) =
          γ + δ - Finsupp.single i j := by
        ext x
        by_cases hxi : x = i
        · subst hxi
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_apply, hxi]
      rw [MvPolynomial.monomial_mul_monomial, hsubadd]
      congr 1
      push_cast
      ring
    · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
      simp [Nat.choose_eq_zero_of_lt (by omega : δ i < j - k)]
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      simp [Nat.choose_eq_zero_of_lt (by omega : γ i < k)]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      simp
  have hmono : (∑ k ∈ Finset.range (j + 1),
      MvPolynomial.monomial (γ + δ - Finsupp.single i j)
        ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
         (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d))) =
      MvPolynomial.monomial (γ + δ - Finsupp.single i j)
        (∑ k ∈ Finset.range (j + 1),
          ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
           (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d))) := by
    ext μ
    simp [MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm, hmono]
  by_cases hj : j ≤ (γ + δ) i
  · rw [MvPolynomial.monomial_mul_monomial, hasseDMv_monomial, if_pos hj]
    congr 1
    have hsum : (∑ k ∈ Finset.range (j + 1),
          ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
           (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d))) =
        (((∑ k ∈ Finset.range (j + 1),
          (if k ≤ γ i then Nat.choose (γ i) k else 0) *
          (if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0)) : ℕ) : R) * (c * d) := by
      push_cast
      rw [Finset.sum_mul]
    rw [hsum]
    have hnat : (∑ k ∈ Finset.range (j + 1),
        (if k ≤ γ i then Nat.choose (γ i) k else 0) *
        (if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0)) =
        Nat.choose ((γ + δ) i) j := by
      have htermn : ∀ k ∈ Finset.range (j + 1),
          (if k ≤ γ i then Nat.choose (γ i) k else 0) *
          (if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) =
          Nat.choose (γ i) k * Nat.choose (δ i) (j - k) := by
        intro k _
        by_cases h1 : k ≤ γ i <;> by_cases h2 : j - k ≤ δ i
        · simp [h1, h2]
        · have hlt : δ i < j - k := by omega
          simp [h1, h2, Nat.choose_eq_zero_of_lt hlt]
        · have hlt : γ i < k := by omega
          simp [h1, h2, Nat.choose_eq_zero_of_lt hlt]
        · have hlt1 : γ i < k := by omega
          have hlt2 : δ i < j - k := by omega
          simp [h1, h2, Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
      rw [Finset.sum_congr rfl htermn]
      have hv := Nat.add_choose_eq (γ i) (δ i) j
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
      simpa using hv.symm
    rw [hnat]
  · rw [MvPolynomial.monomial_mul_monomial, hasseDMv_monomial, if_neg hj]
    have hzero : ∀ k ∈ Finset.range (j + 1),
        ((((if k ≤ γ i then Nat.choose (γ i) k else 0) : ℕ) : R) *
         (((if j - k ≤ δ i then Nat.choose (δ i) (j - k) else 0) : ℕ) : R) * (c * d)) = 0 := by
      intro k hk
      have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h1 : k ≤ γ i <;> by_cases h2 : j - k ≤ δ i
      · exfalso; apply hj
        rw [Finsupp.add_apply]
        omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_eq_zero hzero]
    simp

private lemma hasseDMv_zero {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ) :
    hasseDMv i j (0 : MvPolynomial (Fin n) R) = 0 := by
  ext δ
  simp [hasseDMv_coeff]

private lemma hasseDMv_sum {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    hasseDMv i j (∑ x ∈ s, f x) = ∑ x ∈ s, hasseDMv i j (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasseDMv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hasseDMv_add, ih]

private lemma hasseDMv_mul {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ)
    (G1 G2 : MvPolynomial (Fin n) R) :
    hasseDMv i j (G1 * G2) =
      ∑ k ∈ Finset.range (j + 1), hasseDMv i k G1 * hasseDMv i (j - k) G2 := by
  classical
  have hstep1 : hasseDMv i j (G1 * G2) =
      ∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
        hasseDMv i j (MvPolynomial.monomial γ (G1.coeff γ) *
          MvPolynomial.monomial δ (G2.coeff δ)) := by
    conv_lhs => rw [G1.as_sum, G2.as_sum]
    rw [Finset.sum_mul_sum, hasseDMv_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [hasseDMv_sum]
  rw [hstep1]
  have hswap : (∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
      ∑ k ∈ Finset.range (j + 1),
        hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ)) *
          hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) =
      ∑ k ∈ Finset.range (j + 1),
        (∑ γ ∈ G1.support, hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ))) *
        (∑ δ ∈ G2.support, hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) := by
    have hL1 : (∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
        ∑ k ∈ Finset.range (j + 1),
          hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) =
        ∑ γ ∈ G1.support, ∑ k ∈ Finset.range (j + 1), ∑ δ ∈ G2.support,
          hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      exact Finset.sum_comm
    have hL2 : (∑ γ ∈ G1.support, ∑ k ∈ Finset.range (j + 1), ∑ δ ∈ G2.support,
          hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ))) =
        ∑ k ∈ Finset.range (j + 1), ∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
          hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)) :=
      Finset.sum_comm
    have hR : (∑ k ∈ Finset.range (j + 1),
        (∑ γ ∈ G1.support, hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ))) *
        (∑ δ ∈ G2.support, hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)))) =
        ∑ k ∈ Finset.range (j + 1), ∑ γ ∈ G1.support, ∑ δ ∈ G2.support,
          hasseDMv i k (MvPolynomial.monomial γ (G1.coeff γ)) *
            hasseDMv i (j - k) (MvPolynomial.monomial δ (G2.coeff δ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul_sum]
    exact hL1.trans (hL2.trans hR.symm)
  simp_rw [hasseDMv_monomial_mul]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hasseDMv_sum, ← hasseDMv_sum, ← G1.as_sum, ← G2.as_sum]

private lemma hasseDMv_zero_order {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n)
    (G : MvPolynomial (Fin n) R) : hasseDMv i 0 G = G := by
  ext δ
  rw [hasseDMv_coeff]
  have h1 : (δ i + 0) = δ i := by omega
  rw [h1, Nat.choose_zero_right, Nat.cast_one, Finsupp.single_zero, add_zero, one_mul]

private lemma hasseDMv_X {R : Type*} [CommSemiring R] {n : ℕ} (i k : Fin n) (j : ℕ) :
    hasseDMv i j (MvPolynomial.X k) =
      if j = 0 then MvPolynomial.X k
      else if j = 1 ∧ k = i then (1 : MvPolynomial (Fin n) R)
      else 0 := by
  classical
  have hX : (MvPolynomial.X k : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (Finsupp.single k 1) (1 : R) := by
    have h := MvPolynomial.X_pow_eq_monomial (R := R) (n := k) (e := 1)
    simpa using h
  rw [hX, hasseDMv_monomial]
  by_cases hj0 : j = 0
  · subst hj0
    simp
  · by_cases hji : j = 1 ∧ k = i
    · obtain ⟨rfl, rfl⟩ := hji
      simp [hj0]
    · rw [if_neg hj0, if_neg hji]
      by_cases hle : j ≤ (Finsupp.single k 1) i
      · -- impossible unless j=1,k=i or j=0
        exfalso
        by_cases hki : k = i
        · subst hki
          simp only [Finsupp.single_eq_same] at hle
          have hj1 : j = 1 := by omega
          exact hji ⟨hj1, rfl⟩
        · simp [Finsupp.single_apply, hki] at hle
          omega
      · simp [hle]

private lemma hasseDMv_C {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) (j : ℕ) (r : R) :
    hasseDMv i j (MvPolynomial.C r : MvPolynomial (Fin n) R) =
      if j = 0 then MvPolynomial.C r else 0 := by
  have hC : (MvPolynomial.C r : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (0 : Fin n →₀ ℕ) r := by
    exact congrFun MvPolynomial.monomial_zero' r |>.symm
  rw [hC, hasseDMv_monomial]
  by_cases hj : j = 0
  · subst hj
    have hle : 0 ≤ (0 : Fin n →₀ ℕ) i := by omega
    rw [if_pos hle, if_pos rfl]
    simp
  · rw [if_neg hj]
    have hnot : ¬ j ≤ (0 : Fin n →₀ ℕ) i := by simp [hj]
    rw [if_neg hnot]

private lemma hasseDMv_linearMap {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n)
    (a : R) (b : Fin n → R) (σ : R →+* R) (G : MvPolynomial (Fin n) R) :
    let L : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ)
        (fun k => MvPolynomial.C a * MvPolynomial.X k + MvPolynomial.C (b k))
    ∀ j : ℕ, hasseDMv i j (L G) = MvPolynomial.C (a ^ j) * L (hasseDMv i j G) := by
  classical
  let v : Fin n → MvPolynomial (Fin n) R :=
    fun k => MvPolynomial.C a * MvPolynomial.X k + MvPolynomial.C (b k)
  let L : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ) v
  have hLX : ∀ k, L (MvPolynomial.X k) = v k := fun k => by simp [L]
  have hLC : ∀ r, L (MvPolynomial.C r) = MvPolynomial.C (σ r) := fun r => by simp [L]
  have hv (k : Fin n) : ∀ j, hasseDMv i j (v k) =
      MvPolynomial.C (a ^ j) * L (hasseDMv i j (MvPolynomial.X k)) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [hasseDMv_zero_order, hasseDMv_zero_order, pow_zero, map_one, one_mul, hLX k]
    · by_cases hji : j = 1 ∧ k = i
      · obtain ⟨rfl, rfl⟩ := hji
        simp [v, hasseDMv_add, hasseDMv_C_mul, hasseDMv_C, hasseDMv_X, hLC, pow_one]
      · simp [v, hasseDMv_add, hasseDMv_C_mul, hasseDMv_C, hasseDMv_X, hj0, hji]
  change ∀ j, hasseDMv i j (L G) = MvPolynomial.C (a ^ j) * L (hasseDMv i j G)
  induction G using MvPolynomial.induction_on with
  | C r =>
    intro j
    rw [hLC r, hasseDMv_C, hasseDMv_C]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl, if_pos rfl]
      simp [hLC r]
    · rw [if_neg hj0, if_neg hj0, map_zero, mul_zero]
  | add G1 G2 ih1 ih2 =>
    intro j
    rw [map_add, hasseDMv_add, hasseDMv_add, map_add, mul_add, ih1 j, ih2 j]
  | mul_X G k ih =>
    intro j
    rw [map_mul, hasseDMv_mul]
    have hstep : ∀ l ∈ Finset.range (j + 1),
        hasseDMv i l (L G) * hasseDMv i (j - l) (L (MvPolynomial.X k)) =
        MvPolynomial.C (a ^ j) * L (hasseDMv i l G * hasseDMv i (j - l) (MvPolynomial.X k)) := by
      intro l hl
      have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [ih l, hLX k, hv k (j - l), map_mul]
      have hCa : (MvPolynomial.C (a ^ l) * MvPolynomial.C (a ^ (j - l)) :
          MvPolynomial (Fin n) R) = MvPolynomial.C (a ^ j) := by
        rw [← map_mul (MvPolynomial.C : R →+* MvPolynomial (Fin n) R),
          ← pow_add, Nat.add_sub_of_le hl_le]
      calc MvPolynomial.C (a ^ l) * L (hasseDMv i l G) *
            (MvPolynomial.C (a ^ (j - l)) * L (hasseDMv i (j - l) (MvPolynomial.X k)))
          = (MvPolynomial.C (a ^ l) * MvPolynomial.C (a ^ (j - l))) *
              (L (hasseDMv i l G) * L (hasseDMv i (j - l) (MvPolynomial.X k))) := by ring
        _ = MvPolynomial.C (a ^ j) *
              (L (hasseDMv i l G) * L (hasseDMv i (j - l) (MvPolynomial.X k))) := by rw [hCa]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← map_sum]
    rw [← hasseDMv_mul]

private lemma exists_mem_support_sum_eq_totalDegree {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    ∃ γ ∈ p.support, γ.sum (fun _ k => k) = p.totalDegree := by
  have hne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hp
    ext γ
    exact MvPolynomial.notMem_support_iff.mp (by rw [h]; simp)
  obtain ⟨γ, hγ, hsup⟩ := Finset.exists_mem_eq_sup p.support hne
    (fun m : σ →₀ ℕ => m.sum (fun _ k => k))
  refine ⟨γ, hγ, ?_⟩
  rw [MvPolynomial.totalDegree]
  exact hsup.symm

private noncomputable def d4Sval {R : Type*} [CommSemiring R] {n : ℕ} (a : R) (b : Fin n → R) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
  Fin.cases (MvPolynomial.C a * MvPolynomial.X 0)
    (fun i => MvPolynomial.C a * MvPolynomial.X i.succ + MvPolynomial.C (b i))

private noncomputable def d4Shom {R : Type*} [CommSemiring R] {n : ℕ}
    (σ : R →+* R) (a : R) (b : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ) (d4Sval a b)

private lemma d4_Shom_monomial {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    (σ : R →+* R) (a : R) (b : Fin n → R) (γ : Fin (n + 1) →₀ ℕ) :
    ((d4Shom σ a b) (MvPolynomial.monomial γ (1 : R))).totalDegree ≤ γ.sum (fun _ k => k) ∧
      (∀ β, β.sum (fun _ k => k) = γ.sum (fun _ k => k) →
        ((d4Shom σ a b) (MvPolynomial.monomial γ (1 : R))).coeff β =
          if β = γ then a ^ γ.sum (fun _ k => k) else 0) := by
  classical
    have hprod : (d4Shom σ a b) (MvPolynomial.monomial γ 1) =
        ∏ i ∈ γ.support, ((d4Sval a b) i) ^ (γ i) := by
      rw [MvPolynomial.monomial_eq, map_mul]
      simp only [map_one, one_mul]
      rw [Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow]
      simp only [d4Shom, d4Sval, MvPolynomial.eval₂Hom_X']
    have hbase : ∀ i, ((d4Sval a b) i).totalDegree ≤ 1 ∧
        ∀ β, β.sum (fun _ k => k) = 1 →
          ((d4Sval a b) i).coeff β = if β = Finsupp.single i 1 then a else 0 := fun i => by
      refine Fin.cases ?_ ?_ i
      · refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by simp), fun β _ => ?_⟩
        change (MvPolynomial.C a * MvPolynomial.X (0 : Fin (n + 1))).coeff β = _
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases h : β = Finsupp.single (0 : Fin (n + 1)) 1
        · rw [if_pos h, if_pos h.symm, mul_one]
        · rw [if_neg h, if_neg (fun h0 => h h0.symm), mul_zero]
      · intro j
        refine ⟨(MvPolynomial.totalDegree_add _ _).trans
          (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) (by simp)),
          fun β hβ => ?_⟩
        have hβ0 : β ≠ 0 := fun h0 => by simp [h0] at hβ
        change (MvPolynomial.C a * MvPolynomial.X j.succ + MvPolynomial.C (b j)).coeff β = _
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          MvPolynomial.coeff_C]
        by_cases h : β = Finsupp.single j.succ 1
        · rw [if_pos h, if_pos h.symm, if_neg (fun h0 : (0 : Fin (n + 1) →₀ ℕ) = β => hβ0 h0.symm),
            add_zero, mul_one]
        · rw [if_neg h, if_neg (fun h0 => h h0.symm), if_neg (fun h0 : (0 : Fin (n + 1) →₀ ℕ) = β => hβ0 h0.symm),
            add_zero, mul_zero]
    -- Induct on `γ` using `Finsupp.induction_linear` (actually simple `Finset.prod_induction`).
    have hmul_lead : ∀ (P Q : MvPolynomial (Fin (n + 1)) (R)) (d₁ d₂ : ℕ)
        (γ₁ γ₂ : Fin (n + 1) →₀ ℕ),
        γ₁.sum (fun _ k => k) = d₁ → γ₂.sum (fun _ k => k) = d₂ →
        P.totalDegree ≤ d₁ → Q.totalDegree ≤ d₂ →
        (∀ β, β.sum (fun _ k => k) = d₁ → P.coeff β = if β = γ₁ then a ^ d₁ else 0) →
        (∀ β, β.sum (fun _ k => k) = d₂ → Q.coeff β = if β = γ₂ then a ^ d₂ else 0) →
        (P * Q).totalDegree ≤ d₁ + d₂ ∧
        (∀ β, β.sum (fun _ k => k) = d₁ + d₂ →
          (P * Q).coeff β = if β = γ₁ + γ₂ then a ^ (d₁ + d₂) else 0) := by
      intro P Q d₁ d₂ γ₁ γ₂ hγ₁sum hγ₂sum hPd hQd hPl hQl
      refine ⟨(MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hPd hQd), fun β hβ => ?_⟩
      rw [MvPolynomial.coeff_mul]
      have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal β,
          P.coeff x.1 * Q.coeff x.2 =
          if x = (γ₁, γ₂) then a ^ (d₁ + d₂) else 0 := fun x hx => by
        have hsum : x.1 + x.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hdeg_add : x.1.sum (fun _ k => k) + x.2.sum (fun _ k => k) = d₁ + d₂ := by
          have := congr_arg (fun f : Fin (n + 1) →₀ ℕ => f.sum (fun _ k => k)) hsum
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at this
          linarith
        by_cases h1 : x.1.sum (fun _ k => k) = d₁
        · have h2 : x.2.sum (fun _ k => k) = d₂ := by omega
          rw [hPl x.1 h1, hQl x.2 h2]
          by_cases hx1 : x.1 = γ₁
          · by_cases hx2 : x.2 = γ₂
            · rw [if_pos hx1, if_pos hx2, if_pos (Prod.ext hx1 hx2), ← pow_add]
            · have hne : x ≠ (γ₁, γ₂) := fun heq => hx2 (congr_arg Prod.snd heq)
              rw [if_pos hx1, if_neg hx2, if_neg hne, mul_zero]
          · have hne : x ≠ (γ₁, γ₂) := fun heq => hx1 (congr_arg Prod.fst heq)
            rw [if_neg hx1, if_neg hne, zero_mul]
        · have hne : x ≠ (γ₁, γ₂) := fun heq => h1 (by
            have h1e := congr_arg Prod.fst heq
            rw [h1e, hγ₁sum])
          rw [if_neg hne]
          have hzero : P.coeff x.1 * Q.coeff x.2 = 0 := by
            rcases lt_or_gt_of_ne h1 with hlt | hgt
            · have hQ0 : Q.coeff x.2 = 0 := by
                by_contra hne0
                have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne0)
                omega
              simp [hQ0]
            · have hP0 : P.coeff x.1 = 0 := by
                by_contra hne0
                have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne0)
                omega
              simp [hP0]
          exact hzero
      rw [Finset.sum_congr rfl hterm]
      by_cases hβγ : β = γ₁ + γ₂
      · rw [if_pos hβγ, Finset.sum_ite_eq']
        have hmem : (γ₁, γ₂) ∈ Finset.HasAntidiagonal.antidiagonal β :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr hβγ.symm
        simp [hmem]
      · rw [if_neg hβγ]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ (γ₁, γ₂) := fun heq => hβγ (by
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, heq])
        simp [hne]
    rw [hprod]
    have hind : ∀ (s : Finset (Fin (n + 1))),
        (∏ i ∈ s, ((d4Sval a b) i) ^ (γ i)).totalDegree ≤ ∑ i ∈ s, γ i ∧
        ∀ β, β.sum (fun _ k => k) = ∑ i ∈ s, γ i →
          (∏ i ∈ s, ((d4Sval a b) i) ^ (γ i)).coeff β =
            if β = ∑ i ∈ s, Finsupp.single i (γ i) then a ^ (∑ i ∈ s, γ i) else 0 := fun s => by
      have hsum_single : ∀ t : Finset (Fin (n + 1)),
          (∑ j ∈ t, Finsupp.single j (γ j)).sum (fun _ k => k) = ∑ j ∈ t, γ j := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert j t hj iht =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          simp [iht]
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨by simp, fun β hβ => ?_⟩
        simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
        have hβ0 : β = 0 := Finsupp.ext fun i => by
          by_contra hi
          have hmem : i ∈ β.support := Finsupp.mem_support_iff.mpr hi
          have hsum0 : ∑ x ∈ β.support, β x = 0 := by simpa [Finsupp.sum] using hβ
          exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum0 i hmem)
        simp [hβ0, MvPolynomial.coeff_one]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
        have hpow : ∀ k : ℕ, (((d4Sval a b) i) ^ k).totalDegree ≤ k ∧
            ∀ β, β.sum (fun _ k => k) = k →
              (((d4Sval a b) i) ^ k).coeff β = if β = Finsupp.single i k then a ^ k else 0 := fun k => by
          induction k with
          | zero =>
            refine ⟨by simp, fun β hβ => ?_⟩
            have hβ0 : β = 0 := Finsupp.ext fun j => by
              by_contra hj
              have hmem : j ∈ β.support := Finsupp.mem_support_iff.mpr hj
              have hsum0 : ∑ x ∈ β.support, β x = 0 := by simpa [Finsupp.sum] using hβ
              exact hj ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum0 j hmem)
            simp [hβ0, MvPolynomial.coeff_one]
          | succ k ihk =>
            rw [pow_succ']
            have := hmul_lead ((d4Sval a b) i) (((d4Sval a b) i) ^ k) 1 k
              (Finsupp.single i 1) (Finsupp.single i k)
              (by simp) (by simp)
              (hbase i).1 ihk.1
              (fun β hβ => by simpa using (hbase i).2 β hβ) ihk.2
            simpa [Nat.add_comm, ← Finsupp.single_add] using this
        exact hmul_lead _ _ (γ i) (∑ j ∈ s, γ j) (Finsupp.single i (γ i))
          (∑ j ∈ s, Finsupp.single j (γ j))
          (by simp) (hsum_single s)
          (hpow (γ i)).1 ih.1 (hpow (γ i)).2 ih.2
    have hres := hind γ.support
    have hsum_eq : ∑ i ∈ γ.support, γ i = γ.sum (fun _ k => k) := rfl
    have hfinsupp_eq : ∑ i ∈ γ.support, Finsupp.single i (γ i) = γ := by
      ext i
      rw [show (∑ j ∈ γ.support, Finsupp.single j (γ j)) i =
          ∑ j ∈ γ.support, Finsupp.single j (γ j) i from by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]]
      simp only [Finsupp.single_apply, Finset.sum_ite_eq']
      by_cases hi : i ∈ γ.support
      · simp [hi]
      · simp [hi, Finsupp.notMem_support_iff.mp hi]
    rwa [hsum_eq, hfinsupp_eq] at hres


private noncomputable def d4ProjFun {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ)
    (G : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin n) R :=
  ∑ γ ∈ G.support.filter (fun γ => γ 0 = k),
    MvPolynomial.monomial (Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn) (G.coeff γ)

private lemma d4_projFun_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (k : ℕ) (G : MvPolynomial (Fin (n + 1)) R) (δ : Fin n →₀ ℕ) :
    (d4ProjFun k G).coeff δ = G.coeff (Finsupp.cons k δ) := by
    rw [d4ProjFun, MvPolynomial.coeff_sum]
    have hterm : ∀ γ ∈ G.support.filter (fun γ => γ 0 = k),
        (MvPolynomial.monomial (Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn)
          (G.coeff γ)).coeff δ =
          if γ = Finsupp.cons k δ then G.coeff γ else 0 := by
      intro γ hγ
      rw [MvPolynomial.coeff_monomial]
      have hγ0 : γ 0 = k := (Finset.mem_filter.mp hγ).2
      have hiff : Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn = δ ↔
          γ = Finsupp.cons k δ := by
        constructor
        · intro heq; ext i; refine Fin.cases ?_ ?_ i
          · simp [hγ0]
          · intro j; simpa [Finsupp.comapDomain_apply] using congr_arg (fun g => g j) heq
        · intro heq; subst heq; ext j; simp [Finsupp.comapDomain_apply]
      by_cases h1 : γ = Finsupp.cons k δ
      · rw [if_pos (hiff.mpr h1), if_pos h1]
      · have h2 : ¬ Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn = δ :=
          fun h => h1 (hiff.mp h)
        rw [if_neg h2, if_neg h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : Finsupp.cons k δ ∈ G.support.filter (fun γ => γ 0 = k)
    · simp [hm]
    · have hc : G.coeff (Finsupp.cons k δ) = 0 := by
        by_contra hne
        exact hm (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, by simp⟩)
      simp [hm, hc]

private noncomputable def d4Proj {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ) :
    MvPolynomial (Fin (n + 1)) R →ₗ[R] MvPolynomial (Fin n) R :=
  { toFun := d4ProjFun k
    map_add' := fun G₁ G₂ => by
      ext δ
      simp only [LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_add,
        d4_projFun_coeff]
    map_smul' := fun r G => by
      ext δ
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
        MvPolynomial.coeff_smul, smul_eq_mul, d4_projFun_coeff] }

private lemma d4_proj_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (k : ℕ) (G : MvPolynomial (Fin (n + 1)) R) (δ : Fin n →₀ ℕ) :
    (d4Proj k G).coeff δ = G.coeff (Finsupp.cons k δ) := by
  simpa [d4Proj] using d4_projFun_coeff (R := R) (n := n) k G δ

private noncomputable def d4TauVal {R : Type*} [CommSemiring R] {n : ℕ} (a : R) (b : Fin n → R) :
    Fin n → MvPolynomial (Fin n) R :=
  fun i => MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C (b i)

private noncomputable def d4Tau {R : Type*} [CommSemiring R] {n : ℕ}
    (σ : R →+* R) (a : R) (b : Fin n → R) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ) (d4TauVal a b)

private lemma d4_proj_S {R : Type*} [CommSemiring R] {n : ℕ}
    (σ : R →+* R) (a : R) (b : Fin n → R) (k : ℕ)
    (G : MvPolynomial (Fin (n + 1)) R) :
    d4Proj k ((d4Shom σ a b) G) =
      MvPolynomial.C (a ^ k) * (d4Tau σ a b) (d4Proj k G) := by
  classical
    induction G using MvPolynomial.induction_on' with
    | add G₁ G₂ ih1 ih2 => rw [map_add, map_add, ih1, ih2, map_add, map_add, mul_add]
    | monomial γ c =>
      have hsplit : MvPolynomial.monomial γ c =
          (MvPolynomial.X 0) ^ (γ 0) *
            MvPolynomial.rename Fin.succ
              (MvPolynomial.monomial (Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn) c) := by
        let ε : Fin n →₀ ℕ := Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn
        have hγ : γ = Finsupp.single 0 (γ 0) + Finsupp.mapDomain Fin.succ ε := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [ε, Finsupp.mapDomain_of_notMem_range]
          · intro j
            simp [ε, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n)]
        rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
        conv_lhs => rw [hγ]
        rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => by simp [pow_add]),
          Finsupp.prod_single_index (by simp), MvPolynomial.X_pow_eq_monomial]
        rw [MvPolynomial.monomial_eq]
        ring
      have hτ_comm : ∀ H : MvPolynomial (Fin n) (R),
          (d4Shom σ a b) (MvPolynomial.rename Fin.succ H) = MvPolynomial.rename Fin.succ ((d4Tau σ a b) H) := fun H => by
        have h : (d4Shom σ a b).comp (MvPolynomial.rename Fin.succ).toRingHom =
            (MvPolynomial.rename Fin.succ).toRingHom.comp (d4Tau σ a b) := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [d4Shom, d4Tau]
          · intro j; simp [d4Shom, d4Tau, d4Sval, d4TauVal]
        exact DFunLike.congr_fun h H
      have hd4Proj_lift : ∀ (m : ℕ) (H : MvPolynomial (Fin n) (R)),
          d4Proj k (MvPolynomial.X 0 ^ m * MvPolynomial.rename Fin.succ H) =
            if m = k then H else 0 := fun m H => by
        ext δ
        rw [d4_proj_coeff]
        by_cases hmk : m = k
        · subst hmk
          rw [if_pos rfl]
          rw [MvPolynomial.X_pow_eq_monomial]
          have hle : Finsupp.single (0 : Fin (n + 1)) m ≤ Finsupp.cons m δ := by
            rw [Finsupp.single_le_iff]
            simp
          rw [MvPolynomial.coeff_monomial_mul', if_pos hle]
          have hsub : Finsupp.cons m δ - Finsupp.single (0 : Fin (n + 1)) m =
              Finsupp.mapDomain Fin.succ δ := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp
              exact (Finsupp.mapDomain_of_notMem_range (f := Fin.succ) δ 0 (by simp)).symm
            · intro j
              simp [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n)]
          rw [hsub, one_mul]
          exact MvPolynomial.coeff_rename_mapDomain Fin.succ (Fin.succ_injective n) H δ
        · rw [if_neg hmk]
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
          by_cases hle : Finsupp.single (0 : Fin (n + 1)) m ≤ Finsupp.cons k δ
          · rw [if_pos hle, one_mul]
            have h0 : (Finsupp.cons k δ - Finsupp.single (0 : Fin (n + 1)) m) 0 = k - m := by
              simp
            rw [MvPolynomial.coeff_rename_eq_zero Fin.succ H
              (Finsupp.cons k δ - Finsupp.single 0 m)]
            · rw [MvPolynomial.coeff_zero]; rfl
            · intro u hu
              have hu0 : (u.mapDomain Fin.succ) 0 = 0 :=
                Finsupp.mapDomain_of_notMem_range (f := Fin.succ) u 0 (by simp)
              rw [hu, h0] at hu0
              have hkm : k ≤ m := Nat.le_of_sub_eq_zero hu0
              have hmk_le : m ≤ k := by simpa using hle 0
              exact False.elim (hmk (le_antisymm hmk_le hkm))
          · rw [if_neg hle, MvPolynomial.coeff_zero]
            rfl
      let ε : Fin n →₀ ℕ := Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn
      have hsplit' : MvPolynomial.monomial γ c =
          MvPolynomial.X 0 ^ (γ 0) *
            MvPolynomial.rename Fin.succ (MvPolynomial.monomial ε c) := hsplit
      have hd4Proj_mon : d4Proj k (MvPolynomial.monomial γ c) =
          if γ 0 = k then MvPolynomial.monomial ε c else 0 := by
        rw [hsplit']
        exact hd4Proj_lift (γ 0) (MvPolynomial.monomial ε c)
      calc
        d4Proj k ((d4Shom σ a b) (MvPolynomial.monomial γ c))
            = d4Proj k ((d4Shom σ a b) (MvPolynomial.X 0 ^ (γ 0) *
                MvPolynomial.rename Fin.succ (MvPolynomial.monomial ε c))) := by
              rw [hsplit']
        _ = d4Proj k ((d4Shom σ a b) (MvPolynomial.X 0 ^ (γ 0)) *
                (d4Shom σ a b) (MvPolynomial.rename Fin.succ (MvPolynomial.monomial ε c))) := by
              rw [map_mul]
        _ = d4Proj k ((MvPolynomial.C a * MvPolynomial.X 0) ^ (γ 0) *
                MvPolynomial.rename Fin.succ ((d4Tau σ a b) (MvPolynomial.monomial ε c))) := by
              rw [show (d4Shom σ a b) (MvPolynomial.X 0 ^ (γ 0)) =
                    (MvPolynomial.C a * MvPolynomial.X 0) ^ (γ 0) by
                  rw [map_pow]; simp [d4Shom, d4Sval], hτ_comm]
        _ = d4Proj k ((MvPolynomial.C (a ^ (γ 0)) * MvPolynomial.X 0 ^ (γ 0)) *
                MvPolynomial.rename Fin.succ ((d4Tau σ a b) (MvPolynomial.monomial ε c))) := by
              rw [mul_pow, ← map_pow]
        _ = MvPolynomial.C (a ^ (γ 0)) * d4Proj k (MvPolynomial.X 0 ^ (γ 0) *
                MvPolynomial.rename Fin.succ ((d4Tau σ a b) (MvPolynomial.monomial ε c))) := by
              rw [show (MvPolynomial.C (a ^ (γ 0)) * MvPolynomial.X 0 ^ (γ 0)) *
                    MvPolynomial.rename Fin.succ ((d4Tau σ a b) (MvPolynomial.monomial ε c)) =
                  MvPolynomial.C (a ^ (γ 0)) * (MvPolynomial.X 0 ^ (γ 0) *
                    MvPolynomial.rename Fin.succ ((d4Tau σ a b) (MvPolynomial.monomial ε c))) by ring,
                ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]
        _ = MvPolynomial.C (a ^ (γ 0)) *
              (if γ 0 = k then (d4Tau σ a b) (MvPolynomial.monomial ε c) else 0) := by
              rw [hd4Proj_lift]
        _ = MvPolynomial.C (a ^ k) * (d4Tau σ a b) (d4Proj k (MvPolynomial.monomial γ c)) := by
              by_cases h : γ 0 = k
              · rw [if_pos h, hd4Proj_mon, if_pos h, h]
              · rw [if_neg h, hd4Proj_mon, if_neg h]
                simp


private noncomputable def d4BRF {n : ℕ} (u : Fin n → K) (i : Fin n) : RatFunc K :=
  algebraMap (Polynomial K) (RatFunc K)
    (Polynomial.C ((carlitzData (Fq := Fq) (K := K)).expVal (u i)))

set_option maxHeartbeats 4000000 in
private lemma d4_exists_minimal_Q (π : K) (hπ : π ≠ 0)
    (hper : (carlitzData (Fq := Fq) (K := K)).expVal π = 0) {n : ℕ} (u : Fin n → K)
    (hli : LinearIndependent (RatFunc Fq) (Fin.cons π u : Fin (n + 1) → K))
    (hdep : ¬ AlgebraicIndependent (RatFunc K)
      (fun i : Fin (n + 1) => (HahnSeries.ofPowerSeries ℤ K
        ((carlitzData (Fq := Fq) (K := K)).fSeries ((Fin.cons π u : Fin (n + 1) → K) i)) :
          LaurentSeries K))) :
    ∃ (Q : MvPolynomial (Fin n) (RatFunc K)) (m₀ dMin : ℕ),
      0 < Q.totalDegree ∧
      MvPolynomial.C ((aRF Fq K) ^ m₀) *
          (d4Tau (rfFrobD4 Fq K).toRingHom (aRF Fq K) (d4BRF (Fq := Fq) (K := K) u)) Q =
        MvPolynomial.C ((aRF Fq K) ^ dMin) * Q ∧
      (∀ (m : ℕ) (Q' : MvPolynomial (Fin n) (RatFunc K)),
        0 < Q'.totalDegree →
        MvPolynomial.C ((aRF Fq K) ^ m) *
            (d4Tau (rfFrobD4 Fq K).toRingHom (aRF Fq K) (d4BRF (Fq := Fq) (K := K) u)) Q' =
          MvPolynomial.C ((aRF Fq K) ^ dMin) * Q' →
        Q.totalDegree ≤ Q'.totalDegree) := by
  classical
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  let φ := carlitzData (Fq := Fq) (K := K)
  let σrf := rfFrobD4 Fq K
  let σL := laurentFrobD4 Fq K
  let ι := algebraMap (RatFunc K) (LaurentSeries K)
  let a := aRF Fq K
  have ha_ne : a ≠ 0 := aRF_ne_zero
  let f : Fin (n + 1) → LaurentSeries K :=
    fun i => HahnSeries.ofPowerSeries ℤ K (φ.fSeries ((Fin.cons π u : Fin (n + 1) → K) i))
  let bRF : Fin n → RatFunc K :=
    fun i => algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (φ.expVal (u i)))
  have htel : ∀ w : K, coeffPow (Fintype.card Fq) (φ.fSeries w) =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * φ.fSeries w + PowerSeries.C (φ.expVal w) := by
    intro w
    have ht := φ.tel_series w
    have hsum : ∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j =
        coeffPow (Fintype.card Fq) (φ.fSeries w) := by
      have hG : φ.Gcol w ⟨0, Nat.one_pos⟩ = coeffPow (Fintype.card Fq) (φ.fSeries w) := by
        ext m; simp [DrinfeldData.Gcol, DrinfeldData.Q0, φ, carlitzData, coeffPow]
      rw [show (∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j) =
          PowerSeries.C (φ.κ 1) * φ.Gcol w ⟨0, Nat.one_pos⟩ from by
        change ∑ j : Fin 1, _ = _; rw [Fin.sum_univ_one]; rfl]
      rw [hG, show φ.κ 1 = 1 by simp [φ, carlitzData], map_one, one_mul]
    rw [hsum] at ht; exact eq_add_of_sub_eq ht.symm
  have hσf0 : σL (f 0) = ι a * f 0 := by
    change laurentFrobD4 Fq K (HahnSeries.ofPowerSeries ℤ K (φ.fSeries π)) = _
    rw [laurentFrobD4_ofPowerSeries, htel π, hper, map_zero, add_zero, map_mul]
    congr 1
    rw [show ι a = algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (theta Fq K))) from rfl,
      ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
    change _ = HahnSeries.ofPowerSeries ℤ K ((Polynomial.X - Polynomial.C (theta Fq K) : Polynomial K) : PowerSeries K)
    simp [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  have hσfi : ∀ i : Fin n, σL (f i.succ) = ι a * f i.succ + ι (bRF i) := fun i => by
    change laurentFrobD4 Fq K (HahnSeries.ofPowerSeries ℤ K (φ.fSeries (u i))) = _
    rw [laurentFrobD4_ofPowerSeries, htel (u i), map_add, map_mul]
    congr 1
    · congr 1
      rw [show ι a = algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (theta Fq K))) from rfl,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      change _ = HahnSeries.ofPowerSeries ℤ K ((Polynomial.X - Polynomial.C (theta Fq K) : Polynomial K) : PowerSeries K)
      simp [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
    · rw [show ι (bRF i) = algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (φ.expVal (u i)))) from rfl,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      change _ = HahnSeries.ofPowerSeries ℤ K ((Polynomial.C (φ.expVal (u i)) : Polynomial K) : PowerSeries K)
      simp [Polynomial.coe_C]
  -- `ω = f 0 ≠ 0` by `eq_zero_of_fSeries_rat`.
  have hf0_ne : f 0 ≠ 0 := fun h0 => hπ (eq_zero_of_fSeries_rat π 0 1 one_ne_zero (by
    have h1 : φ.fSeries π = 0 := HahnSeries.ofPowerSeries_injective (by
      rw [show HahnSeries.ofPowerSeries ℤ K (φ.fSeries π) = f 0 from rfl, h0, map_zero])
    rw [Polynomial.coe_one, one_mul, Polynomial.coe_zero]
    exact h1))
  -- Assume for contradiction that `f` is algebraically dependent over `K(t)`.
  have hker_ne : ∃ P : MvPolynomial (Fin (n + 1)) (RatFunc K),
      P ≠ 0 ∧ MvPolynomial.aeval (R := RatFunc K) f P = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hdep
    by_contra hnone
    push Not at hnone
    apply hdep
    intro P Q hPQ
    by_contra hne
    exact hnone (P - Q) (sub_ne_zero.mpr hne) (by rw [map_sub, hPQ, sub_self])
  -- Define `Σ : K(t)[X_0..X_n] → K(t)[X_0..X_n]`.
  let Sval : Fin (n + 1) → MvPolynomial (Fin (n + 1)) (RatFunc K) :=
    Fin.cases (MvPolynomial.C a * MvPolynomial.X 0)
      (fun i => MvPolynomial.C a * MvPolynomial.X i.succ + MvPolynomial.C (bRF i))
  let Shom : MvPolynomial (Fin (n + 1)) (RatFunc K) →+* MvPolynomial (Fin (n + 1)) (RatFunc K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp σrf.toRingHom) Sval
  have hS_ev : ∀ P, MvPolynomial.aeval (R := RatFunc K) f (Shom P) =
      σL (MvPolynomial.aeval (R := RatFunc K) f P) := fun P => by
    have h : (MvPolynomial.aeval (R := RatFunc K) f).toRingHom.comp Shom =
        σL.toRingHom.comp (MvPolynomial.aeval (R := RatFunc K) f).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Shom, MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
        exact (laurentFrobD4_rf r).symm
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Shom, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
        refine Fin.cases ?_ ?_ i
        · simp only [Sval, Fin.cases_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          exact hσf0.symm
        · intro j
          simp only [Sval, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          exact (hσfi j).symm
    exact DFunLike.congr_fun h P
  -- Define `τ : K(t)[X_1..X_n] → K(t)[X_1..X_n]`.
  let τval : Fin n → MvPolynomial (Fin n) (RatFunc K) :=
    fun i => MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C (bRF i)
  let τhom : MvPolynomial (Fin n) (RatFunc K) →+* MvPolynomial (Fin n) (RatFunc K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp σrf.toRingHom) τval
  have hS_mon : ∀ (γ : Fin (n + 1) →₀ ℕ),
      (Shom (MvPolynomial.monomial γ 1)).totalDegree ≤ γ.sum (fun _ k => k) ∧
      (∀ β, β.sum (fun _ k => k) = γ.sum (fun _ k => k) →
        (Shom (MvPolynomial.monomial γ 1)).coeff β =
          if β = γ then a ^ γ.sum (fun _ k => k) else 0) := fun γ => by
    simpa [Shom, Sval, d4Shom, d4Sval] using d4_Shom_monomial (R := RatFunc K)
      σrf.toRingHom a bRF γ
  -- Choose nonzero `P ∈ ker` minimizing `(P.totalDegree, #topSupport(P))`.
  let topSupp (P : MvPolynomial (Fin (n + 1)) (RatFunc K)) : Finset (Fin (n + 1) →₀ ℕ) :=
    P.support.filter (fun γ => γ.sum (fun _ k => k) = P.totalDegree)
  let dMin : ℕ := Nat.find (⟨hker_ne.choose.totalDegree, hker_ne.choose,
    hker_ne.choose_spec.1, hker_ne.choose_spec.2, rfl⟩ :
    ∃ d, ∃ P : MvPolynomial (Fin (n + 1)) (RatFunc K),
      P ≠ 0 ∧ MvPolynomial.aeval (R := RatFunc K) f P = 0 ∧ P.totalDegree = d)
  have hdMin_spec := Nat.find_spec (⟨hker_ne.choose.totalDegree, hker_ne.choose,
    hker_ne.choose_spec.1, hker_ne.choose_spec.2, rfl⟩ :
    ∃ d, ∃ P : MvPolynomial (Fin (n + 1)) (RatFunc K),
      P ≠ 0 ∧ MvPolynomial.aeval (R := RatFunc K) f P = 0 ∧ P.totalDegree = d)
  have hdMin_min : ∀ P : MvPolynomial (Fin (n + 1)) (RatFunc K),
      P ≠ 0 → MvPolynomial.aeval (R := RatFunc K) f P = 0 → dMin ≤ P.totalDegree :=
    fun P hP hPev => Nat.find_min' _ ⟨P, hP, hPev, rfl⟩
  let sMin : ℕ := Nat.find (⟨(topSupp hdMin_spec.choose).card, hdMin_spec.choose,
    hdMin_spec.choose_spec.1, hdMin_spec.choose_spec.2.1, hdMin_spec.choose_spec.2.2, rfl⟩ :
    ∃ s, ∃ P : MvPolynomial (Fin (n + 1)) (RatFunc K),
      P ≠ 0 ∧ MvPolynomial.aeval (R := RatFunc K) f P = 0 ∧
        P.totalDegree = dMin ∧ (topSupp P).card = s)
  obtain ⟨P₀, hP₀_ne, hP₀_ev, hP₀_deg, hP₀_card⟩ := Nat.find_spec
    (⟨(topSupp hdMin_spec.choose).card, hdMin_spec.choose,
      hdMin_spec.choose_spec.1, hdMin_spec.choose_spec.2.1, hdMin_spec.choose_spec.2.2, rfl⟩ :
    ∃ s, ∃ P : MvPolynomial (Fin (n + 1)) (RatFunc K),
      P ≠ 0 ∧ MvPolynomial.aeval (R := RatFunc K) f P = 0 ∧
        P.totalDegree = dMin ∧ (topSupp P).card = s)
  have hP₀_top_ne : (topSupp P₀).Nonempty := by
    have hne : P₀.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hP₀_ne
      ext γ
      exact MvPolynomial.notMem_support_iff.mp (by rw [h]; simp)
    obtain ⟨γ, hγ, hγsup⟩ := Finset.exists_mem_eq_sup P₀.support hne
      (fun m : Fin (n + 1) →₀ ℕ => m.sum (fun _ k => k))
    refine ⟨γ, Finset.mem_filter.mpr ⟨hγ, ?_⟩⟩
    exact hγsup.symm
  obtain ⟨γ₀, hγ₀_mem⟩ := hP₀_top_ne
  have hγ₀_supp : γ₀ ∈ P₀.support := (Finset.mem_filter.mp hγ₀_mem).1
  have hγ₀_deg : γ₀.sum (fun _ k => k) = dMin := (Finset.mem_filter.mp hγ₀_mem).2.trans hP₀_deg
  have hγ₀_c_ne : P₀.coeff γ₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ₀_supp
  -- Normalize `P := C (P₀.coeff γ₀)⁻¹ * P₀` so `P.coeff γ₀ = 1`.
  let P := MvPolynomial.C (P₀.coeff γ₀)⁻¹ * P₀
  have hP_ne : P ≠ 0 := mul_ne_zero (by simp [hγ₀_c_ne]) hP₀_ne
  have hP_ev : MvPolynomial.aeval (R := RatFunc K) f P = 0 := by
    rw [map_mul, hP₀_ev, mul_zero]
  have hP_deg : P.totalDegree = dMin := by
    refine le_antisymm ((MvPolynomial.totalDegree_mul _ _).trans (by simp [hP₀_deg])) ?_
    exact hdMin_min P hP_ne hP_ev
  have hP_top_eq : topSupp P = topSupp P₀ := by
    have hsupp : ∀ γ, γ ∈ P.support ↔ γ ∈ P₀.support := fun γ => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
      simp only [P, MvPolynomial.coeff_C_mul]
      constructor
      · intro h h0; exact h (by simp [h0])
      · intro h; exact mul_ne_zero (inv_ne_zero hγ₀_c_ne) h
    ext γ
    simp only [topSupp, Finset.mem_filter, hP_deg, hP₀_deg, hsupp γ]
  have hP_c1 : P.coeff γ₀ = 1 := by
    simp [P, inv_mul_cancel₀ hγ₀_c_ne]
  -- Form `R := Shom P - C (a^dMin) * P`; by minimality, `R = 0`, so `Shom P = C (a^dMin) * P`.
  let R := Shom P - MvPolynomial.C (a ^ dMin) * P
  have hR_ev : MvPolynomial.aeval (R := RatFunc K) f R = 0 := by
    rw [map_sub, hS_ev, hP_ev, map_zero, map_mul, hP_ev, mul_zero, sub_self]
  have hR_deg_le : R.totalDegree ≤ dMin := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [P.as_sum, map_sum]
      refine MvPolynomial.totalDegree_finsetSum_le fun γ hγ => ?_
      have hγ_le : γ.sum (fun _ k => k) ≤ dMin :=
        (MvPolynomial.le_totalDegree hγ).trans hP_deg.le
      rw [show MvPolynomial.monomial γ (P.coeff γ) =
          MvPolynomial.C (P.coeff γ) * MvPolynomial.monomial γ 1 by
            rw [MvPolynomial.C_mul_monomial, mul_one],
        map_mul, show Shom (MvPolynomial.C (P.coeff γ)) =
          MvPolynomial.C (σrf (P.coeff γ)) by simp [Shom]]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simp only [MvPolynomial.totalDegree_C, zero_add]; exact (hS_mon γ).1.trans hγ_le)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, hP_deg]
  have hR_top_coeff : ∀ β, β.sum (fun _ k => k) = dMin →
      R.coeff β = a ^ dMin * (σrf (P.coeff β) - P.coeff β) := fun β hβ => by
    rw [show R = Shom P - MvPolynomial.C (a ^ dMin) * P from rfl,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
    have hSP_coeff : (Shom P).coeff β = a ^ dMin * σrf (P.coeff β) := by
      conv_lhs => rw [P.as_sum, map_sum]
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ γ ∈ P.support, (Shom (MvPolynomial.monomial γ (P.coeff γ))).coeff β =
          if γ = β then a ^ dMin * σrf (P.coeff γ) else 0 := fun γ hγ => by
        rw [show MvPolynomial.monomial γ (P.coeff γ) =
            MvPolynomial.C (P.coeff γ) * MvPolynomial.monomial γ 1 by simp [MvPolynomial.monomial_eq],
          map_mul, show Shom (MvPolynomial.C (P.coeff γ)) =
            MvPolynomial.C (σrf (P.coeff γ)) by simp [Shom], MvPolynomial.coeff_C_mul]
        have hγ_le : γ.sum (fun _ k => k) ≤ dMin :=
          (MvPolynomial.le_totalDegree hγ).trans hP_deg.le
        by_cases hγd : γ.sum (fun _ k => k) = dMin
        · rw [(hS_mon γ).2 β (by rw [hβ, hγd])]
          by_cases h : β = γ
          · rw [if_pos h, if_pos h.symm, hγd, mul_comm]
          · rw [if_neg h, if_neg (fun h0 => h h0.symm), mul_zero]
        · have hlt : γ.sum (fun _ k => k) < dMin := lt_of_le_of_ne hγ_le hγd
          have h0 : (Shom (MvPolynomial.monomial γ 1)).coeff β = 0 := by
            by_contra hne0
            have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne0)
            have := (hS_mon γ).1
            omega
          have hne : γ ≠ β := fun heq => hγd (heq ▸ hβ)
          simp [h0, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hβs : β ∈ P.support
      · simp [hβs]
      · simp [hβs, MvPolynomial.notMem_support_iff.mp hβs]
    rw [hSP_coeff]; ring
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hR_deg : R.totalDegree = dMin := le_antisymm hR_deg_le (hdMin_min R hR_ne hR_ev)
    have hsub : topSupp R ⊂ topSupp P₀ := by
      rw [← hP_top_eq]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro β hβ
        have hβd : β.sum (fun _ k => k) = dMin := (Finset.mem_filter.mp hβ).2.trans hR_deg
        have hβ_ne : R.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hβ).1
        rw [hR_top_coeff β hβd] at hβ_ne
        have hPc_ne : P.coeff β ≠ 0 := fun h0 => hβ_ne (by simp [h0])
        exact Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hPc_ne, hβd.trans hP_deg.symm⟩
      · intro heq
        have hγ₀_in_R : γ₀ ∈ topSupp R := by rw [heq, hP_top_eq]; exact hγ₀_mem
        have hγ₀_R_ne : R.coeff γ₀ ≠ 0 := MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hγ₀_in_R).1
        rw [hR_top_coeff γ₀ hγ₀_deg, hP_c1, map_one, sub_self, mul_zero] at hγ₀_R_ne
        exact hγ₀_R_ne rfl
    have hcard_lt : (topSupp R).card < sMin := by
      rw [show sMin = (topSupp P₀).card from hP₀_card.symm]
      exact Finset.card_lt_card hsub
    exact Nat.find_min (⟨(topSupp hdMin_spec.choose).card, hdMin_spec.choose,
      hdMin_spec.choose_spec.1, hdMin_spec.choose_spec.2.1, hdMin_spec.choose_spec.2.2, rfl⟩ :
      ∃ s, ∃ P : MvPolynomial (Fin (n + 1)) (RatFunc K),
        P ≠ 0 ∧ MvPolynomial.aeval (R := RatFunc K) f P = 0 ∧
          P.totalDegree = dMin ∧ (topSupp P).card = s) hcard_lt ⟨R, hR_ne, hR_ev, hR_deg, rfl⟩
  have hSP_eq : Shom P = MvPolynomial.C (a ^ dMin) * P := sub_eq_zero.mp hR_zero
  -- Expand `P` in `X_0` to obtain a nonconstant `Q ∈ K(t)[X_1..X_n]` with `a^m τ(Q) = a^w Q`.
  let proj := d4Proj (R := RatFunc K) (n := n)
  have hproj_fun_coeff : ∀ (k : ℕ) (G : MvPolynomial (Fin (n + 1)) (RatFunc K)) (δ : Fin n →₀ ℕ),
      (d4ProjFun k G).coeff δ = G.coeff (Finsupp.cons k δ) :=
    fun k G δ => d4_projFun_coeff k G δ
  have hproj_coeff : ∀ (k : ℕ) (G : MvPolynomial (Fin (n + 1)) (RatFunc K)) (δ : Fin n →₀ ℕ),
      (proj k G).coeff δ = G.coeff (Finsupp.cons k δ) :=
    fun k G δ => d4_proj_coeff k G δ
  have hproj_S : ∀ (k : ℕ) (G : MvPolynomial (Fin (n + 1)) (RatFunc K)),
      proj k (Shom G) = MvPolynomial.C (a ^ k) * τhom (proj k G) := by
    intro k G
    change d4Proj k (d4Shom σrf.toRingHom a bRF G) =
      MvPolynomial.C (a ^ k) * d4Tau σrf.toRingHom a bRF (d4Proj k G)
    exact d4_proj_S (R := RatFunc K) σrf.toRingHom a bRF k G
  have hPk_eq : ∀ k : ℕ, MvPolynomial.C (a ^ k) * τhom (proj k P) =
      MvPolynomial.C (a ^ dMin) * proj k P := fun k => by
    have := congr_arg (proj k) hSP_eq
    rw [hproj_S, show MvPolynomial.C (a ^ dMin) * P = (a ^ dMin) • P by
      rw [MvPolynomial.smul_eq_C_mul], map_smul] at this
    simpa [MvPolynomial.smul_eq_C_mul] using this
  -- Some `proj k P` is nonconstant (otherwise `P = c * X_0^dMin`, contradicting `f 0 ≠ 0`).
  have hex_nonconst : ∃ (m : ℕ) (Q : MvPolynomial (Fin n) (RatFunc K)),
      0 < Q.totalDegree ∧ MvPolynomial.C (a ^ m) * τhom Q = MvPolynomial.C (a ^ dMin) * Q := by
    by_contra hnone
    push Not at hnone
    have hconst : ∀ k : ℕ, (proj k P).totalDegree = 0 := fun k => by
      by_contra hpos
      exact hnone k (proj k P) (Nat.pos_of_ne_zero hpos) (hPk_eq k)
    have hP_mon : P = MvPolynomial.C (P.coeff (Finsupp.single 0 dMin)) * MvPolynomial.X 0 ^ dMin := by
      ext γ
      by_cases hγ : γ = Finsupp.single 0 dMin
      · subst hγ
        simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul]
      · simp only [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial, Finsupp.single_apply, if_neg (Ne.symm hγ), mul_zero]
        by_cases hc : P.coeff γ = 0
        · exact hc
        · exfalso
          let δ : Fin n →₀ ℕ := Finsupp.comapDomain Fin.succ γ (Fin.succ_injective n).injOn
          have hγ_cons : γ = Finsupp.cons (γ 0) δ := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [δ]
            · intro j; simp [δ, Finsupp.comapDomain_apply]
          have hδ_ne : δ ≠ 0 := by
            intro hδ0
            have hcons : γ = Finsupp.cons (γ 0) 0 := by
              conv_lhs => rw [hγ_cons]
              rw [hδ0]
            have hPγ0_ne : (proj (γ 0) P).coeff 0 ≠ 0 := by
              rw [hproj_coeff]
              change P.coeff (Finsupp.cons (γ 0) 0) ≠ 0
              rwa [← hcons]
            have hPγ0_C : proj (γ 0) P = MvPolynomial.C ((proj (γ 0) P).coeff 0) :=
              MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hconst (γ 0))
            have hwt := hPk_eq (γ 0)
            have hτC : ∀ r : RatFunc K, τhom (MvPolynomial.C r) = MvPolynomial.C (σrf r) :=
              fun r => by simp [τhom]
            rw [hPγ0_C, hτC, ← map_mul, ← map_mul] at hwt
            have hwt_rf : a ^ γ 0 * σrf ((proj (γ 0) P).coeff 0) =
                a ^ dMin * (proj (γ 0) P).coeff 0 :=
              MvPolynomial.C_injective _ _ hwt
            have hk_eq := (rf_weights_eq hPγ0_ne hwt_rf).1
            apply hγ
            rw [hcons, hk_eq]
            ext i; refine Fin.cases (by simp) (fun j => by simp) i
          have hmem : δ ∈ (proj (γ 0) P).support := by
            rw [MvPolynomial.mem_support_iff, hproj_coeff]
            rwa [← hγ_cons]
          have hdeg_pos : 0 < (proj (γ 0) P).totalDegree := by
            obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hδ_ne
            have hjmem : j ∈ δ.support := Finsupp.mem_support_iff.mpr hj
            have hsum_pos : 0 < δ.sum (fun _ k => k) :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
                (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjmem)
            exact lt_of_lt_of_le hsum_pos (MvPolynomial.le_totalDegree hmem)
          rw [hconst (γ 0)] at hdeg_pos
          exact lt_irrefl 0 hdeg_pos
    rw [hP_mon, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at hP_ev
    have hcoeff_ne : P.coeff (Finsupp.single 0 dMin) ≠ 0 := fun h0 => hP_ne (by rw [hP_mon, h0, map_zero, zero_mul])
    have hc_ne : algebraMap (RatFunc K) (LaurentSeries K) (P.coeff (Finsupp.single 0 dMin)) ≠ 0 :=
      fun h0 => hcoeff_ne ((RingHom.injective (algebraMap (RatFunc K) (LaurentSeries K)))
        (by rw [map_zero]; exact h0))
    exact (mul_ne_zero hc_ne (pow_ne_zero dMin hf0_ne)) hP_ev
  -- Pick nonconstant `Q` of minimal total degree with `a^m τ(Q) = a^w Q`.
  let dQ : ℕ := Nat.find (⟨hex_nonconst.choose_spec.choose.totalDegree,
    hex_nonconst.choose, hex_nonconst.choose_spec.choose,
    hex_nonconst.choose_spec.choose_spec.1, rfl,
    hex_nonconst.choose_spec.choose_spec.2⟩ :
    ∃ d, ∃ (m : ℕ) (Q : MvPolynomial (Fin n) (RatFunc K)),
      0 < Q.totalDegree ∧ Q.totalDegree = d ∧
        MvPolynomial.C (a ^ m) * τhom Q = MvPolynomial.C (a ^ dMin) * Q)
  obtain ⟨m₀, Q, hQ_pos, hQ_deg, hQ_eq⟩ := Nat.find_spec
    (⟨hex_nonconst.choose_spec.choose.totalDegree,
      hex_nonconst.choose, hex_nonconst.choose_spec.choose,
      hex_nonconst.choose_spec.choose_spec.1, rfl,
      hex_nonconst.choose_spec.choose_spec.2⟩ :
    ∃ d, ∃ (m : ℕ) (Q : MvPolynomial (Fin n) (RatFunc K)),
      0 < Q.totalDegree ∧ Q.totalDegree = d ∧
        MvPolynomial.C (a ^ m) * τhom Q = MvPolynomial.C (a ^ dMin) * Q)
  refine ⟨Q, m₀, dMin, hQ_pos, ?_, ?_⟩
  · dsimp only [φ, d4Tau, d4TauVal, d4BRF, τhom, τval, bRF, a, σrf] at hQ_eq ⊢
    exact hQ_eq
  · intro m Q' hpos hrel
    dsimp only [φ, d4Tau, d4TauVal, d4BRF, τhom, τval, bRF, a, σrf] at hrel ⊢
    by_contra hle
    have hlt : Q'.totalDegree < dQ := by
      have hle' : ¬ Q.totalDegree ≤ Q'.totalDegree := hle
      have hQd : dQ = Q.totalDegree := hQ_deg.symm
      omega
    exact Nat.find_min _ hlt ⟨m, Q', hpos, rfl, hrel⟩

/-- D4 helper: if the interior binomial coefficients of `δ` vanish in characteristic `p`,
then `δ` is a power of `p`. -/
private lemma d4_pow_of_choose_zero (δ : ℕ) (hδ_pos : 0 < δ)
    (hch_zero : ∀ j : ℕ, 0 < j → j < δ → (Nat.choose δ j : RatFunc K) = 0) :
    ∃ v : ℕ, δ = ringChar Fq ^ v := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  set p := ringChar Fq
  have hch_rf : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) p).mp inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) p).mp hch_rf
  haveI : CharP (RatFunc K) p :=
    (RingHom.charP_iff_charP (algebraMap K (RatFunc K)) p).mp inferInstance
  -- Use `Nat.Prime.dvd_choose_self` / factorization: if `δ` is not a power of `p`,
  -- write `δ = p^v * m` with `p ∤ m`, `m > 1`; then `p ∤ choose δ (p^v)` by Lucas.
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  refine ⟨δ.factorization p, ?_⟩
  by_contra hne
  let v := δ.factorization p
  have hdvd : p ^ v ∣ δ := Nat.ordProj_dvd δ p
  let m := δ / p ^ v
  have hδ_eq' : δ = p ^ v * m := (Nat.mul_div_cancel' hdvd).symm
  have hm_gt1 : 1 < m := by
    have hpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hδ_pos hdvd) (pow_pos hp_pos v)
    have hm_ne1 : m ≠ 1 := fun h1 => hne (by calc δ = p ^ v * m := hδ_eq'
      _ = p ^ v := by rw [h1, mul_one])
    omega
  have hpv_lt : p ^ v < δ := by
    calc p ^ v = p ^ v * 1 := (mul_one _).symm
      _ < p ^ v * m := Nat.mul_lt_mul_of_pos_left hm_gt1 (pow_pos hp_pos v)
      _ = δ := hδ_eq'.symm
  have hchoose0 : (Nat.choose δ (p ^ v) : RatFunc K) = 0 :=
    hch_zero (p ^ v) (pow_pos hp_pos v) hpv_lt
  have hpdvd : p ∣ Nat.choose δ (p ^ v) :=
    (CharP.cast_eq_zero_iff (RatFunc K) p _).mp hchoose0
  have hp_ndvd_m : ¬ p ∣ m := fun hpm => by
    have hord := Nat.ordCompl_dvd δ p
    exact Nat.not_dvd_ordCompl (Fact.out : Nat.Prime p) hδ_pos.ne' hpm
  -- Lucas: `choose (p^v * m) (p^v) ≡ m (mod p)`.
  have hlucas : ¬ p ∣ Nat.choose (p ^ v * m) (p ^ v) := by
    have hcoef : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ v * m)).coeff (p ^ v) =
        (Nat.choose (p ^ v * m) (p ^ v) : ZMod p) :=
      Polynomial.coeff_X_add_one_pow (ZMod p) (p ^ v * m) (p ^ v)
    have h1 : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ v * m)).coeff (p ^ v) =
        (m : ZMod p) := by
      rw [pow_mul, add_pow_char_pow, one_pow]
      have hsum : ((Polynomial.X ^ p ^ v + 1 : Polynomial (ZMod p)) ^ m) =
          ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : Polynomial (ZMod p)) *
            Polynomial.X ^ (p ^ v * k) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, ← pow_mul]; ring
      rw [hsum]
      have hcoeffsum : ((∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : Polynomial (ZMod p)) * Polynomial.X ^ (p ^ v * k)).coeff (p ^ v)) =
          ∑ k ∈ Finset.range (m + 1),
            (((Nat.choose m k : Polynomial (ZMod p)) * Polynomial.X ^ (p ^ v * k)).coeff (p ^ v)) := by
        simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [hcoeffsum, Finset.sum_eq_single 1]
      · simp [Polynomial.coeff_X_pow]
      · intro k _ hk
        simp [Polynomial.coeff_X_pow, show p ^ v ≠ p ^ v * k from fun heq =>
          hk (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos v) (by linarith))]
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    intro hdvd2
    have hzm2 : (Nat.choose (p ^ v * m) (p ^ v) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd2
    have hm0 : (m : ZMod p) = 0 := h1.symm.trans (hcoef.trans hzm2)
    exact (ZMod.natCast_eq_zero_iff m p).not.mpr hp_ndvd_m hm0
  exact hlucas (by rwa [hδ_eq'] at hpdvd)

/-- D4 helper: shape of the minimal `τ`-semi-invariant polynomial `Q`. -/
private lemma d4_shape {n : ℕ} (u : Fin n → K)
    (Q : MvPolynomial (Fin n) (RatFunc K)) (dMin m₀ : ℕ)
    (hQ_pos : 0 < Q.totalDegree)
    (hQ_eq : MvPolynomial.C ((aRF Fq K) ^ m₀) *
        (d4Tau (rfFrobD4 Fq K).toRingHom (aRF Fq K) (d4BRF (Fq := Fq) (K := K) u)) Q =
      MvPolynomial.C ((aRF Fq K) ^ dMin) * Q)
    (hQ_min : ∀ (m : ℕ) (Q' : MvPolynomial (Fin n) (RatFunc K)),
      0 < Q'.totalDegree →
      MvPolynomial.C ((aRF Fq K) ^ m) *
          (d4Tau (rfFrobD4 Fq K).toRingHom (aRF Fq K) (d4BRF (Fq := Fq) (K := K) u)) Q' =
        MvPolynomial.C ((aRF Fq K) ^ dMin) * Q' →
      Q.totalDegree ≤ Q'.totalDegree) :
    ∃ (δ v : ℕ) (cFq : Fin n → RatFunc Fq),
      0 < δ ∧ m₀ + δ = dMin ∧ δ = ringChar Fq ^ v ∧
      (∃ i, cFq i ≠ 0) ∧
      (∀ i, rfFrobD4 Fq K (constToRF Fq K (cFq i)) = constToRF Fq K (cFq i)) ∧
      Q = MvPolynomial.C (Q.coeff 0) +
        ∑ i : Fin n, MvPolynomial.C (constToRF Fq K (cFq i)) * (MvPolynomial.X i) ^ δ := by
  classical
  let σrf := rfFrobD4 Fq K
  let a := aRF Fq K
  let bRF : Fin n → RatFunc K := d4BRF (Fq := Fq) (K := K) u
  let τval : Fin n → MvPolynomial (Fin n) (RatFunc K) :=
    fun i => MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C (bRF i)
  let τhom : MvPolynomial (Fin n) (RatFunc K) →+* MvPolynomial (Fin n) (RatFunc K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp σrf.toRingHom) τval
  let dQ : ℕ := Q.totalDegree
  have hQ_deg : Q.totalDegree = dQ := rfl
  have ha_ne : a ≠ 0 := by simpa [a] using aRF_ne_zero (Fq := Fq) (K := K)
  have hQ_eqL : MvPolynomial.C (a ^ m₀) * τhom Q = MvPolynomial.C (a ^ dMin) * Q := by
    dsimp only [τhom, τval, d4Tau, d4TauVal, d4BRF, bRF, a, σrf] at hQ_eq ⊢
    exact hQ_eq
  -- Wait: use `hasseD` in variable `i` of order `j ≥ 1`.
  let hasseD (i : Fin n) (j : ℕ) (G : MvPolynomial (Fin n) (RatFunc K)) :
      MvPolynomial (Fin n) (RatFunc K) :=
    hasseDMv i j G
  have hhasseD_coeff : ∀ (i : Fin n) (j : ℕ) (G : MvPolynomial (Fin n) (RatFunc K)) (δ : Fin n →₀ ℕ),
      (hasseD i j G).coeff δ = (Nat.choose (δ i + j) j : RatFunc K) * G.coeff (δ + Finsupp.single i j) := by
    intro i j G δ
    exact hasseDMv_coeff (R := RatFunc K) i j G δ
  have hhasseD_deg_lt : ∀ (i : Fin n) (j : ℕ), 0 < j →
      hasseD i j Q = 0 ∨ (hasseD i j Q).totalDegree < dQ := fun i j hj => by
    by_cases h0 : hasseD i j Q = 0
    · exact Or.inl h0
    · right
      obtain ⟨δ, hδ, hδd⟩ := exists_mem_support_sum_eq_totalDegree h0
      rw [← hδd]
      have hQ_c_ne : Q.coeff (δ + Finsupp.single i j) ≠ 0 := by
        have hne := MvPolynomial.mem_support_iff.mp hδ
        rw [hhasseD_coeff] at hne
        exact right_ne_zero_of_mul hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hQ_c_ne)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index (by simp), hQ_deg] at hle
      omega
  -- Chain rule: `hasseD i j (τhom G) = a^j * τhom (hasseD i j G)`.
  have hhasseD_τ : ∀ (i : Fin n) (j : ℕ) (G : MvPolynomial (Fin n) (RatFunc K)),
      hasseD i j (τhom G) = MvPolynomial.C (a ^ j) * τhom (hasseD i j G) := by
    intro i j G
    have h := hasseDMv_linearMap (R := RatFunc K) i (aRF Fq K) bRF σrf.toRingHom G j
    dsimp only [hasseD, τhom, τval, d4Tau, d4TauVal, d4BRF, bRF, a, σrf] at h ⊢
    exact h
  -- From `hhasseD_τ`, every `hasseD i j Q` (`j ≥ 1`) satisfies `a^{m₀+j} τ(D) = a^dMin D`,
  -- hence is constant by minimality of `dQ`.
  have hD_const : ∀ (i : Fin n) (j : ℕ), 0 < j → (hasseD i j Q).totalDegree = 0 := fun i j hj => by
    rcases hhasseD_deg_lt i j hj with h0 | hlt
    · simp [h0]
    · by_contra hpos
      have hpos' : 0 < (hasseD i j Q).totalDegree := Nat.pos_of_ne_zero hpos
      have hDeq : MvPolynomial.C (a ^ (m₀ + j)) * τhom (hasseD i j Q) =
          MvPolynomial.C (a ^ dMin) * hasseD i j Q := by
        have := congr_arg (hasseD i j) hQ_eqL
        have hC_mul : ∀ (r : RatFunc K) G₁,
            hasseD i j (MvPolynomial.C r * G₁) = MvPolynomial.C r * hasseD i j G₁ := fun r G₁ => by
          ext δ; simp [hhasseD_coeff, MvPolynomial.coeff_C_mul]; ring
        rw [hC_mul, hC_mul, hhasseD_τ, ← mul_assoc, ← map_mul, ← pow_add] at this
        exact this
      have hDeq' : MvPolynomial.C (a ^ (m₀ + j)) *
            (d4Tau σrf.toRingHom a bRF) (hasseD i j Q) =
          MvPolynomial.C (a ^ dMin) * hasseD i j Q := by
        dsimp only [d4Tau, d4TauVal, d4BRF, τhom, τval, bRF, a, σrf] at hDeq ⊢
        exact hDeq
      exact (not_lt_of_ge (hQ_min (m₀ + j) (hasseD i j Q) hpos' hDeq')) hlt
  -- Since `Q` is nonconstant, some `hasseD i j Q` (`j ≥ 1`) is nonzero; this fixes `δ = dMin - m₀`.
  have hD_eq_C : ∀ (i : Fin n) (j : ℕ), 0 < j →
      hasseD i j Q = MvPolynomial.C ((hasseD i j Q).coeff 0) := fun i j hj =>
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hD_const i j hj)
  have hD_wt : ∀ (i : Fin n) (j : ℕ), 0 < j → (hasseD i j Q).coeff 0 ≠ 0 →
      m₀ + j = dMin ∧ σrf ((hasseD i j Q).coeff 0) = (hasseD i j Q).coeff 0 := fun i j hj hne => by
    have := congr_arg (hasseD i j) hQ_eqL
    have hC_mul : ∀ (r : RatFunc K) G₁,
        hasseD i j (MvPolynomial.C r * G₁) = MvPolynomial.C r * hasseD i j G₁ := fun r G₁ => by
      ext δ; simp [hhasseD_coeff, MvPolynomial.coeff_C_mul]; ring
    have hτC : ∀ r : RatFunc K, τhom (MvPolynomial.C r) = MvPolynomial.C (σrf r) :=
      fun r => by simp [τhom]
    rw [hC_mul, hC_mul, hhasseD_τ, ← mul_assoc, ← map_mul, ← pow_add,
      hD_eq_C i j hj, hτC, ← map_mul, ← map_mul] at this
    exact rf_weights_eq hne (MvPolynomial.C_injective _ _ this)
  have hex_D_ne : ∃ (i : Fin n) (j : ℕ), 0 < j ∧ (hasseD i j Q).coeff 0 ≠ 0 := by
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0] at hQ_pos
      simp at hQ_pos
    obtain ⟨γ, hγ, hγd⟩ := exists_mem_support_sum_eq_totalDegree hQ_ne
    have hγ_pos : 0 < γ.sum (fun _ k => k) := hγd ▸ hQ_pos
    obtain ⟨i, hi⟩ : ∃ i, 0 < γ i := by
      by_contra hnone; push Not at hnone
      have : γ.sum (fun _ k => k) = 0 := Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hnone k)
      omega
    refine ⟨i, γ i, hi, ?_⟩
    rw [hhasseD_coeff]
    have hQ_ne : Q.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    by_contra h0
    -- Actually `δ = γ - single i (γ i)` might be nonzero if `γ` is mixed!
    -- For a general `γ`, `hasseD i (γ i) Q` has nonzero coeff at `δ` (so `δ = 0` by `hD_const`).
    have hδ_supp : γ - Finsupp.single i (γ i) ∈ (hasseD i (γ i) Q).support := by
      rw [MvPolynomial.mem_support_iff, hhasseD_coeff]
      have hadd : (γ - Finsupp.single i (γ i)) + Finsupp.single i (γ i) = γ := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [Finsupp.single_apply, hki]
      rw [hadd]
      have hi0 : (γ - Finsupp.single i (γ i)) i = 0 := by simp
      rw [hi0, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
      exact hQ_ne
    have hδ_eq0 : γ - Finsupp.single i (γ i) = 0 := by
      rw [hD_eq_C i (γ i) hi] at hδ_supp
      have hmem := MvPolynomial.mem_support_iff.mp hδ_supp
      by_contra hne0
      apply hmem
      rw [MvPolynomial.coeff_C]
      simp [Ne.symm hne0]
    have hγ_single : γ = Finsupp.single i (γ i) := by
      ext k
      by_cases hki : k = i
      · subst hki; simp
      · have hk := congr_arg (fun g : Fin n →₀ ℕ => g k) hδ_eq0
        simpa [Finsupp.single_apply, hki] using hk
    rw [← hγ_single] at h0
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add] at h0
    rw [Nat.choose_self, Nat.cast_one, one_mul] at h0
    exact hQ_ne h0
  obtain ⟨i₀, δ, hδ_pos, hδ_ne⟩ := hex_D_ne
  have hδ_eq : m₀ + δ = dMin := (hD_wt i₀ δ hδ_pos hδ_ne).1
  -- Show `Q = C (Q.coeff 0) + ∑ i, C (c i) * X i ^ δ` with `c i = (hasseD i δ Q).coeff 0`.
  let cRF : Fin n → RatFunc K := fun i => (hasseD i δ Q).coeff 0
  have hcRF_fix : ∀ i, σrf (cRF i) = cRF i := fun i => by
    by_cases hci : cRF i = 0
    · simp [hci]
    · exact (hD_wt i δ hδ_pos hci).2
  have hc_fq : ∀ i, ∃ ci : RatFunc Fq, constToRF Fq K ci = cRF i :=
    fun i => rf_fixed_mem_const (hcRF_fix i)
  let cFq : Fin n → RatFunc Fq := fun i => (hc_fq i).choose
  have hcFq_eq : ∀ i, constToRF Fq K (cFq i) = cRF i := fun i => (hc_fq i).choose_spec
  have hQ_shape : Q = MvPolynomial.C (Q.coeff 0) +
      ∑ i : Fin n, MvPolynomial.C (cRF i) * (MvPolynomial.X i) ^ δ := by
    ext γ
    by_cases hγ0 : γ = 0
    · subst hγ0
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_zero fun i _ => by
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : (Finsupp.single i δ : Fin n →₀ ℕ) ≠ 0 := by
          intro h
          have := congr_arg (fun g : Fin n →₀ ℕ => g i) h
          simp at this
          omega
        simp [hne], add_zero]
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, if_neg (Ne.symm hγ0), zero_add,
        MvPolynomial.coeff_sum]
      by_cases hsingle : ∃ i : Fin n, γ = Finsupp.single i δ
      · obtain ⟨i, rfl⟩ := hsingle
        rw [Finset.sum_eq_single i]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          simp [cRF, hhasseD_coeff, Nat.choose_self]
        · intro j _ hj
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          have hne : (Finsupp.single j δ : Fin n →₀ ℕ) ≠ Finsupp.single i δ := by
            intro heq
            have hval := congr_arg (fun g : Fin n →₀ ℕ => g j) heq
            simp [Finsupp.single_apply, hj] at hval
            exact hδ_pos.ne' hval
          simp [hne]
        · intro hnm; exact absurd (Finset.mem_univ i) hnm
      · rw [Finset.sum_eq_zero fun i _ => by
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          have hne : (Finsupp.single i δ : Fin n →₀ ℕ) ≠ γ :=
            fun heq => hsingle ⟨i, heq.symm⟩
          simp [hne]]
        by_contra hQγ
        obtain ⟨i, hi⟩ : ∃ i, 0 < γ i := by
          by_contra hnone; push Not at hnone
          exact hγ0 (Finsupp.ext fun k => Nat.eq_zero_of_le_zero (hnone k))
        have hδ_supp : γ - Finsupp.single i (γ i) ∈ (hasseD i (γ i) Q).support := by
          rw [MvPolynomial.mem_support_iff, hhasseD_coeff]
          have hadd : (γ - Finsupp.single i (γ i)) + Finsupp.single i (γ i) = γ := by
            ext k
            by_cases hki : k = i
            · subst hki; simp
            · simp [Finsupp.single_apply, hki]
          rw [hadd, show (γ - Finsupp.single i (γ i)) i = 0 by simp, zero_add,
            Nat.choose_self, Nat.cast_one, one_mul]
          exact hQγ
        have hδ_eq0 : γ - Finsupp.single i (γ i) = 0 := by
          rw [hD_eq_C i (γ i) hi] at hδ_supp
          have hmem := MvPolynomial.mem_support_iff.mp hδ_supp
          by_contra hne0
          apply hmem
          rw [MvPolynomial.coeff_C]
          simp [Ne.symm hne0]
        have hγ_s : γ = Finsupp.single i (γ i) := by
          ext k
          by_cases hki : k = i
          · subst hki; simp
          · have hk := congr_arg (fun g : Fin n →₀ ℕ => g k) hδ_eq0
            simpa [Finsupp.single_apply, hki] using hk
        have hc_ne : (hasseD i (γ i) Q).coeff 0 ≠ 0 := by
          rw [hhasseD_coeff, zero_add, ← hγ_s, show (0 : Fin n →₀ ℕ) i = 0 from rfl, zero_add,
            Nat.choose_self, Nat.cast_one, one_mul]
          exact hQγ
        have hγi_eq : γ i = δ := by
          have := (hD_wt i (γ i) hi hc_ne).1; omega
        exact hsingle ⟨i, hγi_eq ▸ hγ_s⟩
  -- `δ` is a power of `p`.
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  set p := ringChar Fq
  have hch_rf : CharP (RatFunc Fq) p :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) p).mp inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) p).mp hch_rf
  haveI : CharP (RatFunc K) p :=
    (RingHom.charP_iff_charP (algebraMap K (RatFunc K)) p).mp inferInstance
  have hch_zero : ∀ j : ℕ, 0 < j → j < δ → (Nat.choose δ j : RatFunc K) = 0 := fun j hj hlt => by
    have h0 : (hasseD i₀ j Q).coeff 0 = 0 := by
      by_contra hne
      have := (hD_wt i₀ j hj hne).1; omega
    have hQδ := congr_arg (fun G => G.coeff (Finsupp.single i₀ (δ - j))) (hD_eq_C i₀ j hj)
    rw [hhasseD_coeff, show Finsupp.single i₀ (δ - j) + Finsupp.single i₀ j =
        Finsupp.single i₀ δ by rw [← Finsupp.single_add, Nat.sub_add_cancel hlt.le]] at hQδ
    have hne0 : Finsupp.single i₀ (δ - j) ≠ 0 := fun heq => by
      have := congr_arg (fun g : Fin n →₀ ℕ => g i₀) heq; simp at this; omega
    rw [MvPolynomial.coeff_C, if_neg hne0.symm] at hQδ
    have hQ_s_ne : Q.coeff (Finsupp.single i₀ δ) ≠ 0 := by
      simpa [hhasseD_coeff, Nat.choose_self] using hδ_ne
    rw [show (Finsupp.single i₀ (δ - j)) i₀ + j = δ by simp; omega] at hQδ
    exact (mul_eq_zero.mp hQδ).resolve_right hQ_s_ne
  obtain ⟨v, hv⟩ := d4_pow_of_choose_zero (Fq := Fq) (K := K) δ hδ_pos hch_zero
  refine ⟨δ, v, cFq, hδ_pos, hδ_eq, hv, ?_, ?_, ?_⟩
  · refine ⟨i₀, fun h0 => hδ_ne ?_⟩
    change cRF i₀ = 0
    rw [← hcFq_eq i₀]
    rw [h0, map_zero]
  · intro i
    rw [hcFq_eq i]
    exact hcRF_fix i
  · conv_lhs => rw [hQ_shape]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcFq_eq i]

set_option maxHeartbeats 4000000 in
private lemma d4_relation_exists {n : ℕ} (u : Fin n → K)
    (Q : MvPolynomial (Fin n) (RatFunc K)) (dMin m₀ : ℕ)
    (hQ_pos : 0 < Q.totalDegree)
    (hQ_eq : MvPolynomial.C ((aRF Fq K) ^ m₀) *
        (d4Tau (rfFrobD4 Fq K).toRingHom (aRF Fq K) (d4BRF (Fq := Fq) (K := K) u)) Q =
      MvPolynomial.C ((aRF Fq K) ^ dMin) * Q)
    (hQ_min : ∀ (m : ℕ) (Q' : MvPolynomial (Fin n) (RatFunc K)),
      0 < Q'.totalDegree →
      MvPolynomial.C ((aRF Fq K) ^ m) *
          (d4Tau (rfFrobD4 Fq K).toRingHom (aRF Fq K) (d4BRF (Fq := Fq) (K := K) u)) Q' =
        MvPolynomial.C ((aRF Fq K) ^ dMin) * Q' →
      Q.totalDegree ≤ Q'.totalDegree) :
    ∃ (c' : Fin n → RatFunc Fq) (g' : RatFunc K),
      (∃ i, c' i ≠ 0) ∧
      ∑ i : Fin n, constToRF Fq K (c' i) *
          algebraMap (Polynomial K) (RatFunc K)
            (Polynomial.C ((carlitzData (Fq := Fq) (K := K)).expVal (u i))) =
        rfFrobD4 Fq K g' - aRF Fq K * g' := by
  classical
  let σrf := rfFrobD4 Fq K
  let a := aRF Fq K
  let bRF : Fin n → RatFunc K := d4BRF (Fq := Fq) (K := K) u
  have ha_ne : a ≠ 0 := by simpa [a] using aRF_ne_zero (Fq := Fq) (K := K)
  obtain ⟨δ, v, cFq, hδ_pos, hδ_eq, hv, hc_ne, hfix, hshape⟩ :=
    d4_shape (Fq := Fq) (K := K) u Q dMin m₀ hQ_pos hQ_eq hQ_min
  let τval : Fin n → MvPolynomial (Fin n) (RatFunc K) :=
    fun i => MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C (bRF i)
  let τhom : MvPolynomial (Fin n) (RatFunc K) →+* MvPolynomial (Fin n) (RatFunc K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp σrf.toRingHom) τval
  have hQ_eqL : MvPolynomial.C (a ^ m₀) * τhom Q = MvPolynomial.C (a ^ dMin) * Q := by
    dsimp only [τhom, τval, d4Tau, d4TauVal, d4BRF, bRF, a, σrf] at hQ_eq ⊢
    exact hQ_eq
  -- Compare constant terms in `a^{m₀} τ(Q) = a^{dMin} Q`.
  have heval_shape : MvPolynomial.eval 0 (τhom Q) =
      σrf (Q.coeff 0) + ∑ i : Fin n, constToRF Fq K (cFq i) * (bRF i) ^ δ := by
    conv_lhs => rw [hshape]
    rw [map_add, map_sum,
      show τhom (MvPolynomial.C (Q.coeff 0)) = MvPolynomial.C (σrf (Q.coeff 0)) by simp [τhom],
      map_add, MvPolynomial.eval_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow,
      show τhom (MvPolynomial.C (constToRF Fq K (cFq i))) =
          MvPolynomial.C (σrf (constToRF Fq K (cFq i))) by simp [τhom],
      show τhom (MvPolynomial.X i) = τval i by simp [τhom],
      map_mul, MvPolynomial.eval_C, hfix i, map_pow]
    simp [τval]
  have hL : MvPolynomial.eval 0 (MvPolynomial.C (a ^ m₀) * τhom Q) =
      a ^ m₀ * (σrf (Q.coeff 0) + ∑ i : Fin n, constToRF Fq K (cFq i) * (bRF i) ^ δ) := by
    rw [map_mul, MvPolynomial.eval_C, heval_shape]
  have heval_Q0 : MvPolynomial.eval 0 Q = Q.coeff 0 := by
    conv_lhs => rw [hshape]
    rw [map_add, MvPolynomial.eval_C, map_sum,
      Finset.sum_eq_zero fun i _ => by simp [hδ_pos.ne'], add_zero]
  have hR : MvPolynomial.eval 0 (MvPolynomial.C (a ^ dMin) * Q) = a ^ dMin * Q.coeff 0 := by
    rw [map_mul, MvPolynomial.eval_C, heval_Q0]
  have hconst_eq : ∑ i : Fin n, constToRF Fq K (cFq i) * (bRF i) ^ (ringChar Fq ^ v) =
      σrf (-Q.coeff 0) - a ^ (ringChar Fq ^ v) * (-Q.coeff 0) := by
    have hev0 := congr_arg (MvPolynomial.eval 0) hQ_eqL
    rw [hL, hR, ← hδ_eq, pow_add, mul_assoc] at hev0
    have hcancel := mul_left_cancel₀ (pow_ne_zero m₀ ha_ne) hev0
    rw [hv] at hcancel
    rw [map_neg]
    have hsum : ∑ i : Fin n, constToRF Fq K (cFq i) * (bRF i) ^ ringChar Fq ^ v =
        a ^ ringChar Fq ^ v * Q.coeff 0 - σrf (Q.coeff 0) := by
      linear_combination hcancel
    rw [hsum]
    ring
  obtain ⟨c', g', ⟨i₁, hi₁⟩, hc'_eq⟩ := peel_p_pow (Fq := Fq) (K := K) bRF v cFq (-Q.coeff 0)
    hc_ne (by dsimp only [bRF, a, σrf]; exact hconst_eq)
  refine ⟨c', g', ⟨i₁, hi₁⟩, ?_⟩
  dsimp only [d4BRF, bRF, a, σrf] at hc'_eq ⊢
  exact hc'_eq

set_option maxHeartbeats 4000000 in
theorem zeroth_algebraicIndependent (π : K) (hπ : π ≠ 0)
    (hper : (carlitzData (Fq := Fq) (K := K)).expVal π = 0) {n : ℕ} (u : Fin n → K)
    (hli : LinearIndependent (RatFunc Fq) (Fin.cons π u : Fin (n + 1) → K)) :
    AlgebraicIndependent (RatFunc K)
      (fun i : Fin (n + 1) => (HahnSeries.ofPowerSeries ℤ K
        ((carlitzData (Fq := Fq) (K := K)).fSeries ((Fin.cons π u : Fin (n + 1) → K) i)) :
          LaurentSeries K)) := by
  classical
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  let φ := carlitzData (Fq := Fq) (K := K)
  let σrf := rfFrobD4 Fq K
  let σL := laurentFrobD4 Fq K
  let ι := algebraMap (RatFunc K) (LaurentSeries K)
  let a := aRF Fq K
  have ha_ne : a ≠ 0 := aRF_ne_zero
  let f : Fin (n + 1) → LaurentSeries K :=
    fun i => HahnSeries.ofPowerSeries ℤ K (φ.fSeries ((Fin.cons π u : Fin (n + 1) → K) i))
  let bRF : Fin n → RatFunc K :=
    fun i => algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (φ.expVal (u i)))
  have htel : ∀ w : K, coeffPow (Fintype.card Fq) (φ.fSeries w) =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * φ.fSeries w + PowerSeries.C (φ.expVal w) := by
    intro w
    have ht := φ.tel_series w
    have hsum : ∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j =
        coeffPow (Fintype.card Fq) (φ.fSeries w) := by
      have hG : φ.Gcol w ⟨0, Nat.one_pos⟩ = coeffPow (Fintype.card Fq) (φ.fSeries w) := by
        ext m; simp [DrinfeldData.Gcol, DrinfeldData.Q0, φ, carlitzData, coeffPow]
      rw [show (∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol w j) =
          PowerSeries.C (φ.κ 1) * φ.Gcol w ⟨0, Nat.one_pos⟩ from by
        change ∑ j : Fin 1, _ = _; rw [Fin.sum_univ_one]; rfl]
      rw [hG, show φ.κ 1 = 1 by simp [φ, carlitzData], map_one, one_mul]
    rw [hsum] at ht; exact eq_add_of_sub_eq ht.symm
  have hσf0 : σL (f 0) = ι a * f 0 := by
    change laurentFrobD4 Fq K (HahnSeries.ofPowerSeries ℤ K (φ.fSeries π)) = _
    rw [laurentFrobD4_ofPowerSeries, htel π, hper, map_zero, add_zero, map_mul]
    congr 1
    rw [show ι a = algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (theta Fq K))) from rfl,
      ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
    change _ = HahnSeries.ofPowerSeries ℤ K ((Polynomial.X - Polynomial.C (theta Fq K) : Polynomial K) : PowerSeries K)
    simp [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  have hσfi : ∀ i : Fin n, σL (f i.succ) = ι a * f i.succ + ι (bRF i) := fun i => by
    change laurentFrobD4 Fq K (HahnSeries.ofPowerSeries ℤ K (φ.fSeries (u i))) = _
    rw [laurentFrobD4_ofPowerSeries, htel (u i), map_add, map_mul]
    congr 1
    · congr 1
      rw [show ι a = algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (theta Fq K))) from rfl,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      change _ = HahnSeries.ofPowerSeries ℤ K ((Polynomial.X - Polynomial.C (theta Fq K) : Polynomial K) : PowerSeries K)
      simp [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
    · rw [show ι (bRF i) = algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (φ.expVal (u i)))) from rfl,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      change _ = HahnSeries.ofPowerSeries ℤ K ((Polynomial.C (φ.expVal (u i)) : Polynomial K) : PowerSeries K)
      simp [Polynomial.coe_C]
  -- `ω = f 0 ≠ 0` by `eq_zero_of_fSeries_rat`.
  have hf0_ne : f 0 ≠ 0 := fun h0 => hπ (eq_zero_of_fSeries_rat π 0 1 one_ne_zero (by
    have h1 : φ.fSeries π = 0 := HahnSeries.ofPowerSeries_injective (by
      rw [show HahnSeries.ofPowerSeries ℤ K (φ.fSeries π) = f 0 from rfl, h0, map_zero])
    rw [Polynomial.coe_one, one_mul, Polynomial.coe_zero]
    exact h1))
  -- Assume for contradiction that `f` is algebraically dependent over `K(t)`.
  by_contra hdep
  obtain ⟨Q, m₀, dMin, hQ_pos, hQ_eq, hQ_min⟩ :=
    d4_exists_minimal_Q (Fq := Fq) (K := K) π hπ hper u hli hdep
  obtain ⟨c', g', ⟨i₁, hi₁⟩, hc'_eq0⟩ :=
    d4_relation_exists (Fq := Fq) (K := K) u Q dMin m₀ hQ_pos hQ_eq hQ_min
  have hc'_eq : ∑ i : Fin n, constToRF Fq K (c' i) * bRF i =
      σrf g' - a * g' := by
    dsimp only [d4BRF, bRF, a, σrf] at hc'_eq0 ⊢
    exact hc'_eq0
  -- Set `Ψ = ∑ c'_i f_{u_i} - g'`; then `σ Ψ = a Ψ`, so `Ψ / ω ∈ 𝔽_q(t)` by D1b!
  let Ψ : LaurentSeries K :=
    (∑ i : Fin n, ι (constToRF Fq K (c' i)) * f i.succ) - ι g'
  have hLrf : ∀ r : RatFunc K, σL (ι r) = ι (σrf r) := fun r => laurentFrobD4_rf r
  have hσrfC : ∀ c : RatFunc Fq, σrf (constToRF Fq K c) = constToRF Fq K c := fun c => by
    dsimp only [σrf]
    exact rfFrobD4_constToRF c
  have hσΨ : σL Ψ = ι a * Ψ := by
    simp only [Ψ, map_sub, map_sum, map_mul, hLrf, hσrfC, hσfi]
    have hsum_eq : ∑ i : Fin n, ι (constToRF Fq K (c' i)) * (ι a * f i.succ + ι (bRF i)) =
        ι a * (∑ i : Fin n, ι (constToRF Fq K (c' i)) * f i.succ) +
          ι (∑ i : Fin n, constToRF Fq K (c' i) * bRF i) := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]; ring
    rw [hsum_eq, hc'_eq, map_sub, map_mul]; ring
  have hratio_fix : σL (Ψ / f 0) = Ψ / f 0 := by
    rw [map_div₀, hσΨ, hσf0, mul_div_mul_left _ _ (fun h0 => ha_ne ((RingHom.injective ι) (by rw [map_zero]; exact h0)))]
  have hratio_const : HasConstCoeffs (Fq := Fq) (Ψ / f 0) := fun z => by
    have := congr_arg (fun g : LaurentSeries K => g.coeff z) hratio_fix
    exact this
  -- `Ψ / f 0` is a quotient of restricted power series, so `IsConstRat` by D1b!
  have hc0 : IsConstRat (Fq := Fq) (-Ψ / f 0) := by
    have hconst_neg : HasConstCoeffs (Fq := Fq) (-Ψ / f 0) := fun z => by
      rw [neg_div, HahnSeries.coeff_neg]
      have hnegq : (-1 : K) ^ Fintype.card Fq = -1 := by
        let S := constSubfield (Fq := Fq) (K := K)
        exact S.neg_mem' S.one_mem'
      rw [show -(Ψ / f 0).coeff z = (-1 : K) * (Ψ / f 0).coeff z by ring,
        mul_pow, hnegq, hratio_const z]
    let FracR : Subfield (LaurentSeries K) :=
      { carrier := {g | ∃ a b : PowerSeries K, PowerSeries.IsRestricted 1 a ∧
          PowerSeries.IsRestricted 1 b ∧ b ≠ 0 ∧
          g * HahnSeries.ofPowerSeries ℤ K b = HahnSeries.ofPowerSeries ℤ K a}
        zero_mem' := ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
          one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, PowerSeries.isRestricted_one 1, PowerSeries.isRestricted_one 1,
          one_ne_zero, by simp⟩
        neg_mem' := fun ⟨a, b, ha, hb, hb0, hab⟩ =>
          ⟨-a, b, ha.neg, hb, hb0, by rw [neg_mul, hab, map_neg]⟩
        add_mem' := fun ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ =>
          ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, (ha₁.mul hb₂).add (ha₂.mul hb₁), hb₁.mul hb₂,
            mul_ne_zero hb₁0 hb₂0, by
              rw [map_mul, map_add, map_mul, map_mul, ← h₁, ← h₂]; ring⟩
        mul_mem' := fun ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ =>
          ⟨a₁ * a₂, b₁ * b₂, ha₁.mul ha₂, hb₁.mul hb₂, mul_ne_zero hb₁0 hb₂0, by
            rw [map_mul, map_mul, ← h₁, ← h₂]; ring⟩
        inv_mem' := fun {g} ⟨a, b, ha, hb, hb0, hab⟩ => by
          by_cases hg : g = 0
          · subst hg
            exact ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
              one_ne_zero, by simp⟩
          · have ha0 : a ≠ 0 := fun h0 => by
              rw [h0, map_zero] at hab
              have hbo : HahnSeries.ofPowerSeries ℤ K b ≠ 0 :=
                fun h => hb0 (HahnSeries.ofPowerSeries_injective (by
                  rw [h, (HahnSeries.ofPowerSeries ℤ K).map_zero]))
              exact (mul_eq_zero.mp hab).elim hg hbo
            refine ⟨b, a, hb, ha, ha0, ?_⟩
            rw [← hab, ← mul_assoc, inv_mul_cancel₀ hg, one_mul] }
    have hι_mem : ∀ r : RatFunc K, ι r ∈ FracR := by
      intro r
      have hpoly : ∀ P : Polynomial K, PowerSeries.IsRestricted 1 (P : PowerSeries K) := fun P => by
        rw [PowerSeries.isRestricted_iff']
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [Filter.eventually_gt_atTop P.natDegree] with m hm
        simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hm]
      obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
      have hq_ne_poly : q ≠ 0 := nonZeroDivisors.ne_zero hq
      have hq0 : (q : PowerSeries K) ≠ 0 := fun h0 => hq_ne_poly (by
        ext m; have := congrArg (PowerSeries.coeff m) h0; simpa [Polynomial.coeff_coe] using this)
      refine ⟨(p : PowerSeries K), (q : PowerSeries K), hpoly p, hpoly q, hq0, ?_⟩
      have hqp : ι (algebraMap (Polynomial K) (RatFunc K) q) =
          HahnSeries.ofPowerSeries ℤ K (q : PowerSeries K) := by
        rw [show ι = algebraMap (RatFunc K) (LaurentSeries K) from rfl,
          ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]; rfl
      have hpp : ι (algebraMap (Polynomial K) (RatFunc K) p) =
          HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K) := by
        rw [show ι = algebraMap (RatFunc K) (LaurentSeries K) from rfl,
          ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]; rfl
      have hq_ne : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
        fun h0 => hq_ne_poly (IsFractionRing.injective (Polynomial K) (RatFunc K)
          (by rw [map_zero]; exact h0))
      rw [← hqp, ← hpp, ← map_mul, div_mul_cancel₀ _ hq_ne]
    have hf_mem : ∀ i : Fin (n + 1), f i ∈ FracR := fun i => by
      refine ⟨φ.fSeries ((Fin.cons π u : Fin (n + 1) → K) i), 1,
        carlitz_fSeries_isRestricted_one (Fq := Fq) (K := K) _,
        PowerSeries.isRestricted_one 1, one_ne_zero, ?_⟩
      rw [map_one, mul_one]
    have hΨ_mem : Ψ ∈ FracR := by
      have hs : (∑ i : Fin n, ι (constToRF Fq K (c' i)) * f i.succ) ∈ FracR := by
        refine FracR.sum_mem fun i _ => ?_
        exact FracR.mul_mem (hι_mem _) (hf_mem i.succ)
      exact FracR.sub_mem hs (hι_mem g')
    have hneg_mem : -Ψ / f 0 ∈ FracR := by
      rw [div_eq_mul_inv]
      exact FracR.mul_mem (FracR.neg_mem hΨ_mem) (FracR.inv_mem (hf_mem 0))
    obtain ⟨a, b, ha, hb, hb0, hab⟩ := hneg_mem
    exact isConstRat_of_frac (Fq := Fq) (-Ψ / f 0) hconst_neg a b ha hb hb0 hab
  obtain ⟨P₀, R₀, hR₀, hP₀c, hR₀c, hR₀P₀⟩ := hc0
  obtain ⟨pF, hpF⟩ := lift_poly_fq P₀ hP₀c
  obtain ⟨rF, hrF⟩ := lift_poly_fq R₀ hR₀c
  have hrF_ne : rF ≠ 0 := fun h0 => hR₀ (by rw [← hrF, h0, Polynomial.map_zero])
  let c0 : RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq) pF /
    algebraMap (Polynomial Fq) (RatFunc Fq) rF
  -- Combine `c0 * f 0 + ∑ c'_i f_{u_i} = g'`, clear denominators in `𝔽_q[t]`, and apply `eq_zero_of_fSeries_rat`.
  let cAll : Fin (n + 1) → RatFunc Fq := Fin.cons c0 c'
  have hcAll_ne : ∃ i, cAll i ≠ 0 := ⟨i₁.succ, by simp [cAll, hi₁]⟩
  have hlin_rel : ∑ i : Fin (n + 1), ι (constToRF Fq K (cAll i)) * f i = ι g' := by
    rw [Fin.sum_univ_succ]
    have hc0_eq : ι (constToRF Fq K c0) * f 0 = -Ψ := by
      have hrF_rf : algebraMap (Polynomial Fq) (RatFunc Fq) rF ≠ 0 :=
        fun h0 => hrF_ne (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) (by rw [map_zero]; exact h0))
      have hR₀_os : HahnSeries.ofPowerSeries ℤ K (R₀ : PowerSeries K) ≠ 0 := by
        intro h0
        have hcast0 : (R₀ : PowerSeries K) = 0 :=
          HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) (by rw [h0, map_zero])
        exact hR₀ (by
          ext m
          have := congrArg (PowerSeries.coeff m) hcast0
          simpa [Polynomial.coeff_coe] using this)
      apply mul_left_cancel₀ hR₀_os
      have hc0_os : ι (constToRF Fq K c0) * HahnSeries.ofPowerSeries ℤ K (R₀ : PowerSeries K) =
          HahnSeries.ofPowerSeries ℤ K (P₀ : PowerSeries K) := by
        rw [show c0 = algebraMap (Polynomial Fq) (RatFunc Fq) pF /
            algebraMap (Polynomial Fq) (RatFunc Fq) rF from rfl,
          map_div₀, map_div₀, constToRF_poly, constToRF_poly, hpF, hrF]
        rw [show ι (algebraMap (Polynomial K) (RatFunc K) R₀) =
            HahnSeries.ofPowerSeries ℤ K (R₀ : PowerSeries K) by
          rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]; rfl]
        rw [show ι (algebraMap (Polynomial K) (RatFunc K) P₀) =
            HahnSeries.ofPowerSeries ℤ K (P₀ : PowerSeries K) by
          rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]; rfl]
        exact div_mul_cancel₀ _ hR₀_os
      rw [← mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ K (R₀ : PowerSeries K)),
        hc0_os, ← hR₀P₀, mul_assoc, div_mul_cancel₀ _ hf0_ne]
    simp only [cAll, Fin.cons_zero, Fin.cons_succ, hc0_eq, Ψ]; ring
  -- Clear denominators in `𝔽_q[t]`: get `qAll : Fin (n+1) → Polynomial Fq`, not all zero.
  let cNum : Fin (n + 1) → Polynomial Fq :=
    fun i => (IsFractionRing.div_surjective (A := Polynomial Fq) (cAll i)).choose
  let cDen : Fin (n + 1) → Polynomial Fq :=
    fun i => (IsFractionRing.div_surjective (A := Polynomial Fq) (cAll i)).choose_spec.choose
  have hcDen_ne : ∀ i, cDen i ≠ 0 := fun i =>
    nonZeroDivisors.ne_zero (IsFractionRing.div_surjective (A := Polynomial Fq) (cAll i)).choose_spec.choose_spec.1
  have hcAll_eq : ∀ i, cAll i = algebraMap (Polynomial Fq) (RatFunc Fq) (cNum i) /
      algebraMap (Polynomial Fq) (RatFunc Fq) (cDen i) := fun i =>
    (IsFractionRing.div_surjective (A := Polynomial Fq) (cAll i)).choose_spec.choose_spec.2.symm
  let D : Polynomial Fq := ∏ i : Fin (n + 1), cDen i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hcDen_ne i
  let qAll : Fin (n + 1) → Polynomial Fq :=
    fun i => cNum i * ∏ j ∈ Finset.univ.erase i, cDen j
  have hqAll_ne : ∃ i, qAll i ≠ 0 := by
    obtain ⟨i, hi⟩ := hcAll_ne
    refine ⟨i, mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => hcDen_ne j)⟩
    intro h0; apply hi; rw [hcAll_eq i, h0, map_zero, zero_div]
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  let w : K := ∑ i : Fin (n + 1),
    ((qAll i).map emb).eval (theta Fq K) * (Fin.cons π u : Fin (n + 1) → K) i
  -- Prove `fSeries w ∈ K(t)`, so `w = 0` by `eq_zero_of_fSeries_rat`.
  have hw0 : w = 0 := by
    let gRF : RatFunc K := constToRF Fq K (algebraMap (Polynomial Fq) (RatFunc Fq) D) * g'
    obtain ⟨pG, rG, hrG, hg_eq⟩ := IsFractionRing.div_surjective (A := Polynomial K) gRF
    have hrG_ne : rG ≠ 0 := nonZeroDivisors.ne_zero hrG
    let Dembed : Polynomial K := D.map emb
    have hDemb_rf : constToRF Fq K (algebraMap (Polynomial Fq) (RatFunc Fq) D) =
        algebraMap (Polynomial K) (RatFunc K) Dembed := by
      dsimp [Dembed, emb]
      exact constToRF_poly (Fq := Fq) (K := K) D
    have hι_poly (P : Polynomial K) :
        ι (algebraMap (Polynomial K) (RatFunc K) P) =
          HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K) := by
      rw [show ι = algebraMap (RatFunc K) (LaurentSeries K) from rfl,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      rfl
    have hcDen_rf_ne (i : Fin (n + 1)) :
        algebraMap (Polynomial Fq) (RatFunc Fq) (cDen i) ≠ 0 := by
      intro h0
      exact hcDen_ne i (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
        (by rw [map_zero]; exact h0))
    have hcD (i : Fin (n + 1)) :
        cAll i * algebraMap (Polynomial Fq) (RatFunc Fq) D =
          algebraMap (Polynomial Fq) (RatFunc Fq) (qAll i) := by
      rw [hcAll_eq i]
      have hDsplit : D = cDen i * ∏ j ∈ Finset.univ.erase i, cDen j := by
        dsimp [D]
        rw [← Finset.mul_prod_erase Finset.univ cDen (Finset.mem_univ i)]
      rw [hDsplit, map_mul, map_mul]
      field_simp [hcDen_rf_ne i]
    let T : PowerSeries K :=
      ∑ i : Fin (n + 1), ((qAll i).map emb : PowerSeries K) * φ.fSeries ((Fin.cons π u : Fin (n + 1) → K) i)
    have hscaled : HahnSeries.ofPowerSeries ℤ K T = ι gRF := by
      have hmul := congrArg (fun z : LaurentSeries K =>
        z * ι (algebraMap (Polynomial K) (RatFunc K) Dembed)) hlin_rel
      have hL : (∑ i : Fin (n + 1), ι (constToRF Fq K (cAll i)) * f i) *
          ι (algebraMap (Polynomial K) (RatFunc K) Dembed) =
          HahnSeries.ofPowerSeries ℤ K T := by
        rw [Finset.sum_mul]
        dsimp only [T]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        have hqconst : constToRF Fq K (algebraMap (Polynomial Fq) (RatFunc Fq) (qAll i)) =
            algebraMap (Polynomial K) (RatFunc K) ((qAll i).map emb) := by
          dsimp [emb]
          exact constToRF_poly (Fq := Fq) (K := K) (qAll i)
        have hterm : ι (constToRF Fq K (cAll i)) * f i *
            ι (algebraMap (Polynomial K) (RatFunc K) Dembed) =
            HahnSeries.ofPowerSeries ℤ K (((qAll i).map emb : Polynomial K) : PowerSeries K) *
              f i := by
          calc
            ι (constToRF Fq K (cAll i)) * f i *
                ι (algebraMap (Polynomial K) (RatFunc K) Dembed)
              = (ι (constToRF Fq K (cAll i)) *
                  ι (algebraMap (Polynomial K) (RatFunc K) Dembed)) * f i := by ring
            _ = ι (constToRF Fq K (cAll i) *
                  algebraMap (Polynomial K) (RatFunc K) Dembed) * f i := by rw [map_mul]
            _ = ι (constToRF Fq K (cAll i) *
                  constToRF Fq K (algebraMap (Polynomial Fq) (RatFunc Fq) D)) * f i := by
                rw [← hDemb_rf]
            _ = ι (constToRF Fq K (cAll i *
                  algebraMap (Polynomial Fq) (RatFunc Fq) D)) * f i := by
                rw [← map_mul (constToRF Fq K)]
            _ = ι (constToRF Fq K (algebraMap (Polynomial Fq) (RatFunc Fq) (qAll i))) * f i := by
                rw [hcD i]
            _ = HahnSeries.ofPowerSeries ℤ K
                  (((qAll i).map emb : Polynomial K) : PowerSeries K) * f i := by
                rw [hqconst, hι_poly ((qAll i).map emb)]
        rw [hterm]
      have hR : ι g' * ι (algebraMap (Polynomial K) (RatFunc K) Dembed) = ι gRF := by
        rw [← map_mul, mul_comm]
        congr 1
        dsimp [gRF]
        rw [hDemb_rf]
      rw [hL, hR] at hmul
      exact hmul
    have hmulT : (rG : PowerSeries K) * T = (pG : PowerSeries K) := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
      rw [map_mul]
      have hr_ne_laur : HahnSeries.ofPowerSeries ℤ K (rG : PowerSeries K) ≠ 0 := by
        intro h0
        have hcast0 : ((rG : Polynomial K) : PowerSeries K) = 0 :=
          HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) (by rw [h0, map_zero])
        exact hrG_ne (by
          ext m
          have := congr_arg (PowerSeries.coeff m) hcast0
          simpa [Polynomial.coeff_coe] using this)
      have hscaled_rat : HahnSeries.ofPowerSeries ℤ K T =
          HahnSeries.ofPowerSeries ℤ K (pG : PowerSeries K) /
            HahnSeries.ofPowerSeries ℤ K (rG : PowerSeries K) := by
        rw [hscaled, ← hg_eq, map_div₀, hι_poly pG, hι_poly rG]
      rw [hscaled_rat]
      field_simp [hr_ne_laur]
    have hfw_rat : ∃ P R : Polynomial K, R ≠ 0 ∧ (R : PowerSeries K) * φ.fSeries w = (P : PowerSeries K) := by
      have hsub : ∀ i : Fin (n + 1), ∃ Pi : Polynomial K,
          ((qAll i).map emb : PowerSeries K) * φ.fSeries ((Fin.cons π u : Fin (n + 1) → K) i) -
            φ.fSeries (((qAll i).map emb).eval (theta Fq K) * (Fin.cons π u : Fin (n + 1) → K) i) =
            (Pi : PowerSeries K) := fun i => carlitz_fSeries_poly_sub (qAll i) ((Fin.cons π u : Fin (n + 1) → K) i)
      let Pdiff : Polynomial K := ∑ i : Fin (n + 1), (hsub i).choose
      have hfw_eq : φ.fSeries w = T - (Pdiff : PowerSeries K) := by
        have hadd_sum : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → K),
            φ.fSeries (∑ i ∈ s, g i) = ∑ i ∈ s, φ.fSeries (g i) := fun s g => by
          induction s using Finset.induction_on with
          | empty =>
            ext b
            have hQ0 : φ.Q0 ≠ 0 := by
              dsimp [DrinfeldData.Q0, φ, carlitzData]
              simp [Fintype.card_ne_zero]
            have hterm : ∀ m : ℕ, φ.funCoeff b m * (0 : K) ^ φ.Q0 ^ m = 0 := fun m => by
              rw [zero_pow (pow_ne_zero m hQ0), mul_zero]
            simp [DrinfeldData.fSeries, addConst, hterm]
          | insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, carlitz_fSeries_add, ih]
        rw [show w = ∑ i : Fin (n + 1), ((qAll i).map emb).eval (theta Fq K) * (Fin.cons π u : Fin (n + 1) → K) i from rfl,
          hadd_sum, show (Pdiff : PowerSeries K) = ∑ i : Fin (n + 1), ((hsub i).choose : PowerSeries K) by
            ext m
            simp [Pdiff, Polynomial.coeff_coe, Finset.sum_apply], ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (hsub i).choose_spec]; ring
      refine ⟨pG - rG * Pdiff, rG, hrG_ne, ?_⟩
      rw [hfw_eq, mul_sub, hmulT, Polynomial.coe_sub, Polynomial.coe_mul]
    obtain ⟨P, R, hR, hPR⟩ := hfw_rat
    exact eq_zero_of_fSeries_rat w P R hR hPR
  -- Convert `w = 0` into a nontrivial `RatFunc Fq`-linear relation on `Fin.cons π u`.
  have hrel : ∑ i : Fin (n + 1), algebraMap (Polynomial Fq) (RatFunc Fq) (qAll i) •
      (Fin.cons π u : Fin (n + 1) → K) i = 0 := by
    convert hw0 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    congr 1
    induction (qAll i) using Polynomial.induction_on' with
    | add p q ihp ihq => simp [Polynomial.map_add, Polynomial.eval_add, ihp, ihq]
    | monomial k a =>
      rw [RatFunc.algebraMap_monomial, Polynomial.map_monomial, Polynomial.eval_monomial,
        map_mul, map_pow]
      rw [show algebraMap (RatFunc Fq) K (RatFunc.C a) = emb a by rfl,
        show algebraMap (RatFunc Fq) K RatFunc.X = theta Fq K by rfl]
  obtain ⟨i, hi⟩ := hqAll_ne
  have h0 := (Fintype.linearIndependent_iff.mp hli)
    (fun j => algebraMap (Polynomial Fq) (RatFunc Fq) (qAll j)) hrel i
  exact hi (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) (by rw [map_zero]; exact h0))

/-- D5. Logarithmic coordinates: for `N ≥ 1` and `1 ≤ m ≤ N` with `p ∤ m`, `W_m` is the
coefficient of `ε^m` in `ε J_N(ω)'/J_N(ω)` (computed in `K((t))[ε]/(ε^{N+1})`). Here given
explicitly: `W_m = ∑` over the expansion of `log`-derivative, defined through the power series
`ω(t + ε)`; frozen as the coefficient sequence of `ε · ∂_ε log ω(t+ε)`. -/
noncomputable def logCoord (ω : PowerSeries K) (m : ℕ) : LaurentSeries K :=
  -- `ω(t+ε) = ∑_a 𝒟^{[a]}ω ε^a`; `ε ∂_ε log` of it, coefficient of `ε^m`, as a Laurent series
  -- (well defined since `ω ≠ 0` gives a unit in `K((t))[[ε]]`); defined by the recursion
  -- `W_m = m·ω_m/ω_0 - ∑_{0<i<m} (ω_i/ω_0) W_{m-i}` with `ω_i = 𝒟^{[i]} ω`.
  Nat.strongRecOn m fun m IH =>
    if m = 0 then 0 else
      ((m : K) • HahnSeries.ofPowerSeries ℤ K (hasseT m ω)) / HahnSeries.ofPowerSeries ℤ K ω -
        ∑ i ∈ (Finset.range m).attach,
          if hi : 0 < i.1 then
            (HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) / HahnSeries.ofPowerSeries ℤ K ω) *
              IH (m - i.1) (by have := Finset.mem_range.mp i.2; omega)
          else 0


/-! ### Helpers for D5 (`logCoord_frob`) -/

private lemma d5_pow_card_add (a b : K) :
    (a + b) ^ Fintype.card Fq = a ^ Fintype.card Fq + b ^ Fintype.card Fq := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  rw [hk, add_pow_char_pow]

private noncomputable def d5_qPowRingHom : K →+* K where
  toFun x := x ^ Fintype.card Fq
  map_one' := one_pow _
  map_mul' := fun _ _ => mul_pow _ _ _
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' := d5_pow_card_add (Fq := Fq) (K := K)

private lemma d5_map_eq_ringHom (f : LaurentSeries K) :
    f.map (qPowZeroHom Fq) = f.map (d5_qPowRingHom (Fq := Fq) (K := K)) := rfl

private lemma d5_laurent_map_mul (f g : LaurentSeries K) :
    (f * g).map (qPowZeroHom Fq) =
      f.map (qPowZeroHom Fq) * g.map (qPowZeroHom Fq) := by
  rw [d5_map_eq_ringHom (f * g), d5_map_eq_ringHom f, d5_map_eq_ringHom g]
  exact HahnSeries.map_mul (d5_qPowRingHom (Fq := Fq) (K := K)).toNonUnitalRingHom

private lemma d5_laurent_map_add (f g : LaurentSeries K) :
    (f + g).map (qPowZeroHom Fq) =
      f.map (qPowZeroHom Fq) + g.map (qPowZeroHom Fq) := by
  rw [d5_map_eq_ringHom (f + g), d5_map_eq_ringHom f, d5_map_eq_ringHom g]
  exact HahnSeries.map_add (d5_qPowRingHom (Fq := Fq) (K := K)).toAddMonoidHom

private noncomputable def d5_frobL : LaurentSeries K →+* LaurentSeries K where
  toFun f := f.map (qPowZeroHom Fq)
  map_zero' := by ext z; simp [HahnSeries.map_coeff]
  map_one' := by
    rw [d5_map_eq_ringHom (1 : LaurentSeries K)]
    exact HahnSeries.map_one (d5_qPowRingHom (Fq := Fq) (K := K)).toMonoidWithZeroHom
  map_add' := d5_laurent_map_add (Fq := Fq) (K := K)
  map_mul' := d5_laurent_map_mul (Fq := Fq) (K := K)

private lemma d5_natCast_pow_card_eq (m : ℕ) : (m : K) ^ Fintype.card Fq = (m : K) := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  rw [hk, ← iterateFrobenius_def, map_natCast]

private lemma d5_map_qPow_hasseT (a : ℕ) (f : PowerSeries K) :
    (HahnSeries.ofPowerSeries ℤ K (hasseT a f)).map (qPowZeroHom Fq) =
      HahnSeries.ofPowerSeries ℤ K (hasseT a (coeffPow (Fintype.card Fq) f)) := by
  ext z
  cases z with
  | ofNat b =>
    change ((HahnSeries.ofPowerSeries ℤ K (hasseT a f)).coeff (b : ℤ)) ^ Fintype.card Fq =
      (HahnSeries.ofPowerSeries ℤ K (hasseT a (coeffPow (Fintype.card Fq) f))).coeff (b : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      coeff_hasseT, coeff_hasseT, mul_pow, d5_natCast_pow_card_eq (Fq := Fq) (K := K)]
    simp [coeffPow]
  | negSucc b =>
    have hnotin : Int.negSucc b ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
      rintro ⟨j, hj⟩
      change (j : ℤ) = Int.negSucc b at hj
      omega
    change ((HahnSeries.ofPowerSeries ℤ K (hasseT a f)).coeff (Int.negSucc b)) ^ Fintype.card Fq =
      (HahnSeries.ofPowerSeries ℤ K (hasseT a (coeffPow (Fintype.card Fq) f))).coeff (Int.negSucc b)
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range hnotin, HahnSeries.embDomain_of_notMem_range hnotin,
      zero_pow Fintype.card_ne_zero]

private lemma d5_hasseT_linear (θ c : K) (f : PowerSeries K) :
    (hasseT 0 ((PowerSeries.X - PowerSeries.C θ) * f + PowerSeries.C c) =
      (PowerSeries.X - PowerSeries.C θ) * hasseT 0 f + PowerSeries.C c) ∧
    (∀ k : ℕ, hasseT (k + 1) ((PowerSeries.X - PowerSeries.C θ) * f + PowerSeries.C c) =
      (PowerSeries.X - PowerSeries.C θ) * hasseT (k + 1) f + hasseT k f) := by
  have hadd : ∀ (a : ℕ) (g₁ g₂ : PowerSeries K), hasseT a (g₁ + g₂) = hasseT a g₁ + hasseT a g₂ :=
    fun a g₁ g₂ => by ext b; simp [mul_add]
  have h0 : ∀ g : PowerSeries K, hasseT 0 g = g := fun g => by ext b; simp
  have hC : ∀ k : ℕ, hasseT (k + 1) (PowerSeries.C c) = 0 := fun k => by
    ext b; rw [coeff_hasseT, PowerSeries.coeff_C, ite_eq_right (by omega), mul_zero, map_zero]
  have hlin0 : hasseT 0 (PowerSeries.X - PowerSeries.C θ : PowerSeries K) =
      PowerSeries.X - PowerSeries.C θ := h0 _
  have hlin1 : hasseT 1 (PowerSeries.X - PowerSeries.C θ : PowerSeries K) = 1 := by
    ext b
    rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero b), sub_zero, PowerSeries.coeff_one]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  have hlin_ge2 : ∀ j : ℕ, hasseT (j + 2) (PowerSeries.X - PowerSeries.C θ : PowerSeries K) = 0 := by
    intro j; ext b
    rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero, map_zero]
  refine ⟨by rw [h0, h0], fun k => ?_⟩
  rw [hadd, hC, add_zero, hasseT_mul, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range k,
      hasseT (1 + (j + 1)) (PowerSeries.X - PowerSeries.C θ) *
        hasseT (k + 1 - (1 + (j + 1))) f = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [show 1 + (j + 1) = j + 2 by omega, hlin_ge2, zero_mul]
  simp only [htail, add_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_right, hlin0, hlin1,
    one_mul, add_comm]

private lemma d5_hasseT_zero (f : PowerSeries K) : hasseT 0 f = f := by
  ext b; simp [coeff_hasseT]

private lemma d5_logCoord_rec (ω : PowerSeries K) (m : ℕ) (hm : 1 ≤ m) :
    logCoord ω m = ((m : K) • HahnSeries.ofPowerSeries ℤ K (hasseT m ω)) /
        HahnSeries.ofPowerSeries ℤ K ω -
        ∑ i ∈ (Finset.range m).attach,
          if hi : 0 < i.1 then
            (HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) /
                HahnSeries.ofPowerSeries ℤ K ω) * logCoord ω (m - i.1) else 0 := by
  unfold logCoord
  rw [Nat.strongRecOn_eq]
  simp [show m ≠ 0 by omega]

private lemma d5_sum_range_attach_ite (m : ℕ) (g : ℕ → LaurentSeries K) :
    (∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then g i.1 else 0) =
      ∑ i ∈ Finset.Ico 1 m, g i := by
  have hsa := Finset.sum_attach (Finset.range m)
    (fun i : ℕ => if hi : 0 < i then g i else 0)
  rw [hsa]
  have hfilter : ∑ i ∈ Finset.range m, (if hi : 0 < i then g i else 0) =
      ∑ i ∈ (Finset.range m).filter (1 ≤ ·), g i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 1 ≤ i
    · have hpos : 0 < i := by omega
      simp [hi, hpos]
    · have hpos : ¬ 0 < i := by omega
      simp [hi, hpos]
  rw [hfilter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · intro h; exact ⟨h.2, h.1⟩
  · intro h; exact ⟨h.2, h.1⟩

private lemma d5_hasseT_linear_period (ω : PowerSeries K)
    (htel : coeffPow (Fintype.card Fq) ω =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * ω) :
    (HahnSeries.ofPowerSeries ℤ K (hasseT 0 ω)).map (qPowZeroHom Fq) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)) *
        HahnSeries.ofPowerSeries ℤ K (hasseT 0 ω) ∧
    (∀ k : ℕ, (HahnSeries.ofPowerSeries ℤ K (hasseT (k + 1) ω)).map (qPowZeroHom Fq) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)) *
        HahnSeries.ofPowerSeries ℤ K (hasseT (k + 1) ω) +
        HahnSeries.ofPowerSeries ℤ K (hasseT k ω)) := by
  have hlin := d5_hasseT_linear (K := K) (theta Fq K) 0 ω
  simp only [map_zero, add_zero] at hlin
  refine ⟨?_, fun k => ?_⟩
  · rw [d5_map_qPow_hasseT, htel, hlin.1, map_mul]
  · rw [d5_map_qPow_hasseT, htel, hlin.2 k, map_add, map_mul]

private lemma d5_a_ne_zero :
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)) ≠ 0 := by
  intro h0
  have hP : (PowerSeries.X - PowerSeries.C (theta Fq K) : PowerSeries K) ≠ 0 := by
    intro h
    have := congrArg (fun f : PowerSeries K => PowerSeries.coeff 1 f) h
    simp at this
  have h0' : HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)) =
      HahnSeries.ofPowerSeries ℤ K (0 : PowerSeries K) := by
    rw [map_zero]
    exact h0
  exact hP (HahnSeries.ofPowerSeries_injective h0')


private lemma d5_tel_period (π : K)
    (hper : (carlitzData (Fq := Fq) (K := K)).expVal π = 0) :
    coeffPow (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).fSeries π) =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) *
        (carlitzData (Fq := Fq) (K := K)).fSeries π := by
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  set φ := carlitzData (Fq := Fq) (K := K)
  have ht := φ.tel_series π
  have hsum : (∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol π j) =
      coeffPow (Fintype.card Fq) (φ.fSeries π) := by
    have hG : φ.Gcol π ⟨0, Nat.one_pos⟩ = coeffPow (Fintype.card Fq) (φ.fSeries π) := by
      ext m
      simp [DrinfeldData.Gcol, DrinfeldData.Q0, φ, carlitzData, coeffPow]
    rw [show (∑ j : Fin φ.r, PowerSeries.C (φ.κ (j.1 + 1)) * φ.Gcol π j) =
        PowerSeries.C (φ.κ 1) * φ.Gcol π ⟨0, Nat.one_pos⟩ from by
      change ∑ j : Fin 1, _ = _
      rw [Fin.sum_univ_one]; rfl]
    rw [hG, show φ.κ 1 = 1 by simp [φ, carlitzData], map_one, one_mul]
  rw [hsum, hper, map_zero, sub_zero] at ht
  exact ht.symm

private lemma d5_logCoord_frob_aux (ω : PowerSeries K)
    (htel : coeffPow (Fintype.card Fq) ω =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * ω)
    (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (logCoord ω m).map (qPowZeroHom Fq) =
      logCoord ω m + (-1 : LaurentSeries K) ^ (m - 1) *
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)))⁻¹ ^ m := by
  classical
  let H : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
  let aθ : LaurentSeries K := H (PowerSeries.X - PowerSeries.C (theta Fq K))
  let A0 : LaurentSeries K := H ω
  let A : ℕ → LaurentSeries K := fun i => H (hasseT i ω)
  let B : ℕ → LaurentSeries K := fun i => A i / A0
  have hA0_eq_A : A0 = A 0 := by
    simp [A0, A, d5_hasseT_zero]
  have hA0_ne : A0 ≠ 0 := by
    intro h0
    apply hω
    have h0' : HahnSeries.ofPowerSeries ℤ K ω =
        HahnSeries.ofPowerSeries ℤ K (0 : PowerSeries K) := by
      rw [map_zero]
      exact h0
    exact HahnSeries.ofPowerSeries_injective h0'
  have ha_ne : aθ ≠ 0 := by
    simpa [aθ, H] using d5_a_ne_zero (Fq := Fq) (K := K)
  let c : LaurentSeries K := aθ⁻¹
  have hB0 : B 0 = 1 := by
    simp [B, ← hA0_eq_A, hA0_ne]
  have hlin := d5_hasseT_linear_period (Fq := Fq) (K := K) ω htel
  have hlin0 : (H ω).map (qPowZeroHom Fq) = aθ * H ω := by
    simpa [H, aθ, d5_hasseT_zero] using hlin.1
  have hlinS (k : ℕ) : (H (hasseT (k + 1) ω)).map (qPowZeroHom Fq) =
      aθ * H (hasseT (k + 1) ω) + H (hasseT k ω) := by
    simpa [H, aθ] using hlin.2 k
  have hf0 : d5_frobL (Fq := Fq) (K := K) A0 = aθ * A0 := by
    simpa [d5_frobL, A0, H] using hlin0
  have hfA (k : ℕ) : d5_frobL (Fq := Fq) (K := K) (A (k + 1)) = aθ * A (k + 1) + A k := by
    simpa [d5_frobL, A, H] using hlinS k
  have hfB (k : ℕ) : d5_frobL (Fq := Fq) (K := K) (B (k + 1)) = B (k + 1) + c * B k := by
    change d5_frobL (Fq := Fq) (K := K) (A (k + 1) / A0) = A (k + 1) / A0 + aθ⁻¹ * (A k / A0)
    rw [map_div₀, hfA k, hf0]
    field_simp [hA0_ne, ha_ne]
  have hWrec (n : ℕ) (hn : 1 ≤ n) :
      logCoord ω n = (n : K) • B n - ∑ i ∈ Finset.Ico 1 n, B i * logCoord ω (n - i) := by
    rw [d5_logCoord_rec ω n hn]
    have hsmul : ((n : K) • H (hasseT n ω)) / H ω = (n : K) • B n := by
      simp only [B, A, A0, H, div_eq_mul_inv]
      rw [← HahnSeries.C_mul_eq_smul]
      conv_rhs => rw [← HahnSeries.C_mul_eq_smul]
      ring
    have hsum : (∑ i ∈ (Finset.range n).attach,
        if hi : 0 < i.1 then
          (H (hasseT i.1 ω) / H ω) * logCoord ω (n - i.1) else 0)
        = ∑ i ∈ Finset.Ico 1 n, B i * logCoord ω (n - i) := by
      calc (∑ i ∈ (Finset.range n).attach,
          if hi : 0 < i.1 then
            (H (hasseT i.1 ω) / H ω) * logCoord ω (n - i.1) else 0)
          = ∑ i ∈ Finset.Ico 1 n,
              (H (hasseT i ω) / H ω) * logCoord ω (n - i) := by
            simpa using d5_sum_range_attach_ite n
              (fun i => (H (hasseT i ω) / H ω) * logCoord ω (n - i))
        _ = ∑ i ∈ Finset.Ico 1 n, B i * logCoord ω (n - i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rfl
    rw [hsmul, hsum]
  let Bs : PowerSeries (LaurentSeries K) := PowerSeries.mk B
  let Ws : PowerSeries (LaurentSeries K) := PowerSeries.mk (fun n => logCoord ω n)
  have hW0 : logCoord ω 0 = 0 := by
    unfold logCoord
    rw [Nat.strongRecOn_eq]
    simp
  have hBcoeff (n : ℕ) : PowerSeries.coeff n Bs = B n := by simp [Bs]
  have hWcoeff (n : ℕ) : PowerSeries.coeff n Ws = logCoord ω n := by simp [Ws]
  have hBsW : Bs * Ws = PowerSeries.X * PowerSeries.derivative Bs := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i Bs * PowerSeries.coeff j Ws)]
    simp_rw [hBcoeff, hWcoeff]
    rcases n with _ | k
    · simp [hW0, PowerSeries.coeff_zero_X_mul]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hBcoeff]
      rw [Finset.sum_range_succ]
      simp [hW0]
      rw [Finset.sum_range_succ']
      simp [hB0]
      have hIco : (∑ x ∈ Finset.range k, B (x + 1) * logCoord ω (k - x))
          = ∑ i ∈ Finset.Ico 1 (k + 1), B i * logCoord ω (k + 1 - i) := by
        rw [Finset.sum_Ico_eq_sum_range
          (f := fun i => B i * logCoord ω (k + 1 - i)) 1 (k + 1)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hadd : 1 + x = x + 1 := by omega
        have harg : k + 1 - (x + 1) = k - x := by omega
        rw [hadd, harg]
      rw [hIco, hWrec (k + 1) (by omega)]
      rw [show (∑ i ∈ Finset.Ico 1 (k + 1), B i * logCoord ω (k + 1 - i)) +
          (((k + 1 : ℕ) : K) • B (k + 1) -
            ∑ i ∈ Finset.Ico 1 (k + 1), B i * logCoord ω (k + 1 - i)) =
          ((k + 1 : ℕ) : K) • B (k + 1) by ring]
      rw [show ((k + 1 : ℕ) : K) • B (k + 1) =
          B (k + 1) * (((k + 1 : ℕ) : LaurentSeries K)) by
        rw [← HahnSeries.C_mul_eq_smul, HahnSeries.C_eq_algebraMap, map_natCast, mul_comm]]
      simp
  have hderiv_map : ∀ f : PowerSeries (LaurentSeries K),
      PowerSeries.derivative (f.map (d5_frobL (Fq := Fq) (K := K))) =
        (PowerSeries.derivative f).map (d5_frobL (Fq := Fq) (K := K)) := by
    intro f
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_map, PowerSeries.coeff_map,
      PowerSeries.coeff_derivative, map_mul]
    rw [show d5_frobL (Fq := Fq) (K := K) ((n : LaurentSeries K) + 1) =
        (n : LaurentSeries K) + 1 by
      rw [map_add, map_one, map_natCast]]
  have hσBs : Bs.map (d5_frobL (Fq := Fq) (K := K)) =
      (1 + PowerSeries.C c * PowerSeries.X) * Bs := by
    refine PowerSeries.ext fun n => ?_
    rcases n with _ | k
    · rw [PowerSeries.coeff_map, hBcoeff, hB0, map_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      have hcc : PowerSeries.constantCoeff (1 + PowerSeries.C c * PowerSeries.X) = 1 := by simp
      rw [hcc, one_mul]
      rw [show PowerSeries.constantCoeff Bs = B 0 from by simp [Bs], hB0]
    · rw [PowerSeries.coeff_map, hBcoeff, hfB k]
      rw [show (1 + PowerSeries.C c * PowerSeries.X) * Bs =
          Bs + PowerSeries.C c * (PowerSeries.X * Bs) by ring]
      simp [hBcoeff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
  have hmap : (Bs.map (d5_frobL (Fq := Fq) (K := K))) *
      (Ws.map (d5_frobL (Fq := Fq) (K := K))) =
      PowerSeries.X * PowerSeries.derivative (Bs.map (d5_frobL (Fq := Fq) (K := K))) := by
    have h := congrArg (PowerSeries.map (d5_frobL (Fq := Fq) (K := K))) hBsW
    simpa [map_mul, PowerSeries.map_X, hderiv_map] using h
  have hderiv_one : PowerSeries.derivative
      (1 + PowerSeries.C c * PowerSeries.X : PowerSeries (LaurentSeries K)) =
      PowerSeries.C c := by
    rw [map_add, PowerSeries.derivative_one, zero_add, PowerSeries.derivative_C_mul_X]
  have hfac : PowerSeries.derivative
      ((1 + PowerSeries.C c * PowerSeries.X) * Bs) =
      PowerSeries.C c * Bs +
        (1 + PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative Bs := by
    calc PowerSeries.derivative ((1 + PowerSeries.C c * PowerSeries.X) * Bs)
        = (1 + PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative Bs +
            Bs * PowerSeries.derivative (1 + PowerSeries.C c * PowerSeries.X) := by
          simpa [smul_eq_mul] using (PowerSeries.derivative).leibniz
            (1 + PowerSeries.C c * PowerSeries.X) Bs
      _ = PowerSeries.C c * Bs +
            (1 + PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative Bs := by
          rw [hderiv_one]
          ring
  have h1 : (1 + PowerSeries.C c * PowerSeries.X) * Bs *
      (Ws.map (d5_frobL (Fq := Fq) (K := K))) =
      PowerSeries.X * PowerSeries.derivative
        ((1 + PowerSeries.C c * PowerSeries.X) * Bs) := by
    rw [← hσBs]
    exact hmap
  have hcomb : ((1 + PowerSeries.C c * PowerSeries.X) * Bs) *
      (Ws.map (d5_frobL (Fq := Fq) (K := K))) =
      (PowerSeries.C c * PowerSeries.X +
        (1 + PowerSeries.C c * PowerSeries.X) * Ws) * Bs := by
    rw [h1, hfac]
    have hbw : PowerSeries.X * PowerSeries.derivative Bs = Bs * Ws := hBsW.symm
    calc PowerSeries.X * (PowerSeries.C c * Bs +
          (1 + PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative Bs)
        = PowerSeries.C c * (PowerSeries.X * Bs) +
          (1 + PowerSeries.C c * PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative Bs) := by
            ring
      _ = PowerSeries.C c * (PowerSeries.X * Bs) +
          (1 + PowerSeries.C c * PowerSeries.X) * (Bs * Ws) := by rw [hbw]
      _ = (PowerSeries.C c * PowerSeries.X +
          (1 + PowerSeries.C c * PowerSeries.X) * Ws) * Bs := by ring
  have hBsconst : PowerSeries.constantCoeff Bs ≠ 0 := by
    rw [PowerSeries.constantCoeff_mk, hB0]
    exact one_ne_zero
  have hBsmul : Bs * Bs⁻¹ = 1 := PowerSeries.mul_inv_cancel Bs hBsconst
  have hcancel : (1 + PowerSeries.C c * PowerSeries.X) *
      (Ws.map (d5_frobL (Fq := Fq) (K := K))) =
      PowerSeries.C c * PowerSeries.X +
        (1 + PowerSeries.C c * PowerSeries.X) * Ws := by
    calc (1 + PowerSeries.C c * PowerSeries.X) *
          (Ws.map (d5_frobL (Fq := Fq) (K := K)))
        = ((1 + PowerSeries.C c * PowerSeries.X) *
            (Ws.map (d5_frobL (Fq := Fq) (K := K)))) * 1 := (mul_one _).symm
      _ = ((1 + PowerSeries.C c * PowerSeries.X) *
            (Ws.map (d5_frobL (Fq := Fq) (K := K)))) * (Bs * Bs⁻¹) := by rw [hBsmul]
      _ = ((1 + PowerSeries.C c * PowerSeries.X) * Bs *
            (Ws.map (d5_frobL (Fq := Fq) (K := K)))) * Bs⁻¹ := by ring
      _ = ((PowerSeries.C c * PowerSeries.X +
            (1 + PowerSeries.C c * PowerSeries.X) * Ws) * Bs) * Bs⁻¹ := by rw [hcomb]
      _ = (PowerSeries.C c * PowerSeries.X +
            (1 + PowerSeries.C c * PowerSeries.X) * Ws) * (Bs * Bs⁻¹) := by ring
      _ = (PowerSeries.C c * PowerSeries.X +
            (1 + PowerSeries.C c * PowerSeries.X) * Ws) * 1 := by rw [hBsmul]
      _ = PowerSeries.C c * PowerSeries.X +
            (1 + PowerSeries.C c * PowerSeries.X) * Ws := mul_one _
  have hDelta : (1 + PowerSeries.C c * PowerSeries.X) *
      (Ws.map (d5_frobL (Fq := Fq) (K := K)) - Ws) =
      PowerSeries.C c * PowerSeries.X := by
    rw [mul_sub, hcancel]
    ring
  -- coefficient relation
  have hD0 : d5_frobL (Fq := Fq) (K := K) (logCoord ω 0) - logCoord ω 0 = 0 := by
    rw [hW0]
    simp
  have hcoeff (n : ℕ) (hn : 1 ≤ n) :
      PowerSeries.coeff n ((1 + PowerSeries.C c * PowerSeries.X) *
        (Ws.map (d5_frobL (Fq := Fq) (K := K)) - Ws)) =
        (d5_frobL (Fq := Fq) (K := K) (logCoord ω n) - logCoord ω n) +
          c * (d5_frobL (Fq := Fq) (K := K) (logCoord ω (n - 1)) -
            logCoord ω (n - 1)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [show (1 + PowerSeries.C c * PowerSeries.X) *
        (Ws.map (d5_frobL (Fq := Fq) (K := K)) - Ws) =
        (Ws.map (d5_frobL (Fq := Fq) (K := K)) - Ws) +
          PowerSeries.C c * (PowerSeries.X *
            (Ws.map (d5_frobL (Fq := Fq) (K := K)) - Ws)) by ring]
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_map, hWcoeff]
  have hDrec (n : ℕ) (hn : 1 ≤ n) :
      (d5_frobL (Fq := Fq) (K := K) (logCoord ω n) - logCoord ω n) +
        c * (d5_frobL (Fq := Fq) (K := K) (logCoord ω (n - 1)) - logCoord ω (n - 1)) =
        if n = 1 then c else 0 := by
    have h := congrArg (fun f : PowerSeries (LaurentSeries K) =>
      PowerSeries.coeff n f) hDelta
    rw [hcoeff n hn] at h
    have hrhs : PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X) =
        if n = 1 then c else 0 := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · simp [hn1]
    rw [hrhs] at h
    exact h
  -- now prove target by induction
  have hDtarget : ∀ n : ℕ, 1 ≤ n →
      d5_frobL (Fq := Fq) (K := K) (logCoord ω n) - logCoord ω n =
        (-1 : LaurentSeries K) ^ (n - 1) * c ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · have hn1 : n = 1 := by omega
        subst hn1
        have h := hDrec 1 (by omega)
        simp [hD0] at h
        simpa using h
      · have hn2 : 2 ≤ n := hge
        have h := hDrec n (by omega)
        have hn1 : n ≠ 1 := by omega
        rw [if_neg hn1] at h
        have hprev := ih (n - 1) (by omega) (by omega)
        have hsub : n - 1 - 1 = n - 2 := by omega
        rw [hprev, hsub] at h
        have hpow : -((-1 : LaurentSeries K) ^ (n - 2) * c ^ (n - 1) * c) =
            (-1 : LaurentSeries K) ^ (n - 1) * c ^ n := by
          have hneg : (-1 : LaurentSeries K) ^ (n - 1) =
              (-1 : LaurentSeries K) ^ (n - 2) * (-1) := by
            rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
          have hc1 : c ^ (n - 1) = c ^ (n - 2) * c := by
            rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
          have hc2 : c ^ (n - 2) * c * c = c ^ n := by
            rw [← pow_succ c (n - 2), ← pow_succ c ((n - 2) + 1)]
            congr 1
            omega
          rw [hneg, hc1, ← hc2]
          ring
        -- h: D n + c * ( (-1)^(n-2) c^(n-1)) =0
        have h2 : c * ((-1 : LaurentSeries K) ^ (n - 2) * c ^ (n - 1)) =
            ((-1 : LaurentSeries K) ^ (n - 2) * c ^ (n - 1) * c) := by ring
        rw [h2] at h
        have hD : d5_frobL (Fq := Fq) (K := K) (logCoord ω n) - logCoord ω n =
            -((-1 : LaurentSeries K) ^ (n - 2) * c ^ (n - 1) * c) := by
          exact eq_neg_of_add_eq_zero_left h
        rw [hD, hpow]
  have hfinal := hDtarget m hm
  -- target is map = logCoord + (-1)^(m-1) * aθ⁻¹^m
  have hmap_eq : (logCoord ω m).map (qPowZeroHom Fq) = d5_frobL (Fq := Fq) (K := K) (logCoord ω m) := rfl
  rw [hmap_eq]
  rw [sub_eq_iff_eq_add] at hfinal
  rw [add_comm] at hfinal
  exact hfinal


/-- D5 (eq. `ghost`). `σ W_m = W_m + d_m` with `d_m = (-1)^{m-1} (t - θ)^{-m}` (`𝓡 = {1}`),
where `σ` raises Laurent coefficients to the `q`-th power. -/
theorem logCoord_frob (π : K) (hπ : π ≠ 0)
    (hper : (carlitzData (Fq := Fq) (K := K)).expVal π = 0) (m : ℕ) (hm : 1 ≤ m) :
    (logCoord ((carlitzData (Fq := Fq) (K := K)).fSeries π) m).map (qPowZeroHom Fq) =
      logCoord ((carlitzData (Fq := Fq) (K := K)).fSeries π) m +
        (-1) ^ (m - 1) * (HahnSeries.ofPowerSeries ℤ K
          (PowerSeries.X - PowerSeries.C (theta Fq K)))⁻¹ ^ m := by
  classical
  let φ := carlitzData (Fq := Fq) (K := K)
  let ω : PowerSeries K := φ.fSeries π
  have htel : coeffPow (Fintype.card Fq) ω =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * ω := by
    simpa [φ, ω] using d5_tel_period (Fq := Fq) (K := K) π hper
  have hω : ω ≠ 0 := by
    intro h0
    apply hπ
    refine eq_zero_of_fSeries_rat (Fq := Fq) (K := K) π 0 1 one_ne_zero ?_
    have hφ : (carlitzData (Fq := Fq) (K := K)).fSeries π = 0 := by
      simpa [φ, ω] using h0
    simp [hφ]
  simpa [φ, ω] using d5_logCoord_frob_aux (Fq := Fq) (K := K) ω htel hω m hm

noncomputable section
namespace D6a
open HahnSeries

abbrev XL (K : Type*) [Field K] : LaurentSeries K := HahnSeries.single 1 1

def shiftHom (α : K) : Polynomial K →ₐ[K] LaurentSeries K :=
  Polynomial.aeval (algebraMap K (LaurentSeries K) α + XL K)

lemma shiftHom_eq_comp (α : K) (P : Polynomial K) :
    shiftHom α P = Polynomial.aeval (XL K) (P.comp (Polynomial.C α + Polynomial.X)) := by
  unfold shiftHom
  rw [Polynomial.aeval_comp]
  congr 1
  ext <;> simp [Polynomial.aeval_X, Polynomial.aeval_C]

lemma aeval_XL_eq (Q : Polynomial K) :
    Polynomial.aeval (XL K) Q = ofPowerSeries ℤ K (Q : PowerSeries K) := by
  induction Q using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.coe_C, ofPowerSeries_C, Polynomial.aeval_C]
    exact LaurentSeries.algebraMap_apply K a
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      map_mul, map_pow, ofPowerSeries_C, ofPowerSeries_X, Polynomial.aeval_mul,
      Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.aeval_X]
    rw [LaurentSeries.algebraMap_apply K a]

lemma ofPS_coeff_neg (h : PowerSeries K) (n : ℤ) (hn : n < 0) :
    (ofPowerSeries ℤ K h).coeff n = 0 := by
  rw [ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, hk⟩
  have : (k : ℤ) = n := hk
  omega

lemma comp_shift_ne_zero (α : K) {P : Polynomial K} (hP : P ≠ 0) :
    P.comp (Polynomial.C α + Polynomial.X) ≠ 0 := by
  intro h
  apply hP
  have : P = (P.comp (Polynomial.C α + Polynomial.X)).comp (Polynomial.X - Polynomial.C α) := by
    simp [Polynomial.comp_assoc]
  rw [this, h]
  simp

lemma shiftHom_ne_zero (α : K) {P : Polynomial K} (hP : P ≠ 0) : shiftHom α P ≠ 0 := by
  rw [shiftHom_eq_comp, aeval_XL_eq]
  intro h
  apply comp_shift_ne_zero α hP
  have := ofPowerSeries_injective (h.trans (map_zero _).symm)
  exact_mod_cast this

/-- The expansion at `α`: a field embedding `RatFunc K → K⸨X⸩`, `t ↦ α + u`. -/
def psi (α : K) : RatFunc K →ₐ[K] LaurentSeries K :=
  RatFunc.liftAlgHom (shiftHom α) (fun P hP => by
    rw [Submonoid.mem_comap]
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (shiftHom_ne_zero α (nonZeroDivisors.ne_zero hP)))

lemma psi_div (α : K) (P R : Polynomial K) :
    psi α (algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) R) =
      shiftHom α P / shiftHom α R := by
  unfold psi
  rw [RatFunc.liftAlgHom_apply_div]

lemma constantCoeff_coe' (Q : Polynomial K) :
    PowerSeries.constantCoeff (Q : PowerSeries K) = Q.coeff 0 := by
  simp

/-- Regularity: for `R(α) ≠ 0` the expansion of `P/R` is a power series with the expected
constant term. -/
lemma psi_div_reg (α : K) (P R : Polynomial K) (hR : R.eval α ≠ 0) :
    ∃ h : PowerSeries K, psi α (algebraMap (Polynomial K) (RatFunc K) P /
        algebraMap (Polynomial K) (RatFunc K) R) = ofPowerSeries ℤ K h ∧
      PowerSeries.constantCoeff h = P.eval α / R.eval α := by
  set a : Polynomial K := P.comp (Polynomial.C α + Polynomial.X)
  set b : Polynomial K := R.comp (Polynomial.C α + Polynomial.X)
  have hb0 : PowerSeries.constantCoeff (b : PowerSeries K) ≠ 0 := by
    rw [constantCoeff_coe', Polynomial.coeff_zero_eq_eval_zero]
    simpa [b, Polynomial.eval_comp] using hR
  refine ⟨(a : PowerSeries K) * (b : PowerSeries K)⁻¹, ?_, ?_⟩
  · have hinv : ofPowerSeries ℤ K ((b : PowerSeries K)⁻¹) = (ofPowerSeries ℤ K (b : PowerSeries K))⁻¹ := by
      refine (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← map_mul, PowerSeries.mul_inv_cancel _ hb0, map_one]
    rw [psi_div, shiftHom_eq_comp, shiftHom_eq_comp, aeval_XL_eq, aeval_XL_eq, map_mul, hinv,
      div_eq_mul_inv]
  · simp [a, b, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_coe',
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, div_eq_mul_inv]


/-! Frobenius layer -/

/-- coefficientwise ring endomorphism of Laurent series induced by `φ` -/
def frobRH (φ : K →+* K) : LaurentSeries K →+* LaurentSeries K where
  toFun f := f.map φ
  map_zero' := by
    ext z
    show ((0 : LaurentSeries K).map φ).coeff z = 0
    simp
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_add' := fun f g => HahnSeries.map_add φ.toAddMonoidHom
  map_mul' := fun f g => HahnSeries.map_mul φ.toNonUnitalRingHom

lemma frobRH_coeff (φ : K →+* K) (f : LaurentSeries K) (n : ℤ) :
    (frobRH φ f).coeff n = φ (f.coeff n) := by
  show (f.map φ).coeff n = φ (f.coeff n)
  rfl

lemma frobRH_ofPS (φ : K →+* K) (h : PowerSeries K) :
    frobRH φ (ofPowerSeries ℤ K h) = ofPowerSeries ℤ K (PowerSeries.map φ h) := by
  ext n
  rw [frobRH_coeff]
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
  · rw [ofPS_coeff_neg _ _ (by omega), ofPS_coeff_neg _ _ (by omega), map_zero]

lemma frobRH_shiftHom (φ : K →+* K) (α : K) (P : Polynomial K) :
    frobRH φ (shiftHom α P) = shiftHom (φ α) (P.map φ) := by
  rw [shiftHom_eq_comp, shiftHom_eq_comp, aeval_XL_eq, aeval_XL_eq, frobRH_ofPS,
    ← Polynomial.polynomial_map_coe, Polynomial.map_comp]
  simp


/-! RatFunc-level compatibility -/

lemma algebraMap_poly_laurent (P : Polynomial K) :
    algebraMap (RatFunc K) (LaurentSeries K) (algebraMap (Polynomial K) (RatFunc K) P) =
      ofPowerSeries ℤ K (P : PowerSeries K) := by
  rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  change HahnSeries.ofPowerSeries ℤ K ((P : Polynomial K) : PowerSeries K) = _
  rfl

/-- the Frobenius twist of a rational function, coefficientwise on the numerator and
denominator -/
noncomputable def sigT (φ : K →+* K) (hφ : Function.Injective φ) : RatFunc K →* RatFunc K :=
  RatFunc.map (Polynomial.mapRingHom φ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective φ hφ))

lemma sigT_div (φ : K →+* K) (hφ : Function.Injective φ) (P R : Polynomial K) :
    sigT φ hφ (algebraMap (Polynomial K) (RatFunc K) P / algebraMap (Polynomial K) (RatFunc K) R)
      = algebraMap (Polynomial K) (RatFunc K) (P.map φ) /
          algebraMap (Polynomial K) (RatFunc K) (R.map φ) := by
  unfold sigT
  rw [RatFunc.map_apply_div]
  rfl

lemma frobRH_psi_div (φ : K →+* K) (α : K) (P R : Polynomial K) :
    frobRH φ (psi α (algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) R)) =
      psi (φ α) (algebraMap (Polynomial K) (RatFunc K) (P.map φ) /
        algebraMap (Polynomial K) (RatFunc K) (R.map φ)) := by
  rw [psi_div, psi_div, map_div₀, frobRH_shiftHom, frobRH_shiftHom]


/-! Orbit layer: `α_ℓ = σ^ℓ θ` where `σ = φ` is the `q`-power Frobenius -/

section Orbit

/-- the `q`-power Frobenius as a ring automorphism -/
def sAut (φ : K →+* K) (hbij : Function.Bijective φ) : RingAut K :=
  RingEquiv.ofBijective φ hbij

lemma sAut_apply (φ : K →+* K) (hbij : Function.Bijective φ) (x : K) :
    sAut φ hbij x = φ x := rfl

/-- the orbit `α_ℓ = σ^ℓ θ`, `ℓ ∈ ℤ` -/
def alphaOrb (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K) (ℓ : ℤ) : K :=
  ((sAut φ hbij) ^ ℓ) θ

lemma alphaOrb_zero (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K) :
    alphaOrb φ hbij θ 0 = θ := by
  simp [alphaOrb]

lemma alphaOrb_succ (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K) (ℓ : ℤ) :
    alphaOrb φ hbij θ (ℓ + 1) = φ (alphaOrb φ hbij θ ℓ) := by
  have hc : (sAut φ hbij) ^ ℓ * sAut φ hbij = sAut φ hbij * (sAut φ hbij) ^ ℓ :=
    ((Commute.refl (sAut φ hbij)).zpow_left ℓ).eq
  have := congrArg (fun f : RingAut K => f θ) hc
  unfold alphaOrb
  rw [zpow_add_one]
  rw [← sAut_apply φ hbij]
  exact this

lemma alphaOrb_natAdd (φ : K →+* K) (hbij : Function.Bijective φ) (q : ℕ)
    (hφq : ∀ x, φ x = x ^ q) (θ : K) (ℓ : ℤ) (n : ℕ) :
    alphaOrb φ hbij θ (ℓ + n) = (alphaOrb φ hbij θ ℓ) ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ℓ + ((n + 1 : ℕ) : ℤ) = (ℓ + n) + 1 by push_cast; ring, alphaOrb_succ, ih,
      hφq, ← pow_mul, pow_succ]

lemma alphaOrb_ne_zero (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K) (hθ0 : θ ≠ 0)
    (ℓ : ℤ) : alphaOrb φ hbij θ ℓ ≠ 0 := by
  unfold alphaOrb
  intro h
  have : ((sAut φ hbij) ^ ℓ) θ = 0 := h
  rw [map_eq_zero_iff _ (RingEquiv.injective _)] at this
  exact hθ0 this

/-- The orbit is injective: `α_m = α_n` forces `m = n`, since `θ` is not a root of unity. -/
lemma alphaOrb_lt_ne (φ : K →+* K) (hbij : Function.Bijective φ) (q : ℕ) (hq : 2 ≤ q)
    (hφq : ∀ x, φ x = x ^ q) (θ : K) (hθ0 : θ ≠ 0) (hθ : ∀ N : ℕ, 1 ≤ N → θ ^ N ≠ 1)
    (m n : ℤ) (hmn : m < n) : alphaOrb φ hbij θ m ≠ alphaOrb φ hbij θ n := by
  intro heq
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hnk : alphaOrb φ hbij θ n = (alphaOrb φ hbij θ m) ^ (q ^ k) := by
    rw [hk, alphaOrb_natAdd φ hbij q hφq]
  set x := alphaOrb φ hbij θ m with hx
  have hx0 : x ≠ 0 := alphaOrb_ne_zero φ hbij θ hθ0 m
  have hqk : 2 ≤ q ^ k := le_trans hq (Nat.le_self_pow (by omega) q)
  have hxpow : x ^ (q ^ k - 1) = 1 := by
    apply mul_left_cancel₀ hx0
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), ← hnk]
    exact heq.symm
  -- transport back to `θ` by `σ^{-m}`
  have hback : (sAut φ hbij ^ (-m)) x = θ := by
    rw [hx]
    unfold alphaOrb
    show ((sAut φ hbij) ^ (-m) * (sAut φ hbij) ^ m) θ = θ
    rw [← zpow_add, neg_add_cancel, zpow_zero]
    rfl
  have hθN : θ ^ (q ^ k - 1) = 1 := by
    rw [← hback, ← map_pow, hxpow, map_one]
  exact hθ (q ^ k - 1) (by omega) hθN

lemma eval_map_fix (φ : K →+* K) (P : Polynomial K) (hP : P.map φ = P) (x : K) :
    φ (P.eval x) = P.eval (φ x) := by
  conv_rhs => rw [← hP]
  simp [Polynomial.eval_map]

/-- A nonzero polynomial with coefficients fixed by `φ` does not vanish on the orbit. -/
lemma const_poly_eval_orbit_ne_zero (φ : K →+* K) (hbij : Function.Bijective φ) (q : ℕ)
    (hq : 2 ≤ q) (hφq : ∀ x, φ x = x ^ q) (θ : K) (hθ0 : θ ≠ 0)
    (hθ : ∀ N : ℕ, 1 ≤ N → θ ^ N ≠ 1) (P : Polynomial K) (hP : P ≠ 0)
    (hPc : P.map φ = P) (ℓ : ℤ) : P.eval (alphaOrb φ hbij θ ℓ) ≠ 0 := by
  intro h0
  have key : ∀ j : ℕ, P.eval (alphaOrb φ hbij θ (ℓ + j)) = 0 := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [show ℓ + ((j + 1 : ℕ) : ℤ) = (ℓ + j) + 1 by push_cast; ring, alphaOrb_succ,
        ← eval_map_fix φ P hPc, ih, map_zero]
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun j : ℕ => alphaOrb φ hbij θ (ℓ + j))
  · intro i j hij
    have h1 : (ℓ + (i : ℤ)) = ℓ + (j : ℤ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact alphaOrb_lt_ne φ hbij q hq hφq θ hθ0 hθ _ _ h hij
      · exact alphaOrb_lt_ne φ hbij q hq hφq θ hθ0 hθ _ _ h hij.symm
    exact_mod_cast (by omega : i = j)
  · intro j
    exact key j

end Orbit


/-! Core layer -/

section Core

/-- `D = (t - θ)^{-1}` in `K(t)` -/
def Dinv (θ : K) : RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C θ))⁻¹

lemma Dinv_eq (θ : K) : Dinv θ = algebraMap (Polynomial K) (RatFunc K) 1 /
    algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C θ) := by
  rw [Dinv, map_one, one_div]

lemma psi_Dinv_mem (θ α : K) (hα : α ≠ θ) :
    psi α (Dinv θ) ∈ (ofPowerSeries ℤ K).range := by
  have hne : (Polynomial.X - Polynomial.C θ : Polynomial K).eval α ≠ 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr hα
  obtain ⟨h, hh, -⟩ := psi_div_reg α 1 _ hne
  rw [Dinv_eq, hh]
  exact ⟨h, rfl⟩

lemma psi_Dinv_theta (θ : K) : psi θ (Dinv θ) = (XL K)⁻¹ := by
  rw [Dinv_eq, psi_div, shiftHom_eq_comp, shiftHom_eq_comp]
  simp [one_div]

lemma XL_inv_pow (k : ℕ) : (XL K)⁻¹ ^ k = HahnSeries.single (-(k : ℤ)) (1 : K) := by
  rw [RatFunc.single_zpow (-(k : ℤ)), zpow_neg, zpow_natCast, inv_pow]

lemma ofPS_coeff_zero_int (h : PowerSeries K) :
    (ofPowerSeries ℤ K h).coeff 0 = PowerSeries.constantCoeff h := by
  have := ofPowerSeries_apply_coeff (Γ := ℤ) h 0
  simpa using this

lemma coeff_theta_term (h : PowerSeries K) (s : K) (k M : ℕ) :
    ((ofPowerSeries ℤ K h) * algebraMap K (LaurentSeries K) s * (XL K)⁻¹ ^ k).coeff
        (-(M : ℤ)) = (ofPowerSeries ℤ K h).coeff ((k : ℤ) - M) * s := by
  rw [XL_inv_pow, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    show (-(M : ℤ)) = (-(M : ℤ) + k) + (-(k : ℤ)) by ring, HahnSeries.coeff_mul_single_add,
    HahnSeries.coeff_mul_single_zero, mul_one]
  congr 2
  ring

/-- the sign `(-1)^n` is fixed by the `p^v`-th power in characteristic `p` -/
lemma sign_pow_char (p : ℕ) [CharP K p] [Fact p.Prime] (n v : ℕ) :
    (((-1 : K) ^ n) ^ (p ^ v)) = (-1) ^ n := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_pow_char_pow]

/-- the summand of the identity, as a rational function (`(-1)^(m-1) D^m` raised to `p^v`). -/
def term (p : ℕ) (θ : K) (γ : RatFunc K) (m v : ℕ) : RatFunc K :=
  γ * (((-1 : RatFunc K)) ^ (m - 1) * Dinv θ ^ m) ^ (p ^ v)

lemma psi_theta_term (p : ℕ) [CharP K p] [Fact p.Prime] (θ : K) (P R : Polynomial K)
    (hR : R.eval θ ≠ 0) (m v : ℕ) :
    ∃ h : PowerSeries K,
      psi θ (term p θ (algebraMap (Polynomial K) (RatFunc K) P /
        algebraMap (Polynomial K) (RatFunc K) R) m v) =
        ofPowerSeries ℤ K h * algebraMap K (LaurentSeries K) ((-1 : K) ^ (m - 1)) *
          (XL K)⁻¹ ^ (m * p ^ v) ∧
      PowerSeries.constantCoeff h = P.eval θ / R.eval θ := by
  obtain ⟨h, hh, hc⟩ := psi_div_reg θ P R hR
  refine ⟨h, ?_, hc⟩
  have hsign : (-1 : LaurentSeries K) ^ (m - 1) =
      algebraMap K (LaurentSeries K) ((-1 : K) ^ (m - 1)) := by
    rw [map_pow, map_neg, map_one]
  unfold term
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [psi_Dinv_theta, hh, hsign, mul_pow, ← map_pow, sign_pow_char p, ← pow_mul]
  ring

end Core


lemma pow_unique_of_not_dvd (p : ℕ) (hp : p.Prime) (m m' v v' : ℕ) (hm : ¬ p ∣ m)
    (hm' : ¬ p ∣ m') (h : m * p ^ v = m' * p ^ v') : m = m' ∧ v = v' := by
  have hp0 : 0 < p := hp.pos
  rcases lt_trichotomy v v' with hlt | rfl | hgt
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, v' = v + (d + 1) := ⟨v' - v - 1, by omega⟩
    apply hm
    have h2 : m = m' * p ^ (d + 1) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp0 v)
      rw [h, _root_.pow_add]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero d)) _
  · exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp0 v) h, rfl⟩
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, v = v' + (d + 1) := ⟨v - v' - 1, by omega⟩
    apply hm'
    have h2 : m' = m * p ^ (d + 1) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp0 v')
      rw [← h, _root_.pow_add]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero d)) _

section Core2

/-- the expansion coefficient `Λ_ℓ(f) = [u^{-M}] ψ_{α_ℓ}(f)` -/
def Lam (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K) (M : ℕ) (ℓ : ℤ)
    (f : RatFunc K) : K :=
  (psi (alphaOrb φ hbij θ ℓ) f).coeff (-(M : ℤ))

lemma coeff_neg_of_mem {y : LaurentSeries K} (hy : y ∈ (ofPowerSeries ℤ K).range) (n : ℤ)
    (hn : n < 0) : y.coeff n = 0 := by
  obtain ⟨h, rfl⟩ := hy
  exact ofPS_coeff_neg h n hn

lemma psi_term_mem (p : ℕ) [CharP K p] [Fact p.Prime] (θ α : K) (hα : α ≠ θ)
    (P R : Polynomial K) (hR : R.eval α ≠ 0) (m v : ℕ) :
    psi α (term p θ (algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) R) m v) ∈ (ofPowerSeries ℤ K).range := by
  obtain ⟨h, hh, -⟩ := psi_div_reg α P R hR
  unfold term
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [hh]
  refine mul_mem ⟨h, rfl⟩ (pow_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
    (pow_mem (psi_Dinv_mem θ α hα) _)) _)

lemma pow_unique_aux : True := trivial

/-- the Frobenius twist intertwines `ψ` -/
lemma psi_sigT (φ : K →+* K) (hφ : Function.Injective φ) (α : K) (f : RatFunc K) :
    psi (φ α) (sigT φ hφ f) = frobRH φ (psi α f) := by
  have hf := (RatFunc.num_div_denom f).symm
  rw [hf, sigT_div φ hφ, frobRH_psi_div]

lemma Lam_sigT (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K) (M : ℕ) (ℓ : ℤ)
    (f : RatFunc K) :
    Lam φ hbij θ M (ℓ + 1) (sigT φ hbij.1 f) = φ (Lam φ hbij θ M ℓ f) := by
  unfold Lam
  rw [alphaOrb_succ, psi_sigT, frobRH_coeff]

lemma alphaOrb_injective (φ : K →+* K) (hbij : Function.Bijective φ) (q : ℕ) (hq : 2 ≤ q)
    (hφq : ∀ x, φ x = x ^ q) (θ : K) (hθ0 : θ ≠ 0) (hθ : ∀ N : ℕ, 1 ≤ N → θ ^ N ≠ 1) :
    Function.Injective (alphaOrb φ hbij θ) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact alphaOrb_lt_ne φ hbij q hq hφq θ hθ0 hθ a b h hab
  · exact alphaOrb_lt_ne φ hbij q hq hφq θ hθ0 hθ b a h hab.symm

lemma finite_support_Lam (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K)
    (q : ℕ) (hq : 2 ≤ q) (hφq : ∀ x, φ x = x ^ q) (hθ0 : θ ≠ 0)
    (hθ : ∀ N : ℕ, 1 ≤ N → θ ^ N ≠ 1) (M : ℕ) (hM : 1 ≤ M) (f : RatFunc K) :
    (Function.support fun ℓ : ℤ => Lam φ hbij θ M ℓ f).Finite := by
  have hD : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hsub : Function.support (fun ℓ : ℤ => Lam φ hbij θ M ℓ f) ⊆
      (alphaOrb φ hbij θ) ⁻¹' {x | f.denom.IsRoot x} := by
    intro ℓ hℓ
    rw [Function.mem_support] at hℓ
    show f.denom.IsRoot (alphaOrb φ hbij θ ℓ)
    by_contra hroot
    apply hℓ
    unfold Lam
    rw [← RatFunc.num_div_denom f]
    obtain ⟨h, hh, -⟩ := psi_div_reg (alphaOrb φ hbij θ ℓ) f.num f.denom hroot
    rw [hh]
    exact coeff_neg_of_mem ⟨h, rfl⟩ _ (by omega)
  exact Set.Finite.subset (Set.Finite.preimage
    (alphaOrb_injective φ hbij q hq hφq θ hθ0 hθ).injOn (Polynomial.finite_setOfPred_isRoot hD)) hsub


lemma Lam_sum {ι : Type*} (φ : K →+* K) (hbij : Function.Bijective φ) (θ : K) (M : ℕ)
    (ℓ : ℤ) (s : Finset ι) (f : ι → RatFunc K) :
    Lam φ hbij θ M ℓ (∑ i ∈ s, f i) = ∑ i ∈ s, Lam φ hbij θ M ℓ (f i) := by
  unfold Lam
  rw [map_sum, HahnSeries.coeff_sum]

/-- the rescaled orbit map `σ^{-ℓ}` -/
def wE (φ : K →+* K) (hbij : Function.Bijective φ) (ℓ : ℤ) : RingAut K :=
  (sAut φ hbij) ^ (-ℓ)

lemma wE_phi (φ : K →+* K) (hbij : Function.Bijective φ) (ℓ : ℤ) (y : K) :
    wE φ hbij ℓ (φ y) = wE φ hbij (ℓ - 1) y := by
  rw [← sAut_apply φ hbij y]
  unfold wE
  show ((sAut φ hbij) ^ (-ℓ) * sAut φ hbij) y = _
  rw [← zpow_add_one]
  congr 2
  ring

lemma wE_zero (φ : K →+* K) (hbij : Function.Bijective φ) (x : K) : wE φ hbij 0 x = x := by
  simp [wE]

/-- The core: no identity `∑ c_{m,v} D_m^{p^v} = σ g - g` with `c_{m,v}` rational over the
constants and not all zero. -/
theorem core_no_identity (φ : K →+* K) (hbij : Function.Bijective φ) (q : ℕ) (hq : 2 ≤ q)
    (hφq : ∀ x, φ x = x ^ q) (θ : K) (hθ0 : θ ≠ 0) (hθ : ∀ N : ℕ, 1 ≤ N → θ ^ N ≠ 1)
    (p : ℕ) [CharP K p] [hp : Fact p.Prime] (N V : ℕ)
    (γ : Fin (N + 1) → Fin V → RatFunc K)
    (hγ : ∀ (m : Fin (N + 1)) (v : Fin V), ∃ P R : Polynomial K, R ≠ 0 ∧ P.map φ = P ∧
      R.map φ = R ∧ γ m v = algebraMap (Polynomial K) (RatFunc K) P /
        algebraMap (Polynomial K) (RatFunc K) R)
    (hne : ∃ (m : Fin (N + 1)) (v : Fin V), 1 ≤ (m : ℕ) ∧ ¬ p ∣ (m : ℕ) ∧ γ m v ≠ 0)
    (hsupp : ∀ (m : Fin (N + 1)) (v : Fin V), ((m : ℕ) = 0 ∨ p ∣ (m : ℕ)) → γ m v = 0)
    (g : RatFunc K) :
    ∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ) ≠ sigT φ hbij.1 g - g := by
  classical
  intro heq
  have hp1 : p.Prime := hp.out
  let S : Finset (Fin (N + 1) × Fin V) := Finset.univ.filter (fun mv => γ mv.1 mv.2 ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨m, v, -, -, h⟩ := hne
    exact ⟨(m, v), by simp [S, h]⟩
  obtain ⟨⟨m1, v1⟩, hmem, hmax⟩ :=
    Finset.exists_max_image S (fun mv => (mv.1 : ℕ) * p ^ (mv.2 : ℕ)) hSne
  have hγ1 : γ m1 v1 ≠ 0 := by simpa [S] using hmem
  set M : ℕ := (m1 : ℕ) * p ^ (v1 : ℕ) with hMdef
  have hmaxle : ∀ (m : Fin (N + 1)) (v : Fin V), γ m v ≠ 0 → (m : ℕ) * p ^ (v : ℕ) ≤ M := fun m v h =>
    hmax (m, v) (by simp [S, h])
  have hdvd : ∀ (m : Fin (N + 1)) (v : Fin V), γ m v ≠ 0 → (¬ p ∣ (m : ℕ)) ∧ 1 ≤ (m : ℕ) := by
    intro m v h
    refine ⟨fun hd => h (hsupp m v (Or.inr hd)), ?_⟩
    by_contra h0
    exact h (hsupp m v (Or.inl (by omega)))
  have hMpos : 1 ≤ M := by
    obtain ⟨-, h1⟩ := hdvd m1 v1 hγ1
    exact Nat.mul_pos h1 (pow_pos hp1.pos _)
  have huniq : ∀ (m : Fin (N + 1)) (v : Fin V), γ m v ≠ 0 → (m : ℕ) * p ^ (v : ℕ) = M → m = m1 ∧ v = v1 := by
    intro m v h hk
    obtain ⟨hpm, -⟩ := hdvd m v h
    obtain ⟨hpm1, -⟩ := hdvd m1 v1 hγ1
    have hk' : (m : ℕ) * p ^ (v : ℕ) = (m1 : ℕ) * p ^ (v1 : ℕ) := hk
    obtain ⟨h1, h2⟩ := pow_unique_of_not_dvd p hp1 _ _ _ _ hpm hpm1 hk'
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  -- Step A: the value at θ
  have hzero_term : ∀ (m : Fin (N + 1)) (v : Fin V), (m, v) ≠ (m1, v1) →
      Lam φ hbij θ M 0 (term p θ (γ m v) (m : ℕ) (v : ℕ)) = 0 := by
    intro m v hne'
    by_cases hγ0 : γ m v = 0
    · simp [term, hγ0, Lam]
    · obtain ⟨P, R, hR0, hPc, hRc, hrep⟩ := hγ m v
      have hRθ : R.eval θ ≠ 0 := by
        have := const_poly_eval_orbit_ne_zero φ hbij q hq hφq θ hθ0 hθ R hR0 hRc 0
        rwa [alphaOrb_zero] at this
      obtain ⟨h, hh, -⟩ := psi_theta_term p θ P R hRθ (m : ℕ) (v : ℕ)
      have hk : (m : ℕ) * p ^ (v : ℕ) ≤ M := hmaxle m v hγ0
      unfold Lam
      rw [alphaOrb_zero, hrep, hh, coeff_theta_term]
      by_cases hk' : (m : ℕ) * p ^ (v : ℕ) = M
      · exact absurd (huniq m v hγ0 hk') (fun h' => hne' (Prod.ext h'.1 h'.2))
      · have hlt : (m : ℕ) * p ^ (v : ℕ) < M := lt_of_le_of_ne hk hk'
        rw [ofPS_coeff_neg _ _ (sub_neg.mpr (by exact_mod_cast hlt)), zero_mul]
  have hone_term : Lam φ hbij θ M 0 (term p θ (γ m1 v1) (m1 : ℕ) (v1 : ℕ)) ≠ 0 := by
    obtain ⟨P, R, hR0, hPc, hRc, hrep⟩ := hγ m1 v1
    have hRθ : R.eval θ ≠ 0 := by
      have := const_poly_eval_orbit_ne_zero φ hbij q hq hφq θ hθ0 hθ R hR0 hRc 0
      rwa [alphaOrb_zero] at this
    have hP0 : P ≠ 0 := by
      rintro rfl
      apply hγ1
      rw [hrep]
      simp
    have hPθ : P.eval θ ≠ 0 := by
      have := const_poly_eval_orbit_ne_zero φ hbij q hq hφq θ hθ0 hθ P hP0 hPc 0
      rwa [alphaOrb_zero] at this
    obtain ⟨h, hh, hc⟩ := psi_theta_term p θ P R hRθ (m1 : ℕ) (v1 : ℕ)
    unfold Lam
    rw [alphaOrb_zero, hrep, hh, coeff_theta_term]
    have h0 : (((m1 : ℕ) * p ^ (v1 : ℕ) : ℕ) : ℤ) - (M : ℤ) = 0 := by
      rw [hMdef]; simp
    rw [h0, ofPS_coeff_zero_int, hc]
    exact mul_ne_zero (div_ne_zero hPθ hRθ) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  -- Step B: vanishing away from `θ`
  have hvanish : ∀ ℓ : ℤ, ℓ ≠ 0 →
      Lam φ hbij θ M ℓ (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)) = 0 := by
    intro ℓ hℓ
    have hα : alphaOrb φ hbij θ ℓ ≠ θ := by
      intro h
      apply hℓ
      apply alphaOrb_injective φ hbij q hq hφq θ hθ0 hθ
      rw [h, alphaOrb_zero]
    have hmem : psi (alphaOrb φ hbij θ ℓ)
        (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)) ∈ (ofPowerSeries ℤ K).range := by
      rw [map_sum]
      refine Subring.sum_mem _ (fun m _ => ?_)
      rw [map_sum]
      refine Subring.sum_mem _ (fun v _ => ?_)
      obtain ⟨P, R, hR0, hPc, hRc, hrep⟩ := hγ m v
      have hRα := const_poly_eval_orbit_ne_zero φ hbij q hq hφq θ hθ0 hθ R hR0 hRc ℓ
      rw [hrep]
      exact psi_term_mem p θ _ hα P R hRα (m : ℕ) (v : ℕ)
    unfold Lam
    exact coeff_neg_of_mem hmem _ (by omega)
  -- Step A: only the maximal pair contributes at `ℓ = 0`
  have hA : Lam φ hbij θ M 0 (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)) =
      Lam φ hbij θ M 0 (term p θ (γ m1 v1) (m1 : ℕ) (v1 : ℕ)) := by
    rw [Lam_sum, Finset.sum_eq_single m1]
    · rw [Lam_sum, Finset.sum_eq_single v1]
      · intro v _ hv
        exact hzero_term m1 v (fun h => hv (congrArg Prod.snd h))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m _ hm
      rw [Lam_sum]
      exact Finset.sum_eq_zero (fun v _ => hzero_term m v (fun h => hm (congrArg Prod.fst h)))
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step C/D/E: telescoping
  have hLamΦ : ∀ ℓ : ℤ, Lam φ hbij θ M ℓ (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)) =
      Lam φ hbij θ M ℓ (sigT φ hbij.1 g) - Lam φ hbij θ M ℓ g := by
    intro ℓ
    unfold Lam
    rw [heq, map_sub, HahnSeries.coeff_sub]
  have hterm : ∀ ℓ : ℤ, wE φ hbij ℓ (Lam φ hbij θ M ℓ (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)))
      = wE φ hbij (ℓ - 1) (Lam φ hbij θ M (ℓ - 1) g) - wE φ hbij ℓ (Lam φ hbij θ M ℓ g) := by
    intro ℓ
    rw [hLamΦ, map_sub]
    have hs : Lam φ hbij θ M ℓ (sigT φ hbij.1 g) = φ (Lam φ hbij θ M (ℓ - 1) g) := by
      have := Lam_sigT φ hbij θ M (ℓ - 1) g
      rwa [show ℓ - 1 + 1 = ℓ by ring] at this
    rw [hs, wE_phi]
  set h' : ℤ → K := fun ℓ => wE φ hbij ℓ (Lam φ hbij θ M ℓ g) with hh'
  have hfin : (Function.support h').Finite := by
    apply (finite_support_Lam φ hbij θ q hq hφq hθ0 hθ M hMpos g).subset
    intro ℓ hℓ
    rw [Function.mem_support] at hℓ ⊢
    intro hL0
    apply hℓ
    show wE φ hbij ℓ (Lam φ hbij θ M ℓ g) = 0
    rw [hL0, map_zero]
  have hfin2 : (Function.support (fun ℓ : ℤ => h' (ℓ - 1))).Finite := by
    apply Set.Finite.subset (hfin.preimage (f := fun ℓ : ℤ => ℓ - 1)
      (fun a _ b _ hab => by simpa using hab))
    intro ℓ hℓ
    exact hℓ
  have hsum : ∑ᶠ ℓ : ℤ, wE φ hbij ℓ (Lam φ hbij θ M ℓ (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)))
      = 0 := by
    have hfun : (fun ℓ : ℤ => wE φ hbij ℓ
        (Lam φ hbij θ M ℓ (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)))) =
        fun ℓ => h' (ℓ - 1) - h' ℓ := funext hterm
    rw [hfun, finsum_sub_distrib (f := fun ℓ : ℤ => h' (ℓ - 1)) (g := h') hfin2 hfin]
    have e1 : ∑ᶠ ℓ : ℤ, h' (ℓ - 1) = ∑ᶠ ℓ : ℤ, h' ℓ :=
      finsum_comp_equiv (Equiv.subRight (1 : ℤ))
    rw [e1, sub_self]
  have hval : ∑ᶠ ℓ : ℤ, wE φ hbij ℓ (Lam φ hbij θ M ℓ (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)))
      = Lam φ hbij θ M 0 (∑ m, ∑ v, term p θ (γ m v) (m : ℕ) (v : ℕ)) := by
    rw [finsum_eq_single _ 0 (fun ℓ hℓ => by rw [hvanish ℓ hℓ, map_zero])]
    exact wE_zero φ hbij _
  apply hone_term
  rw [← hA, ← hval, hsum]

end Core2


section Transfer

lemma algebraMap_sigT (φ : K →+* K) (hφ : Function.Injective φ) (f : RatFunc K) :
    algebraMap (RatFunc K) (LaurentSeries K) (sigT φ hφ f) =
      frobRH φ (algebraMap (RatFunc K) (LaurentSeries K) f) := by
  have hf := (RatFunc.num_div_denom f).symm
  rw [hf, sigT_div φ hφ]
  simp only [map_div₀, algebraMap_poly_laurent, frobRH_ofPS]
  simp [Polynomial.polynomial_map_coe]

lemma algebraMap_term (p : ℕ) (θ : K) (γ : RatFunc K) (m v : ℕ) :
    algebraMap (RatFunc K) (LaurentSeries K) (term p θ γ m v) =
      algebraMap (RatFunc K) (LaurentSeries K) γ *
        ((-1 : LaurentSeries K) ^ (m - 1) *
          (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C θ))⁻¹ ^ m) ^ (p ^ v) := by
  unfold term Dinv
  simp only [map_mul, map_pow, map_neg, map_one, map_inv₀, algebraMap_poly_laurent]
  simp

end Transfer

end D6a

end

/-- D6-a (`lem:ghost`(a), `𝓡 = {1}`). There is no identity
`∑_{m,v} c_{m,v} d_m^{p^v} = σ g - g` with `g ∈ K(t)`, finitely many `c_{m,v} ∈ 𝔽_q(t)` (each a
Laurent series with coefficients fixed by `x ↦ x^q` that is rational, `IsConstRat`), not all zero,
where `d_m = (-1)^{m-1} (t - θ)^{-m}` (`1 ≤ m ≤ N`, `p ∤ m`) and `σ` raises Laurent coefficients
to the `q`-th power. Proof: the residue sums `S_{L}(f) = ∑_ℓ σ^{-ℓ}(c_{-L}(f, θ^{q^ℓ}))` are
`σ`-invariant, and at the largest `L = m p^v` only one term contributes. -/
theorem ghost_no_identity (N V : ℕ) (c : Fin (N + 1) → Fin V → LaurentSeries K)
    (hc : ∀ m v, IsConstRat (Fq := Fq) (c m v)) (hne : ∃ m v, 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1 ∧ c m v ≠ 0)
    (hsupp : ∀ m v, (m.1 = 0 ∨ ringChar K ∣ m.1) → c m v = 0) (g : RatFunc K) :
    ∑ m, ∑ v, c m v * ((-1) ^ (m.1 - 1) * (HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.X - PowerSeries.C (theta Fq K)))⁻¹ ^ m.1) ^ (ringChar K ^ (v : ℕ)) ≠
      (algebraMap (RatFunc K) (LaurentSeries K) g).map (qPowZeroHom Fq) -
        algebraMap (RatFunc K) (LaurentSeries K) g := by
  classical
  haveI hFq : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI hchK : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  have hpK : ringChar K = ringChar Fq := ringChar.eq K (ringChar Fq)
  haveI halg : IsAlgClosed K := CinfField.algClosed (Fq := Fq) (K := K)
  have hchar : CharP K (ringChar K) := by rw [hpK]; exact hchK
  haveI hprime : Fact (ringChar K).Prime := ⟨by rw [hpK]; exact CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI hexp : ExpChar K (ringChar K) := ExpChar.prime hprime.out
  haveI hperf : PerfectRing K (ringChar K) := inferInstance
  have hbij : Function.Bijective (qPowRingHom_Denis_Basic Fq K) := by
    have hfun : ⇑(qPowRingHom_Denis_Basic Fq K) = ⇑(iterateFrobenius K (ringChar K) (k : ℕ)) := by
      funext x
      rw [iterateFrobenius_def, hpK, ← hk]
      rfl
    rw [hfun]
    exact bijective_iterateFrobenius K (ringChar K) (k : ℕ)
  have hθ0 : theta Fq K ≠ 0 := by
    intro h
    apply RatFunc.X_ne_zero (K := Fq)
    apply (algebraMap (RatFunc Fq) K).injective
    rw [map_zero]
    exact h
  have hθ : ∀ N : ℕ, 1 ≤ N → theta Fq K ^ N ≠ 1 := by
    intro N hN h
    have h1 : (algebraMap (RatFunc Fq) K) ((RatFunc.X : RatFunc Fq) ^ N) =
        algebraMap (RatFunc Fq) K 1 := by
      rw [map_pow, map_one]
      exact h
    have h2 : (RatFunc.X : RatFunc Fq) ^ N = 1 := (algebraMap (RatFunc Fq) K).injective h1
    have h3 : (Polynomial.X ^ N : Polynomial Fq) = 1 := by
      apply IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
      rw [map_pow, map_one, RatFunc.algebraMap_X]
      exact h2
    have h4 := congrArg Polynomial.natDegree h3
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h4
    omega
  have hex : ∀ (m : Fin (N + 1)) (v : Fin V), ∃ P R : Polynomial K, R ≠ 0 ∧
      (∀ n, P.coeff n ^ Fintype.card Fq = P.coeff n) ∧
      (∀ n, R.coeff n ^ Fintype.card Fq = R.coeff n) ∧
      (HahnSeries.ofPowerSeries ℤ K (R : PowerSeries K)) * c m v =
        HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K) := fun m v => hc m v
  choose P R hR hPc hRc hrel using hex
  let γ : Fin (N + 1) → Fin V → RatFunc K := fun m v =>
    algebraMap (Polynomial K) (RatFunc K) (P m v) / algebraMap (Polynomial K) (RatFunc K) (R m v)
  have hcγ : ∀ m v, algebraMap (RatFunc K) (LaurentSeries K) (γ m v) = c m v := by
    intro m v
    have hRne : HahnSeries.ofPowerSeries ℤ K (R m v : PowerSeries K) ≠ 0 := by
      intro h0
      apply hR m v
      have := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
      exact_mod_cast this
    show algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) (P m v) /
        algebraMap (Polynomial K) (RatFunc K) (R m v)) = c m v
    rw [map_div₀, D6a.algebraMap_poly_laurent, D6a.algebraMap_poly_laurent, div_eq_iff hRne,
      ← hrel m v, mul_comm]
  have hPmap : ∀ m v, (P m v).map (qPowRingHom_Denis_Basic Fq K) = P m v := fun m v =>
    Polynomial.ext fun n => by rw [Polynomial.coeff_map]; exact hPc m v n
  have hRmap : ∀ m v, (R m v).map (qPowRingHom_Denis_Basic Fq K) = R m v := fun m v =>
    Polynomial.ext fun n => by rw [Polynomial.coeff_map]; exact hRc m v n
  have hne' : ∃ (m : Fin (N + 1)) (v : Fin V), 1 ≤ (m : ℕ) ∧ ¬ ringChar K ∣ (m : ℕ) ∧
      γ m v ≠ 0 := by
    obtain ⟨m, v, h1, h2, h3⟩ := hne
    exact ⟨m, v, h1, h2, fun h0 => h3 (by rw [← hcγ m v, h0, map_zero])⟩
  have hsupp' : ∀ (m : Fin (N + 1)) (v : Fin V), ((m : ℕ) = 0 ∨ ringChar K ∣ (m : ℕ)) →
      γ m v = 0 := by
    intro m v h
    apply (algebraMap (RatFunc K) (LaurentSeries K)).injective
    rw [map_zero, hcγ]
    exact hsupp m v h
  have hcore := D6a.core_no_identity (qPowRingHom_Denis_Basic Fq K) hbij (Fintype.card Fq)
    (Fintype.one_lt_card) (fun x => rfl) (theta Fq K) hθ0 hθ (ringChar K) N V γ
    (fun m v => ⟨P m v, R m v, hR m v, hPmap m v, hRmap m v, rfl⟩) hne' hsupp' g
  intro h
  apply hcore
  apply (algebraMap (RatFunc K) (LaurentSeries K)).injective
  have hΦ : algebraMap (RatFunc K) (LaurentSeries K)
      (∑ m, ∑ v, D6a.term (ringChar K) (theta Fq K) (γ m v) (m : ℕ) (v : ℕ)) =
      ∑ m, ∑ v, c m v * ((-1 : LaurentSeries K) ^ ((m : ℕ) - 1) *
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)))⁻¹ ^ (m : ℕ)) ^
          (ringChar K ^ (v : ℕ)) := by
    simp only [map_sum, D6a.algebraMap_term, hcγ]
  rw [map_sub, D6a.algebraMap_sigT, hΦ]
  exact h

/-! ### Helpers for D6 (`ghost_algebraicIndependent`) -/

private lemma d6_qPow_bijective :
    Function.Bijective (qPowRingHom_Denis_Basic Fq K) := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  have hpK : ringChar K = ringChar Fq := ringChar.eq K (ringChar Fq)
  haveI halg : IsAlgClosed K := CinfField.algClosed (Fq := Fq) (K := K)
  haveI : CharP K (ringChar K) := by rw [hpK]; exact inferInstance
  haveI hprime : Fact (ringChar K).Prime := ⟨by rw [hpK]; exact CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI hexp : ExpChar K (ringChar K) := ExpChar.prime hprime.out
  haveI : PerfectRing K (ringChar K) := inferInstance
  have hfun : ⇑(qPowRingHom_Denis_Basic Fq K) = ⇑(iterateFrobenius K (ringChar K) (k : ℕ)) := by
    funext x
    rw [iterateFrobenius_def, hpK, ← hk]
    rfl
  rw [hfun]
  exact bijective_iterateFrobenius K (ringChar K) (k : ℕ)

private noncomputable def d6_qPowEquiv : K ≃+* K :=
  RingEquiv.ofBijective (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective

private noncomputable def d6LaurentEquiv : LaurentSeries K ≃+* LaurentSeries K where
  toFun := D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
  invFun := D6a.frobRH (d6_qPowEquiv (Fq := Fq) (K := K)).symm.toRingHom
  left_inv f := by
    ext z
    rw [D6a.frobRH_coeff, D6a.frobRH_coeff]
    exact d6_qPowEquiv.symm_apply_apply _
  right_inv f := by
    ext z
    rw [D6a.frobRH_coeff, D6a.frobRH_coeff]
    exact d6_qPowEquiv.apply_symm_apply _
  map_mul' f g := (D6a.frobRH (qPowRingHom_Denis_Basic Fq K)).map_mul f g
  map_add' f g := (D6a.frobRH (qPowRingHom_Denis_Basic Fq K)).map_add f g

private lemma d6LaurentEquiv_apply (f : LaurentSeries K) :
    d6LaurentEquiv (Fq := Fq) (K := K) f = D6a.frobRH (qPowRingHom_Denis_Basic Fq K) f := rfl

private lemma d6LaurentEquiv_symm_apply (f : LaurentSeries K) :
    (d6LaurentEquiv (Fq := Fq) (K := K)).symm f =
      D6a.frobRH (d6_qPowEquiv (Fq := Fq) (K := K)).symm.toRingHom f := rfl

private lemma d6_map_qPow_eq_frob (f : LaurentSeries K) :
    f.map (qPowZeroHom Fq) = D6a.frobRH (qPowRingHom_Denis_Basic Fq K) f := by
  ext z
  change qPowZeroHom Fq (f.coeff z) = (D6a.frobRH (qPowRingHom_Denis_Basic Fq K) f).coeff z
  rw [D6a.frobRH_coeff]
  rfl

private lemma d6_isRestricted_poly (P : Polynomial K) :
    PowerSeries.IsRestricted 1 (P : PowerSeries K) := by
  rw [PowerSeries.isRestricted_iff']
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop P.natDegree] with m hm
  simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hm]

private lemma d6_hasseT_isRestricted [IsUltrametricDist K] (a : ℕ) {f : PowerSeries K}
    (hf : PowerSeries.IsRestricted 1 f) :
    PowerSeries.IsRestricted 1 (hasseT a f) := by
  rw [PowerSeries.isRestricted_iff'] at hf ⊢
  have hf0 : Filter.Tendsto (fun t : ℕ => ‖PowerSeries.coeff t f‖) Filter.atTop (nhds 0) := by
    simpa using hf
  have hshift : Filter.Tendsto (fun b : ℕ => ‖PowerSeries.coeff (b + a) f‖)
      Filter.atTop (nhds 0) := by
    convert hf0.comp (Filter.tendsto_add_atTop_nat a) using 1
    ext b
    rfl
  refine squeeze_zero (fun b => mul_nonneg (norm_nonneg _) (by positivity))
    (fun b => ?_) hshift
  rw [coeff_hasseT, norm_mul, one_pow, mul_one]
  have hb : ‖(((b + a).choose a : ℕ) : K)‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one K _
  calc ‖(((b + a).choose a : ℕ) : K)‖ * ‖PowerSeries.coeff (b + a) f‖
      ≤ 1 * ‖PowerSeries.coeff (b + a) f‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ‖PowerSeries.coeff (b + a) f‖ := one_mul _

private noncomputable def d6FracR [IsUltrametricDist K] : Subfield (LaurentSeries K) where
  carrier := {g | ∃ a b : PowerSeries K, PowerSeries.IsRestricted 1 a ∧
    PowerSeries.IsRestricted 1 b ∧ b ≠ 0 ∧
    g * HahnSeries.ofPowerSeries ℤ K b = HahnSeries.ofPowerSeries ℤ K a}
  zero_mem' := ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
    one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, PowerSeries.isRestricted_one 1, PowerSeries.isRestricted_one 1,
    one_ne_zero, by simp⟩
  neg_mem' := fun ⟨a, b, ha, hb, hb0, hab⟩ =>
    ⟨-a, b, ha.neg, hb, hb0, by rw [neg_mul, hab, map_neg]⟩
  add_mem' := fun ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ =>
    ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, (ha₁.mul hb₂).add (ha₂.mul hb₁), hb₁.mul hb₂,
      mul_ne_zero hb₁0 hb₂0, by
        rw [map_mul, map_add, map_mul, map_mul, ← h₁, ← h₂]; ring⟩
  mul_mem' := fun ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ =>
    ⟨a₁ * a₂, b₁ * b₂, ha₁.mul ha₂, hb₁.mul hb₂, mul_ne_zero hb₁0 hb₂0, by
      rw [map_mul, map_mul, ← h₁, ← h₂]; ring⟩
  inv_mem' := fun {g} ⟨a, b, ha, hb, hb0, hab⟩ => by
    by_cases hg : g = 0
    · subst hg
      exact ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
        one_ne_zero, by simp⟩
    · have ha0 : a ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hab
        have hbo : HahnSeries.ofPowerSeries ℤ K b ≠ 0 :=
          fun h => hb0 (HahnSeries.ofPowerSeries_injective (by
            rw [h, (HahnSeries.ofPowerSeries ℤ K).map_zero]))
        exact (mul_eq_zero.mp hab).elim hg hbo
      refine ⟨b, a, hb, ha, ha0, ?_⟩
      rw [← hab, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]

private lemma d6_rat_mem_fracR [IsUltrametricDist K] (r : RatFunc K) :
    algebraMap (RatFunc K) (LaurentSeries K) r ∈ d6FracR (K := K) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
  have hq_ne_poly : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hqps : (q : PowerSeries K) ≠ 0 := by
    intro h0
    apply hq_ne_poly
    apply Polynomial.coe_injective
    simpa using h0
  refine ⟨(p : PowerSeries K), (q : PowerSeries K),
    d6_isRestricted_poly p, d6_isRestricted_poly q, hqps, ?_⟩
  have hp := D6a.algebraMap_poly_laurent (K := K) p
  have hq' := D6a.algebraMap_poly_laurent (K := K) q
  have hq_ne : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
    fun h0 => hq_ne_poly (IsFractionRing.injective (Polynomial K) (RatFunc K)
      (by rw [map_zero]; exact h0))
  rw [← hq', ← hp, ← map_mul, div_mul_cancel₀ _ hq_ne]

private lemma d6_poly_ofPS_mem_fracR [IsUltrametricDist K] (P : Polynomial K) :
    HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K) ∈ d6FracR (K := K) := by
  have := d6_rat_mem_fracR (K := K) (algebraMap (Polynomial K) (RatFunc K) P)
  rwa [D6a.algebraMap_poly_laurent (K := K) P] at this

private lemma d6_const_mem_fracR [IsUltrametricDist K] (c : K) :
    HahnSeries.C c ∈ d6FracR (K := K) := by
  have h := d6_poly_ofPS_mem_fracR (K := K) (Polynomial.C c)
  simpa [Polynomial.coe_C, HahnSeries.ofPowerSeries_C] using h

private lemma d6_logCoord_mem_fracR [IsUltrametricDist K] (ω : PowerSeries K)
    (hω : PowerSeries.IsRestricted 1 ω) (hω0 : ω ≠ 0) (m : ℕ) :
    logCoord ω m ∈ d6FracR (K := K) := by
  have Hne : ∀ {f : PowerSeries K}, f ≠ 0 →
      HahnSeries.ofPowerSeries ℤ K f ≠ 0 := by
    intro f hf h0
    apply hf
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa using h0
  have Hωmem : HahnSeries.ofPowerSeries ℤ K ω ∈ d6FracR (K := K) :=
    ⟨ω, 1, hω, PowerSeries.isRestricted_one 1, one_ne_zero, by simp⟩
  have Hωne : HahnSeries.ofPowerSeries ℤ K ω ≠ 0 := Hne hω0
  have hA : ∀ i : ℕ, HahnSeries.ofPowerSeries ℤ K (hasseT i ω) ∈
      d6FracR (K := K) := fun i =>
    ⟨hasseT i ω, 1, d6_hasseT_isRestricted i hω, PowerSeries.isRestricted_one 1,
      one_ne_zero, by simp⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : logCoord ω 0 = 0 := by
        unfold logCoord
        rw [Nat.strongRecOn_eq]
        simp
      rw [h0]
      exact d6FracR.zero_mem
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [d5_logCoord_rec ω m hm1]
      refine d6FracR.sub_mem ?_ ?_
      · have hscalar : ∀ c : K, c • HahnSeries.ofPowerSeries ℤ K (hasseT m ω) ∈
            d6FracR (K := K) := fun c => by
          have hsmul : c • HahnSeries.ofPowerSeries ℤ K (hasseT m ω) =
              HahnSeries.C c * HahnSeries.ofPowerSeries ℤ K (hasseT m ω) := by
            ext z
            rw [HahnSeries.coeff_smul]
            simp [HahnSeries.C_apply, smul_eq_mul]
          rw [hsmul]
          exact d6FracR.mul_mem (d6_const_mem_fracR c) (hA m)
        have hdiv : ((m : K) • HahnSeries.ofPowerSeries ℤ K (hasseT m ω)) /
            HahnSeries.ofPowerSeries ℤ K ω ∈ d6FracR (K := K) := by
          rw [div_eq_mul_inv]
          exact d6FracR.mul_mem (hscalar (m : K)) (d6FracR.inv_mem Hωmem)
        exact hdiv
      · refine d6FracR.sum_mem fun i _ => ?_
        by_cases hi : 0 < i.1
        · simp only [hi, dite_true]
          have hlt : m - i.1 < m := by
            have := Finset.mem_range.mp i.2
            omega
          have hdiv : HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) /
              HahnSeries.ofPowerSeries ℤ K ω ∈ d6FracR (K := K) := by
            rw [div_eq_mul_inv]
            exact d6FracR.mul_mem (hA i.1) (d6FracR.inv_mem Hωmem)
          exact d6FracR.mul_mem hdiv (ih (m - i.1) hlt)
        · simp [hi]

private lemma d6_fixed_isConstRat [IsUltrametricDist K] {x : LaurentSeries K}
    (hx : x ∈ d6FracR (K := K))
    (hfix : d6LaurentEquiv (Fq := Fq) (K := K) x = x) :
    IsConstRat (Fq := Fq) x := by
  have hconst : HasConstCoeffs (Fq := Fq) x := fun z => by
    have h := congrArg (fun y : LaurentSeries K => y.coeff z) hfix
    rw [d6LaurentEquiv_apply, D6a.frobRH_coeff] at h
    exact h
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  exact isConstRat_of_frac x hconst a b ha hb hb0 hab

private lemma d6_isConstRat_mem_algRange {x : LaurentSeries K}
    (hx : IsConstRat (Fq := Fq) x) :
    ∃ r : RatFunc K, algebraMap (RatFunc K) (LaurentSeries K) r = x := by
  obtain ⟨P, R, hR, _, _, hPR⟩ := hx
  have hRps : (R : PowerSeries K) ≠ 0 := by
    intro h0
    apply hR
    apply Polynomial.coe_injective
    simpa using h0
  have hRne : HahnSeries.ofPowerSeries ℤ K (R : PowerSeries K) ≠ 0 := by
    intro h0
    exact hRps (HahnSeries.ofPowerSeries_injective (show
      HahnSeries.ofPowerSeries ℤ K (R : PowerSeries K) =
        HahnSeries.ofPowerSeries ℤ K (0 : PowerSeries K) by rw [map_zero]; exact h0))
  refine ⟨algebraMap (Polynomial K) (RatFunc K) P /
      algebraMap (Polynomial K) (RatFunc K) R, ?_⟩
  rw [map_div₀, D6a.algebraMap_poly_laurent, D6a.algebraMap_poly_laurent]
  exact (div_eq_iff hRne).mpr (by rw [mul_comm]; exact hPR.symm)

set_option maxHeartbeats 800000 in
/-- D6 (`lem:ghost`(b), `𝓡 = {1}`). `ω` and the `W_m` (`1 ≤ m ≤ N`, `p ∤ m`) are algebraically
independent over `K(t)`. (Part (a), the non-identity `∑ c_{m,v} d_m^{p^v} ≠ σg - g`, is D6a.) -/
theorem ghost_algebraicIndependent (π : K) (hπ : π ≠ 0)
    (hper : (carlitzData (Fq := Fq) (K := K)).expVal π = 0) (N : ℕ) :
    AlgebraicIndependent (RatFunc K)
      (Option.elim' (HahnSeries.ofPowerSeries ℤ K ((carlitzData (Fq := Fq) (K := K)).fSeries π))
        (fun m : {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1} =>
          logCoord ((carlitzData (Fq := Fq) (K := K)).fSeries π) m.1.1) :
        Option {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1} → LaurentSeries K) := by
  classical
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq) (K := K)
  haveI hFq : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨kq, -, hkq⟩ := FiniteField.card Fq (ringChar Fq)
  have hchFq : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI hchK : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hchFq
  have hpK : ringChar K = ringChar Fq := ringChar.eq K (ringChar Fq)
  haveI halgK : IsAlgClosed K := CinfField.algClosed (Fq := Fq) (K := K)
  haveI hcharK : CharP K (ringChar K) := by rw [hpK]; exact hchK
  haveI hprimeK : Fact (ringChar K).Prime :=
    ⟨by rw [hpK]; exact CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI hexpK : ExpChar K (ringChar K) := ExpChar.prime hprimeK.out
  let φ := carlitzData (Fq := Fq) (K := K)
  let ω : PowerSeries K := φ.fSeries π
  let H : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
  have hω_restricted : PowerSeries.IsRestricted 1 ω :=
    carlitz_fSeries_isRestricted_one (Fq := Fq) (K := K) π
  have hω_ne : ω ≠ 0 := by
    intro h0
    apply hπ
    refine eq_zero_of_fSeries_rat (Fq := Fq) (K := K) π 0 1 one_ne_zero ?_
    have hφ : (carlitzData (Fq := Fq) (K := K)).fSeries π = 0 := by
      simpa [φ, ω] using h0
    simp [hφ]
  have htel : coeffPow (Fintype.card Fq) ω =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) * ω := by
    simpa [φ, ω] using d5_tel_period (Fq := Fq) (K := K) π hper
  have hHω_ne : H ω ≠ 0 := by
    intro h0
    apply hω_ne
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa using h0
  let I := {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1}
  let W : I → LaurentSeries K := fun i => logCoord ω i.1.1
  let aRat : RatFunc K :=
    algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (theta Fq K))
  let aL : LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K) aRat
  have haL_eq : aL = HahnSeries.ofPowerSeries ℤ K
      (PowerSeries.X - PowerSeries.C (theta Fq K)) := by
    dsimp [aL, aRat]
    rw [D6a.algebraMap_poly_laurent (K := K)]
    congr 1
    ext n
    simp
  have haL_ne : aL ≠ 0 := by
    rw [haL_eq]
    exact d5_a_ne_zero (Fq := Fq) (K := K)
  have hσω : d6LaurentEquiv (Fq := Fq) (K := K) (H ω) = aL * H ω := by
    rw [d6LaurentEquiv_apply, D6a.frobRH_ofPS]
    have h1 : PowerSeries.map (qPowRingHom_Denis_Basic Fq K) ω = coeffPow (Fintype.card Fq) ω :=
      (coeffPow_eq_map (Fq := Fq) (K := K) ω).symm
    rw [h1, htel, map_mul, haL_eq]
  let dRat : I → RatFunc K := fun i =>
    D6a.term (ringChar K) (theta Fq K) (1 : RatFunc K) i.1.1 0
  let dL : I → LaurentSeries K := fun i => algebraMap (RatFunc K) (LaurentSeries K) (dRat i)
  have hdL_eq : ∀ i : I, dL i = (-1 : LaurentSeries K) ^ (i.1.1 - 1) *
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)))⁻¹ ^ i.1.1 := by
    intro i
    dsimp [dL, dRat]
    have h := D6a.algebraMap_term (ringChar K) (theta Fq K)
      (1 : RatFunc K) i.1.1 0
    simpa [D6a.term] using h
  have hσW : ∀ i : I, d6LaurentEquiv (Fq := Fq) (K := K) (W i) = W i + dL i := by
    intro i
    have hD5 := logCoord_frob (Fq := Fq) (K := K) π hπ hper i.1.1 i.2.1
    rw [d6_map_qPow_eq_frob, ← d6LaurentEquiv_apply, ← hdL_eq i] at hD5
    dsimp only [W, ω, φ] at hD5 ⊢
    exact hD5
  let G : Set (LaurentSeries K) :=
    Set.range (algebraMap (RatFunc K) (LaurentSeries K)) ∪ ({H ω} ∪ Set.range W)
  let Esub : Subfield (LaurentSeries K) := Subfield.closure G
  have hbase_mem : ∀ r : RatFunc K, algebraMap (RatFunc K) (LaurentSeries K) r ∈ Esub :=
    fun r => Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
  have hω_mem : H ω ∈ Esub :=
    Subfield.subset_closure (Or.inr (Or.inl rfl))
  have hW_mem : ∀ i : I, W i ∈ Esub :=
    fun i => Subfield.subset_closure (Or.inr (Or.inr ⟨i, rfl⟩))
  have hd_mem : ∀ i : I, dL i ∈ Esub := fun i => hbase_mem (dRat i)
  let qInv : K →+* K := (d6_qPowEquiv (Fq := Fq) (K := K)).symm.toRingHom
  have hqInv_inj : Function.Injective qInv :=
    (d6_qPowEquiv (Fq := Fq) (K := K)).symm.injective
  have hσbase : ∀ r : RatFunc K,
      d6LaurentEquiv (Fq := Fq) (K := K) (algebraMap (RatFunc K) (LaurentSeries K) r) =
        algebraMap (RatFunc K) (LaurentSeries K)
          (D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r) := by
    intro r
    rw [d6LaurentEquiv_apply]
    exact (D6a.algebraMap_sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r).symm
  have hσbase_inv : ∀ r : RatFunc K,
      (d6LaurentEquiv (Fq := Fq) (K := K)).symm
          (algebraMap (RatFunc K) (LaurentSeries K) r) =
        algebraMap (RatFunc K) (LaurentSeries K) (D6a.sigT qInv hqInv_inj r) := by
    intro r
    rw [d6LaurentEquiv_symm_apply]
    exact (D6a.algebraMap_sigT qInv hqInv_inj r).symm
  have hσE_mem : ∀ x ∈ Esub, d6LaurentEquiv (Fq := Fq) (K := K) x ∈ Esub := by
    have hle : Esub ≤ Esub.comap (d6LaurentEquiv (Fq := Fq) (K := K)).toRingHom := by
      apply Subfield.closure_le.mpr
      rintro x (⟨r, rfl⟩ | hx | ⟨i, rfl⟩)
      · change d6LaurentEquiv (Fq := Fq) (K := K)
            (algebraMap (RatFunc K) (LaurentSeries K) r) ∈ Esub
        rw [hσbase r]
        exact hbase_mem _
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        change d6LaurentEquiv (Fq := Fq) (K := K) (H ω) ∈ Esub
        rw [hσω]
        exact Esub.mul_mem (hbase_mem aRat) hω_mem
      · change d6LaurentEquiv (Fq := Fq) (K := K) (W i) ∈ Esub
        rw [hσW i]
        exact Esub.add_mem (hW_mem i) (hd_mem i)
    intro x hx
    exact hle hx
  have hσE_symm_mem : ∀ x ∈ Esub,
      (d6LaurentEquiv (Fq := Fq) (K := K)).symm x ∈ Esub := by
    have hle : Esub ≤ Esub.comap (d6LaurentEquiv (Fq := Fq) (K := K)).symm.toRingHom := by
      apply Subfield.closure_le.mpr
      rintro x (⟨r, rfl⟩ | hx | ⟨i, rfl⟩)
      · change (d6LaurentEquiv (Fq := Fq) (K := K)).symm
            (algebraMap (RatFunc K) (LaurentSeries K) r) ∈ Esub
        rw [hσbase_inv r]
        exact hbase_mem _
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hsym_base : ∀ y : RatFunc K,
            (d6LaurentEquiv (Fq := Fq) (K := K)).symm
              (algebraMap (RatFunc K) (LaurentSeries K) y) ∈ Esub := by
          intro y
          rw [hσbase_inv y]
          exact hbase_mem _
        have hstep := congrArg (fun z => (d6LaurentEquiv (Fq := Fq) (K := K)).symm z) hσω
        simp only [RingEquiv.symm_apply_apply, map_mul] at hstep
        have hsymω : (d6LaurentEquiv (Fq := Fq) (K := K)).symm (H ω) =
            ((d6LaurentEquiv (Fq := Fq) (K := K)).symm aL)⁻¹ * H ω := by
          have hmul : ((d6LaurentEquiv (Fq := Fq) (K := K)).symm aL) *
              ((d6LaurentEquiv (Fq := Fq) (K := K)).symm (H ω)) = H ω := hstep.symm
          have hne : (d6LaurentEquiv (Fq := Fq) (K := K)).symm aL ≠ 0 := by
            intro h0
            apply haL_ne
            apply (d6LaurentEquiv (Fq := Fq) (K := K)).symm.injective
            rw [map_zero]
            exact h0
          calc (d6LaurentEquiv (Fq := Fq) (K := K)).symm (H ω)
              = 1 * (d6LaurentEquiv (Fq := Fq) (K := K)).symm (H ω) := (one_mul _).symm
            _ = ((d6LaurentEquiv (Fq := Fq) (K := K)).symm aL)⁻¹ *
                  (d6LaurentEquiv (Fq := Fq) (K := K)).symm aL *
                  (d6LaurentEquiv (Fq := Fq) (K := K)).symm (H ω) := by
                rw [inv_mul_cancel₀ hne, one_mul]
            _ = ((d6LaurentEquiv (Fq := Fq) (K := K)).symm aL)⁻¹ *
                  (((d6LaurentEquiv (Fq := Fq) (K := K)).symm aL) *
                    (d6LaurentEquiv (Fq := Fq) (K := K)).symm (H ω)) := by ring
            _ = ((d6LaurentEquiv (Fq := Fq) (K := K)).symm aL)⁻¹ * H ω := by rw [hmul]
        change (d6LaurentEquiv (Fq := Fq) (K := K)).symm (H ω) ∈ Esub
        rw [hsymω]
        have hsym_aL : (d6LaurentEquiv (Fq := Fq) (K := K)).symm aL ∈ Esub := by
          dsimp [aL]
          exact hsym_base aRat
        exact Esub.mul_mem (Esub.inv_mem hsym_aL) hω_mem
      · change (d6LaurentEquiv (Fq := Fq) (K := K)).symm (W i) ∈ Esub
        have hsym_base : ∀ y : RatFunc K,
            (d6LaurentEquiv (Fq := Fq) (K := K)).symm
              (algebraMap (RatFunc K) (LaurentSeries K) y) ∈ Esub := by
          intro y
          rw [hσbase_inv y]
          exact hbase_mem _
        have hstep := congrArg (fun z => (d6LaurentEquiv (Fq := Fq) (K := K)).symm z) (hσW i)
        simp only [RingEquiv.symm_apply_apply, map_add] at hstep
        have hsymW : (d6LaurentEquiv (Fq := Fq) (K := K)).symm (W i) =
            W i - (d6LaurentEquiv (Fq := Fq) (K := K)).symm (dL i) := by
          conv_rhs => rw [hstep]
          ring
        rw [hsymW]
        have hsym_dL : (d6LaurentEquiv (Fq := Fq) (K := K)).symm (dL i) ∈ Esub := by
          dsimp [dL]
          exact hsym_base (dRat i)
        exact Esub.sub_mem (hW_mem i) hsym_dL
    intro x hx
    exact hle hx
  let σEhom : Esub →+* Esub :=
    { toFun := fun x => ⟨d6LaurentEquiv (Fq := Fq) (K := K) x, hσE_mem x x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext
        (map_add (d6LaurentEquiv (Fq := Fq) (K := K)).toRingHom (x : LaurentSeries K) (y : LaurentSeries K))
      map_mul' := fun x y => Subtype.ext
        (map_mul (d6LaurentEquiv (Fq := Fq) (K := K)).toRingHom (x : LaurentSeries K) (y : LaurentSeries K)) }
  have hσE_bij : Function.Bijective σEhom := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply (d6LaurentEquiv (Fq := Fq) (K := K)).injective
      exact congrArg Subtype.val h
    · intro y
      refine ⟨⟨(d6LaurentEquiv (Fq := Fq) (K := K)).symm y, hσE_symm_mem y y.2⟩, ?_⟩
      apply Subtype.ext
      dsimp [σEhom]
      exact (d6LaurentEquiv (Fq := Fq) (K := K)).apply_symm_apply y
  let σE : Esub ≃+* Esub := RingEquiv.ofBijective σEhom hσE_bij
  let B0L : Subfield (LaurentSeries K) :=
    (algebraMap (RatFunc K) (LaurentSeries K)).fieldRange
  let B : Subfield Esub := B0L.comap Esub.subtype
  let Kc : Subfield Esub :=
    { carrier := {x | σE x = x}
      one_mem' := by change σE 1 = 1; exact map_one σE
      mul_mem' := fun {x y} hx hy => by
        change σE (x * y) = x * y
        rw [map_mul, hx, hy]
      add_mem' := fun {x y} hx hy => by
        change σE (x + y) = x + y
        rw [map_add, hx, hy]
      zero_mem' := by change σE 0 = 0; exact map_zero σE
      neg_mem' := fun {x} hx => by
        change σE (-x) = -x
        rw [map_neg, hx]
      inv_mem' := fun {x} hx => by
        change σE x⁻¹ = x⁻¹
        rw [map_inv₀, hx] }
  have hσB0L : ∀ y ∈ B0L,
      d6LaurentEquiv (Fq := Fq) (K := K) y ∈ B0L := by
    intro y hy
    obtain ⟨r, rfl⟩ := (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mp hy
    rw [hσbase r]
    exact (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mpr ⟨_, rfl⟩
  have hσB : ∀ x ∈ B, σE x ∈ B := by
    intro x hx
    change (x : LaurentSeries K) ∈ B0L at hx
    change d6LaurentEquiv (Fq := Fq) (K := K) (x : LaurentSeries K) ∈ B0L
    exact hσB0L x hx
  have hE_sub_fracR : Esub ≤ d6FracR (K := K) := by
    apply Subfield.closure_le.mpr
    rintro x (⟨r, rfl⟩ | hx | ⟨i, rfl⟩)
    · change algebraMap (RatFunc K) (LaurentSeries K) r ∈ d6FracR (K := K)
      exact d6_rat_mem_fracR r
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨ω, 1, hω_restricted, PowerSeries.isRestricted_one 1, one_ne_zero, by simp [H]⟩
    · change W i ∈ d6FracR (K := K)
      exact d6_logCoord_mem_fracR ω hω_restricted hω_ne i.1.1
  have hKcB : Kc ≤ B := by
    intro x hx
    have hfixx : σE x = x := hx
    have hfixL : d6LaurentEquiv (Fq := Fq) (K := K) (x : LaurentSeries K) = x :=
      congrArg Subtype.val hfixx
    have hxfrac : (x : LaurentSeries K) ∈ d6FracR (K := K) := hE_sub_fracR x.2
    have hconst : IsConstRat (Fq := Fq) (x : LaurentSeries K) :=
      d6_fixed_isConstRat hxfrac hfixL
    obtain ⟨r, hr⟩ := d6_isConstRat_mem_algRange hconst
    change (x : LaurentSeries K) ∈ B0L
    exact (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mpr ⟨r, hr⟩
  let yE : I → Esub := fun i => ⟨W i, hW_mem i⟩
  let dE : I → Esub := fun i => ⟨dL i, hd_mem i⟩
  have hyE : ∀ i : I, σE (yE i) = yE i + dE i := by
    intro i
    apply Subtype.ext
    dsimp [σE, σEhom, yE, dE]
    exact hσW i
  have hdE : ∀ i : I, dE i ∈ B := by
    intro i
    change (dL i : LaurentSeries K) ∈ B0L
    exact (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mpr
      ⟨dRat i, rfl⟩
  have halg_injL : Function.Injective (algebraMap K (LaurentSeries K)) := by
    intro a b h
    apply HahnSeries.C_injective (Γ := ℤ) (R := K)
    simpa [LaurentSeries.algebraMap_apply] using h
  haveI hcharL : CharP (LaurentSeries K) (ringChar K) :=
    charP_of_injective_ringHom (f := algebraMap K (LaurentSeries K)) halg_injL (ringChar K)
  haveI hcharE : CharP Esub (ringChar K) :=
    Esub.subtype.charP (fun x y h => Subtype.ext h) (ringChar K)
  have hzero_const : IsConstRat (Fq := Fq) (0 : LaurentSeries K) := by
    refine ⟨0, 1, one_ne_zero, fun n => ?_, fun n => ?_, ?_⟩
    · simp only [Polynomial.coeff_zero]
      exact zero_pow Fintype.card_ne_zero
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp
    · simp [Polynomial.coe_one]
  have hW_ind : AlgebraicIndependent B yE := by
    by_contra hdep
    obtain ⟨V, c, g, hgB, hcKc, ⟨i0, v0, hne0⟩, hrel⟩ :=
      exists_additive_relation (E := Esub) (ringChar K)
        σE B Kc hσB hKcB (fun x hx => hx) yE dE hdE hyE hdep
    let cL : Fin (N + 1) → Fin V → LaurentSeries K := fun m v =>
      if h : 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1 then (c ⟨m, h⟩ v : LaurentSeries K) else 0
    have hcL : ∀ m v, IsConstRat (Fq := Fq) (cL m v) := by
      intro m v
      by_cases h : 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1
      · simp only [cL, dif_pos h]
        have hxK : c ⟨m, h⟩ v ∈ Kc := hcKc ⟨m, h⟩ v
        have hfixσ : σE (c ⟨m, h⟩ v) = c ⟨m, h⟩ v := hxK
        have hfixL : d6LaurentEquiv (Fq := Fq) (K := K)
            ((c ⟨m, h⟩ v : Esub) : LaurentSeries K) =
              ((c ⟨m, h⟩ v : Esub) : LaurentSeries K) := congrArg Subtype.val hfixσ
        have hfrac : ((c ⟨m, h⟩ v : Esub) : LaurentSeries K) ∈ d6FracR (K := K) :=
          hE_sub_fracR (c ⟨m, h⟩ v).2
        exact d6_fixed_isConstRat hfrac hfixL
      · simp only [cL, dif_neg h]
        exact hzero_const
    have hsuppL : ∀ m v, (m.1 = 0 ∨ ringChar K ∣ m.1) → cL m v = 0 := by
      intro m v hm
      have hnot : ¬ (1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1) := by
        rcases hm with h0 | hd
        · omega
        · exact fun h => h.2 hd
      simp [cL, dif_neg hnot]
    have hneL : ∃ (m : Fin (N + 1)) (v : Fin V),
        1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1 ∧ cL m v ≠ 0 := by
      refine ⟨i0.1, v0, i0.2.1, i0.2.2, ?_⟩
      simp only [cL, dif_pos i0.2]
      intro h0
      apply hne0
      apply Subtype.ext h0
    have hgRange : (g : LaurentSeries K) ∈ B0L := hgB
    obtain ⟨gRat, hgRat⟩ :=
      (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mp hgRange
    have hrelL : (∑ i : I, ∑ v : Fin V, (c i v : LaurentSeries K) *
        (dL i) ^ (ringChar K ^ (v : ℕ))) =
        d6LaurentEquiv (Fq := Fq) (K := K) (g : LaurentSeries K) - (g : LaurentSeries K) := by
      have := congrArg Subtype.val hrel
      simpa [dE, σE, σEhom, map_sum, map_mul, map_pow, map_sub] using this
    let baseD : ℕ → LaurentSeries K := fun m =>
      (-1 : LaurentSeries K) ^ (m - 1) *
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)))⁻¹ ^ m
    have hsum_filter : (∑ m : Fin (N + 1), ∑ v : Fin V,
        cL m v * baseD m.1 ^ (ringChar K ^ (v : ℕ))) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) =>
            1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1),
          ∑ v : Fin V, cL m v * baseD m.1 ^ (ringChar K ^ (v : ℕ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hp : 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1
      · simp [hp]
      · simp [cL, dif_neg hp]
    have hsumI : (∑ m : Fin (N + 1), ∑ v : Fin V,
        cL m v * baseD m.1 ^ (ringChar K ^ (v : ℕ))) =
        ∑ i : I, ∑ v : Fin V, (c i v : LaurentSeries K) *
          (dL i) ^ (ringChar K ^ (v : ℕ)) := by
      rw [hsum_filter]
      rw [Finset.sum_subtype
        (p := fun m : Fin (N + 1) => 1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1)
        (s := Finset.univ.filter (fun m : Fin (N + 1) =>
            1 ≤ m.1 ∧ ¬ ringChar K ∣ m.1)) (h := fun x => by simp)
        (f := fun m : Fin (N + 1) => ∑ v : Fin V,
          cL m v * baseD m.1 ^ (ringChar K ^ (v : ℕ)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcval : cL (i : Fin (N + 1)) v = (c i v : LaurentSeries K) := by
        simp [cL, dif_pos i.2]
      rw [hcval]
      have hd := hdL_eq i
      dsimp only [baseD]
      rw [← hd]
    have hσg : d6LaurentEquiv (Fq := Fq) (K := K) (g : LaurentSeries K) =
        (algebraMap (RatFunc K) (LaurentSeries K) gRat).map (qPowZeroHom Fq) := by
      rw [← hgRat, d6LaurentEquiv_apply]
      exact (d6_map_qPow_eq_frob
        (f := algebraMap (RatFunc K) (LaurentSeries K) gRat)).symm
    have heqL : (∑ m : Fin (N + 1), ∑ v : Fin V,
        cL m v * baseD m.1 ^ (ringChar K ^ (v : ℕ))) =
        (algebraMap (RatFunc K) (LaurentSeries K) gRat).map (qPowZeroHom Fq) -
          algebraMap (RatFunc K) (LaurentSeries K) gRat := by
      rw [hsumI, hrelL, hσg, hgRat]
    have hno := ghost_no_identity (Fq := Fq) (K := K) N V cL hcL hneL hsuppL gRat
    apply hno
    simpa [baseD] using heqL
  let ωE : Esub := ⟨H ω, hω_mem⟩
  let aE : Esub := ⟨aL, hbase_mem aRat⟩
  have hωE_ne : ωE ≠ 0 := by
    intro h0
    apply hHω_ne
    exact congrArg Subtype.val h0
  have haE_memB : aE ∈ B := by
    change aL ∈ B0L
    exact (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mpr
      ⟨aRat, rfl⟩
  have hσEω : σE ωE = aE * ωE := by
    apply Subtype.ext
    dsimp [σE, σEhom, aE, ωE]
    exact hσω
  have hno_mult : ∀ (c : Esub) (k : ℤ), c ∈ B → c ≠ 0 → k ≠ 0 → σE c ≠ aE ^ k * c := by
    intro c k hcB hc0 hk hEq
    change (c : LaurentSeries K) ∈ B0L at hcB
    obtain ⟨r, hr⟩ :=
      (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mp hcB
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hc0
      apply Subtype.ext
      rw [← hr, h0, map_zero]
      rfl
    have hEqL : d6LaurentEquiv (Fq := Fq) (K := K) (c : LaurentSeries K) =
        aL ^ k * (c : LaurentSeries K) := by
      have hval := congrArg Subtype.val hEq
      have hpowval : Esub.subtype (aE ^ k) = aL ^ k := by
        have h := map_zpow₀ Esub.subtype aE k
        simpa [aE] using h
      change d6LaurentEquiv (c : LaurentSeries K) =
        Esub.subtype (aE ^ k) * (c : LaurentSeries K) at hval
      rw [hpowval] at hval
      exact hval
    rw [← hr] at hEqL
    rw [hσbase r] at hEqL
    have hpow : aL ^ k = algebraMap (RatFunc K) (LaurentSeries K) (aRat ^ k) := by
      dsimp [aL]
      exact (map_zpow₀ (algebraMap (RatFunc K) (LaurentSeries K)) aRat k).symm
    rw [hpow, ← map_mul] at hEqL
    have hEqR : D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r = aRat ^ k * r :=
      RingHom.injective (algebraMap (RatFunc K) (LaurentSeries K)) hEqL
    have hno_pos : ∀ r : RatFunc K, r ≠ 0 → ∀ d : ℕ, 0 < d →
        D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r ≠ aRat ^ d * r := by
      intro r hr d hd heq
      obtain ⟨P, Q, hQmem, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
      have hQ : Q ≠ 0 := nonZeroDivisors.ne_zero hQmem
      have hP : P ≠ 0 := by
        intro hP0
        apply hr
        rw [hP0, map_zero, zero_div]
      let Lp : Polynomial K := Polynomial.X - Polynomial.C (theta Fq K)
      let φ : K →+* K := qPowRingHom_Denis_Basic Fq K
      have haRat_def : aRat = algebraMap (Polynomial K) (RatFunc K) Lp := rfl
      have hLp_ne : Lp ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hPmap_ne : P.map φ ≠ 0 :=
        (Polynomial.map_ne_zero_iff (qPowRingHom_Denis_Basic Fq K).injective).mpr hP
      have hQmap_ne : Q.map φ ≠ 0 :=
        (Polynomial.map_ne_zero_iff (qPowRingHom_Denis_Basic Fq K).injective).mpr hQ
      have hPalg_ne : algebraMap (Polynomial K) (RatFunc K) P ≠ 0 := by
        intro h0
        apply hP
        apply IsFractionRing.injective (Polynomial K) (RatFunc K)
        simpa using h0
      have hQalg_ne : algebraMap (Polynomial K) (RatFunc K) Q ≠ 0 := by
        intro h0
        apply hQ
        apply IsFractionRing.injective (Polynomial K) (RatFunc K)
        simpa using h0
      have hPmap_alg_ne : algebraMap (Polynomial K) (RatFunc K) (P.map φ) ≠ 0 := by
        intro h0
        apply hPmap_ne
        apply IsFractionRing.injective (Polynomial K) (RatFunc K)
        simpa using h0
      have hQmap_alg_ne : algebraMap (Polynomial K) (RatFunc K) (Q.map φ) ≠ 0 := by
        intro h0
        apply hQmap_ne
        apply IsFractionRing.injective (Polynomial K) (RatFunc K)
        simpa using h0
      rw [D6a.sigT_div φ d6_qPow_bijective.1 P Q] at heq
      rw [haRat_def, ← map_pow] at heq
      have hden1 : algebraMap (Polynomial K) (RatFunc K) (Q.map φ) ≠ 0 := hQmap_alg_ne
      have hden2 : algebraMap (Polynomial K) (RatFunc K) Q ≠ 0 := hQalg_ne
      field_simp [hden1, hden2] at heq
      simp only [map_mul, map_pow] at heq
      have hpoly : P.map φ * Q = Lp ^ d * P * Q.map φ := by
        apply IsFractionRing.injective (Polynomial K) (RatFunc K)
        simp only [map_mul, map_pow]
        linear_combination heq
      have hw := weights_eq_zero (Fq := Fq) (K := K) P Q hP hQ d ?_
      · exact hd.ne' hw
      · rw [coeffPow_coe_polynomial, coeffPow_coe_polynomial]
        have hps := congrArg (fun z : Polynomial K => (z : PowerSeries K)) hpoly
        simpa [Lp, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
          Polynomial.coe_X, Polynomial.coe_C] using hps
    rcases lt_or_gt_of_ne hk with hkneg | hkpos
    · let n := Int.toNat (-k)
      have hn_pos : 0 < n := by
        dsimp [n]
        have h : ((-k : ℤ).toNat : ℤ) = -k :=
          Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k by omega)
        by_contra hle
        have hn0 : (-k).toNat = 0 := Nat.eq_zero_of_not_pos hle
        rw [hn0] at h
        omega
      have hnk : k = -(n : ℤ) := by
        have h : ((-k : ℤ).toNat : ℤ) = -k :=
          Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k by omega)
        dsimp [n]
        omega
      have hEqR' : D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r =
          aRat ^ (-(n : ℤ)) * r := by simpa [hnk] using hEqR
      have hsig_inv : D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 (r⁻¹) =
          (D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r)⁻¹ := by
        apply RingHom.injective (algebraMap (RatFunc K) (LaurentSeries K))
        have h1 : algebraMap (RatFunc K) (LaurentSeries K)
            (D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 (r⁻¹)) =
            D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
              (algebraMap (RatFunc K) (LaurentSeries K) r⁻¹) :=
          D6a.algebraMap_sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r⁻¹
        have h2 : algebraMap (RatFunc K) (LaurentSeries K)
            (D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r) =
            D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
              (algebraMap (RatFunc K) (LaurentSeries K) r) :=
          D6a.algebraMap_sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r
        have halg_inv : algebraMap (RatFunc K) (LaurentSeries K) r⁻¹ =
            (algebraMap (RatFunc K) (LaurentSeries K) r)⁻¹ :=
          map_inv₀ (algebraMap (RatFunc K) (LaurentSeries K)) r
        have hfrob_inv : D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
              (algebraMap (RatFunc K) (LaurentSeries K) r)⁻¹ =
            (D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
              (algebraMap (RatFunc K) (LaurentSeries K) r))⁻¹ :=
          map_inv₀ (D6a.frobRH (qPowRingHom_Denis_Basic Fq K))
            (algebraMap (RatFunc K) (LaurentSeries K) r)
        calc algebraMap (RatFunc K) (LaurentSeries K)
              (D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 (r⁻¹))
            = D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
                (algebraMap (RatFunc K) (LaurentSeries K) r⁻¹) := h1
          _ = D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
                ((algebraMap (RatFunc K) (LaurentSeries K) r)⁻¹) := by rw [halg_inv]
          _ = (D6a.frobRH (qPowRingHom_Denis_Basic Fq K)
                (algebraMap (RatFunc K) (LaurentSeries K) r))⁻¹ := hfrob_inv
          _ = (algebraMap (RatFunc K) (LaurentSeries K)
                (D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r))⁻¹ :=
              congrArg Inv.inv h2.symm
          _ = algebraMap (RatFunc K) (LaurentSeries K)
                ((D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r)⁻¹) :=
              (map_inv₀ (algebraMap (RatFunc K) (LaurentSeries K))
                (D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r)).symm
      have hinv_eq : D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 (r⁻¹) =
          aRat ^ n * r⁻¹ := by
        rw [hsig_inv, hEqR']
        rw [mul_inv]
        rw [zpow_neg, inv_inv, zpow_natCast]
      exact hno_pos r⁻¹ (inv_ne_zero hr_ne) n hn_pos hinv_eq
    · let d := k.toNat
      have hd_pos : 0 < d := by
        dsimp [d]
        have h : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hkpos.le
        by_contra hle
        have hk0 : k.toNat = 0 := Nat.eq_zero_of_not_pos hle
        rw [hk0] at h
        omega
      have hkd : k = (d : ℤ) := by
        dsimp [d]
        exact (Int.toNat_of_nonneg hkpos.le).symm
      have hEqR' : D6a.sigT (qPowRingHom_Denis_Basic Fq K) d6_qPow_bijective.1 r =
          aRat ^ d * r := by simpa [hkd, zpow_natCast] using hEqR
      exact hno_pos r hr_ne d hd_pos hEqR' 
  have hE_ind : AlgebraicIndependent B (Option.elim' ωE yE : Option I → Esub) :=
    algebraicIndependent_option_of_mul σE B hσB yE dE hdE hyE hW_ind ωE aE
      hωE_ne haE_memB hσEω hno_mult
  let eHom : RatFunc K →+* B :=
    { toFun := fun r =>
        ⟨⟨algebraMap (RatFunc K) (LaurentSeries K) r, hbase_mem r⟩, by
          change algebraMap (RatFunc K) (LaurentSeries K) r ∈ B0L
          exact (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mpr
            ⟨r, rfl⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one _))
      map_zero' := Subtype.ext (Subtype.ext (map_zero _))
      map_add' := fun r s => Subtype.ext (Subtype.ext (map_add _ r s))
      map_mul' := fun r s => Subtype.ext (Subtype.ext (map_mul _ r s)) }
  have heHom_bij : Function.Bijective eHom := by
    constructor
    · intro r s h
      apply RingHom.injective (algebraMap (RatFunc K) (LaurentSeries K))
      have hv := congrArg (fun x : B => ((x : Esub) : LaurentSeries K)) h
      simpa [eHom] using hv
    · intro b
      have hbB : ((b : Esub) : LaurentSeries K) ∈ B0L := b.2
      obtain ⟨r, hr⟩ :=
        (RingHom.mem_fieldRange (f := algebraMap (RatFunc K) (LaurentSeries K))).mp hbB
      refine ⟨r, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hr
  let eEquiv : RatFunc K ≃+* B := RingEquiv.ofBijective eHom heHom_bij
  have hcompat : (algebraMap (RatFunc K) (LaurentSeries K)).comp eEquiv.symm.toRingHom =
      Esub.subtype.comp (algebraMap B Esub) := by
    apply RingHom.ext
    intro b
    change algebraMap (RatFunc K) (LaurentSeries K) (eEquiv.symm b) =
      ((algebraMap B Esub b : Esub) : LaurentSeries K)
    have hsym : eHom (eEquiv.symm b) = b := by
      change eEquiv (eEquiv.symm b) = b
      exact eEquiv.apply_symm_apply b
    have hval := congrArg (fun x : B => ((x : Esub) : LaurentSeries K)) hsym
    have halg : algebraMap B Esub b = (b : Esub) := rfl
    rw [halg]
    simpa [eHom] using hval
  have h_ind_L : AlgebraicIndependent (RatFunc K)
      (Esub.subtype ∘ (Option.elim' ωE yE : Option I → Esub)) :=
    AlgebraicIndependent.ringHom_of_comp_eq eEquiv.symm.toRingHom Esub.subtype hE_ind
      eEquiv.symm.surjective (fun x y h => Subtype.ext h) hcompat
  convert h_ind_L using 1
  funext o
  cases o with
  | none => rfl
  | some i => rfl

end DenisAxSchanuel
