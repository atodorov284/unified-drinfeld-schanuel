module

public import UnifiedDrinfeldSchanuel.Denis.PhaseB
public import UnifiedDrinfeldSchanuel.Denis.Supporting

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Supporting statements in the definitions of the development

Existence of Drinfeld data, summability of the defining series and satisfiability of the
hypotheses of Theorem 8, stated with the development's definitions. They are transported to
`Results/FamiliesSupport.lean`.
-/

namespace DenisAxSchanuel

open Family
open scoped RatFunc

universe u v w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### S1, S2: Drinfeld data -/

/-- **S1.** For every `s > 0` and `r > 0` and every field `C ⊇ k` there are Drinfeld data with
`Q₀ = q^s` and rank `r`: the module `φ_T(Z) = θ Z + Z^{Q₀^r}` (`κ_r = 1`, other `κ_j = 0`). -/
theorem exists_drinfeldData (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (s r : ℕ)
    (hs : 0 < s) (hr : 0 < r) :
    ∃ φ : DrinfeldData Fq C, φ.s = s ∧ φ.r = r ∧ φ.κ r = 1 :=
  ⟨{ s := s
     s_pos := hs
     r := r
     r_pos := hr
     κ := fun j => if j = r then 1 else 0
     κ_alg := fun j => by
       split_ifs
       · exact isAlgebraic_one
       · exact isAlgebraic_zero
     κ_top := by simp
     κ_supp := fun j hj => by
       have : j ≠ r := by omega
       simp [this] }, rfl, rfl, by simp⟩

/-- **S2.** `Q₀ = q^s ≥ 2` for all Drinfeld data. -/
theorem two_le_Q0 {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C) :
    2 ≤ φ.Q0 := by
  unfold DrinfeldData.Q0
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  calc 2 ≤ Fintype.card Fq := hq
    _ = Fintype.card Fq ^ 1 := (pow_one _).symm
    _ ≤ Fintype.card Fq ^ φ.s := Nat.pow_le_pow_right (by omega) φ.s_pos

/-! ### S3: summability of the additive series -/

section Summable

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- **S3a.** The series of the input `ξ_i` (`inputCoeff`) is summable (it has one term). -/
theorem summable_inputCoeff (Q : ℕ) (z : K) :
    Summable fun m => (DrinfeldData.inputCoeff : ℕ → K) m * z ^ (Q ^ m) := by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
  simp only [Finset.mem_singleton] at hm
  simp [DrinfeldData.inputCoeff, hm]

/-- **S3b.** The exponential `e_φ(z) = ∑ c_m z^{Q₀^m}` converges at every `z` of a `CinfField`. -/
theorem summable_expCoeff (φ : DrinfeldData Fq K) (z : K) :
    Summable fun m => φ.expCoeff m * z ^ (φ.Q0 ^ m) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  obtain ⟨C₂, hC₂⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  exact DrinfeldData.summable_addConst_of_growth (two_le_Q0 φ) φ.r_pos hC₂ z

/-- **S3c.** The series `γ_{φ,j+1,a}(z)` (`colCoeff a j`) converges at every `z`. -/
theorem summable_colCoeff (φ : DrinfeldData Fq K) (a j : ℕ) (z : K) :
    Summable fun m => φ.colCoeff a j m * z ^ (φ.Q0 ^ m) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  obtain ⟨C, hC⟩ := DrinfeldData.exists_growth_colCoeff (φ := φ) a j
  exact DrinfeldData.summable_addConst_of_growth (two_le_Q0 φ) φ.r_pos hC z

/-- **S3d.** The series `e_φ(z/θ^{b+1})` (`funCoeff b`) converges at every `z`. -/
theorem summable_funCoeff (φ : DrinfeldData Fq K) (b : ℕ) (z : K) :
    Summable fun m => φ.funCoeff b m * z ^ (φ.Q0 ^ m) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  obtain ⟨C, hC⟩ := DrinfeldData.exists_growth_funCoeff (φ := φ) b
  exact DrinfeldData.summable_addConst_of_growth (two_le_Q0 φ) φ.r_pos hC z

/-- **S3e.** The series `e_r^{[a]}(z)` (`carlitzRankHyperCoeff r a`, base `q^r`) converges at
every `z`. -/
theorem summable_carlitzRankHyperCoeff {r : ℕ} (hr : 0 < r) (a : ℕ) (z : K) :
    Summable fun m => carlitzRankHyperCoeff (Fq := Fq) K r a m *
      z ^ ((Fintype.card Fq ^ r) ^ m) :=
  tri_summable_hyper (Fq := Fq) hr a z

/-- **S3 for observations.** Every observation of a family over a `CinfField`, in the arithmetic
convention, has a constant part that is the sum of a summable family: for each observation index
the coefficient sequence `a` used by `obs` satisfies `Summable (m ↦ a_m c_i^{Q₀^m})`. -/
theorem summable_obs_coeff (F : Family Fq K) (c : Fin F.n → K) (x : F.ObsIdx) :
    ∃ a : ℕ → K, Summable (fun m => a m * c x.1 ^ ((F.φ x.1).Q0 ^ m)) ∧
      ∀ 𝔭 : Ideal (MvPowerSeries (Fin F.n) K),
        F.obs (arithEv c) 𝔭 x = F.addVal (arithEv c) 𝔭 (F.φ x.1).Q0 a x.1 := by
  rcases x with ⟨i, _ | _ | ⟨a, j⟩⟩
  · exact ⟨_, summable_inputCoeff _ _, fun _ => rfl⟩
  · exact ⟨_, summable_expCoeff _ _, fun _ => rfl⟩
  · exact ⟨_, summable_colCoeff _ a.1 j.1 _, fun _ => rfl⟩

end Summable

/-! ### Transport of Drinfeld data along algebra maps (for `numCol`) -/

namespace DrinfeldData

/-- Transport of Drinfeld data along a `k`-algebra map of fields. -/
noncomputable def mapAlgHom {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (φ : DrinfeldData Fq A) :
    DrinfeldData Fq B where
  s := φ.s
  s_pos := φ.s_pos
  r := φ.r
  r_pos := φ.r_pos
  κ := fun j => f (φ.κ j)
  κ_alg := fun j => (φ.κ_alg j).algHom f
  κ_top := (map_ne_zero f).mpr φ.κ_top
  κ_supp := fun j hj => by simp [φ.κ_supp j hj]

theorem mapAlgHom_Q0 {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (φ : DrinfeldData Fq A) :
    (φ.mapAlgHom f).Q0 = φ.Q0 := rfl

private theorem theta_algHom {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) : f (theta Fq A) = theta Fq B := by
  simp [theta]

theorem expCoeff_mapAlgHom {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (φ : DrinfeldData Fq A) (m : ℕ) :
    (φ.mapAlgHom f).expCoeff m = f (φ.expCoeff m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [DrinfeldData.expCoeff]
    | succ n =>
      rw [DrinfeldData.expCoeff, DrinfeldData.expCoeff]
      simp only [map_mul, map_inv₀, map_sub, map_pow, map_sum, theta_algHom, mapAlgHom_Q0]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [ih (n - j) (by omega)]
      rfl

theorem funCoeff_mapAlgHom {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A]
    [Algebra (RatFunc Fq) B] (f : A →ₐ[RatFunc Fq] B) (φ : DrinfeldData Fq A) (b m : ℕ) :
    (φ.mapAlgHom f).funCoeff b m = f (φ.funCoeff b m) := by
  unfold DrinfeldData.funCoeff
  rw [map_mul, map_pow, map_inv₀, theta_algHom, expCoeff_mapAlgHom, mapAlgHom_Q0]

/-- The coefficients `κ_j` restricted to the relative algebraic closure `k̄_C`. -/
noncomputable def toAlgClosure {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) : DrinfeldData Fq (algebraicClosure (RatFunc Fq) C) where
  s := φ.s
  s_pos := φ.s_pos
  r := φ.r
  r_pos := φ.r_pos
  κ := fun j => ⟨φ.κ j, mem_algebraicClosure_iff.2 (φ.κ_alg j)⟩
  κ_alg := fun j => Algebra.IsAlgebraic.isAlgebraic _
  κ_top := fun h => φ.κ_top (congrArg Subtype.val h)
  κ_supp := fun j hj => Subtype.ext (φ.κ_supp j hj)

theorem toAlgClosure_mapAlgHom_val {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) :
    φ.toAlgClosure.mapAlgHom (algebraicClosure (RatFunc Fq) C).val = φ := rfl

end DrinfeldData

theorem algEmb_val {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*} [Field M]
    [Algebra (RatFunc Fq) M] (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M)
    (y : algebraicClosure (RatFunc Fq) C) : algEmb ι (y : C) = ι y := by
  rw [algEmb_of_isAlgebraic ι (mem_algebraicClosure_iff.1 y.2)]

/-- The transported coefficients of `e_φ(u/θ^{b+1})` are those of the transported module. -/
theorem algEmb_funCoeff {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*} [Field M]
    [Algebra (RatFunc Fq) M] (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M)
    (φ : DrinfeldData Fq C) (b m : ℕ) :
    algEmb ι (φ.funCoeff b m) = (φ.toAlgClosure.mapAlgHom ι).funCoeff b m := by
  conv_lhs => rw [← DrinfeldData.toAlgClosure_mapAlgHom_val φ]
  rw [DrinfeldData.funCoeff_mapAlgHom, DrinfeldData.funCoeff_mapAlgHom]
  exact algEmb_val ι _

/-- **S3f.** The series inside `numCol` (the transported coefficients of `e_φ(u/θ^{b+1})`,
evaluated at `u ∈ M`) converges, for every `CinfField M` and every embedding `ι` of `k̄_C`. -/
theorem summable_numCol_coeff {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {M : Type*}
    [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (φ : DrinfeldData Fq C) (b : ℕ)
    (z : M) : Summable fun m => algEmb ι (φ.funCoeff b m) * z ^ (φ.Q0 ^ m) := by
  simp only [algEmb_funCoeff]
  exact summable_funCoeff (φ.toAlgClosure.mapAlgHom ι) b z

/-! ### S4: entire series -/

section Entire

private theorem finsupp_prod_const_pow {n : ℕ} (R : ℝ) (t : Fin n →₀ ℕ) :
    t.prod (fun _ k => R ^ k) = ∏ i, R ^ t i :=
  Finsupp.prod_fintype t _ (fun _ => pow_zero R)

/-- A series restricted at a radius `R` with `R ≥ 1` has summable `∑' m, D_m ∏ g_i(m)` whenever
`‖g_i(m)‖ ≤ R^{m_i}` (complete ultrametric target). -/
private theorem summable_of_isRestricted {M : Type*} [NormedField M] [IsUltrametricDist M]
    [CompleteSpace M] {n : ℕ} (R : ℝ) (D : MvPowerSeries (Fin n) M)
    (hD : MvPowerSeries.IsRestricted (fun _ : Fin n => R) D) (g : (Fin n →₀ ℕ) → M)
    (hg : ∀ m, ‖g m‖ ≤ ∏ i, R ^ m i) :
    Summable fun m => MvPowerSeries.coeff m D * g m := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  refine squeeze_zero_norm (fun m => ?_) hD
  rw [norm_mul, finsupp_prod_const_pow]
  exact mul_le_mul_of_nonneg_left (hg m) (norm_nonneg _)

/-- **S4a.** For an entire series `D` (`AlgEntire`), the sum `∑' m, ι(D_m) u^m` defining
`evalEntire ι D u` is the sum of a summable family, at every point `u` of every `CinfField M`
(in the universe of `AlgEntire`) and every embedding `ι`. -/
theorem summable_evalEntire {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    {D : MvPowerSeries (Fin n) C} (hD : AlgEntire.{u, v} Fq D) (M : Type u) [NormedField M]
    [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ι : algebraicClosure (RatFunc Fq) C →ₐ[RatFunc Fq] M) (u : Fin n → M) :
    Summable fun m : Fin n →₀ ℕ => algEmb ι (MvPowerSeries.coeff m D) * ∏ i, u i ^ (m i) := by
  have hM : CinfField Fq M := inferInstance
  haveI : IsUltrametricDist M := hM.ultrametric
  haveI : CompleteSpace M := hM.complete
  set R : ℝ := 1 + ∑ i, ‖u i‖ with hR
  have hRpos : 0 < R := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (u i))
    linarith
  have hui : ∀ i, ‖u i‖ ≤ R := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (u j))
      (Finset.mem_univ i)
    linarith
  have h := summable_of_isRestricted R (mapAlgSeries ι D) (hD M ι R hRpos)
    (fun m => ∏ i, u i ^ (m i)) (fun m => by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hui i) _)
  exact h

/-- Coefficients of a series with algebraic coefficients are unchanged by `mapAlgSeries` along
the inclusion of `k̄_K` into `K`. -/
theorem mapAlgSeries_val_eq {K : Type*} [Field K] [Algebra (RatFunc Fq) K] {n : ℕ}
    (D : MvPowerSeries (Fin n) K)
    (hD : ∀ m, IsAlgebraic (RatFunc Fq) (MvPowerSeries.coeff m D)) :
    mapAlgSeries (algebraicClosure (RatFunc Fq) K).val D = D := by
  ext m
  show algEmb _ (MvPowerSeries.coeff m D) = _
  rw [algEmb_of_isAlgebraic _ (hD m)]
  rfl

/-- **S4b.** In setting (N), for a collection `D` with coefficients in one finite extension of
`k` (`FiniteCoeffs`) and entire (`AlgEntire`, `K : Type u`), every coefficient
`∑' m, D_m ∏ binom(m_i, β_i) c_i^{m_i - β_i}` of the Taylor expansion `shiftSeries c (D j)` is
the sum of a summable family. So `D(c + X)` is the genuine Taylor expansion. -/
theorem summable_shiftSeries_coeff {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] {n : ℕ} {J : Type*} {D : J → MvPowerSeries (Fin n) K}
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j)) (c : Fin n → K)
    (j : J) (β : Fin n →₀ ℕ) :
    Summable fun m : Fin n →₀ ℕ => MvPowerSeries.coeff m (D j) *
      ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i) := by
  have hK : CinfField Fq K := inferInstance
  haveI : IsUltrametricDist K := hK.ultrametric
  haveI : CompleteSpace K := hK.complete
  obtain ⟨k₀, hk₀, hmem⟩ := hDfin
  have halg : ∀ m, IsAlgebraic (RatFunc Fq) (MvPowerSeries.coeff m (D j)) := fun m => by
    have : IsAlgebraic (RatFunc Fq) (⟨_, hmem j m⟩ : k₀) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).1 this
  set R : ℝ := 1 + ∑ i, ‖c i‖ with hR
  have hsum := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (c i))
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hci : ∀ i, ‖c i‖ ≤ R := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (c j))
      (Finset.mem_univ i)
    linarith
  have hres := hDent j K (algebraicClosure (RatFunc Fq) K).val R hRpos
  rw [mapAlgSeries_val_eq _ halg] at hres
  refine summable_of_isRestricted R (D j) hres _ (fun m => ?_)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_mul, norm_pow]
  calc ‖(((m i).choose (β i) : ℕ) : K)‖ * ‖c i‖ ^ (m i - β i)
      ≤ 1 * R ^ (m i - β i) := mul_le_mul (IsUltrametricDist.norm_natCast_le_one K _)
          (pow_le_pow_left₀ (norm_nonneg _) (hci i) _) (by positivity) zero_le_one
    _ ≤ R ^ m i := by
          rw [one_mul]
          exact pow_le_pow_right₀ hR1 (Nat.sub_le _ _)

end Entire

/-! ### S5, S6: exponential coefficients -/

/-- **S5.** The exponential coefficients of `C^{(r)}` are the zeroth hyperderivative
coefficients: `(carlitzRankData r).expCoeff = carlitzRankHyperCoeff r 0`. So the two encodings
of `e_r` in `cor:carlitz` (as `obs ⟨i, inr (inl ())⟩` and as `hyperObs r ev 𝔭 i 0`) agree.
Re-export of `expCoeffF_eq_hyperCoeff_zero` (`Denis/PhaseBTri.lean`). -/
theorem carlitzRankData_expCoeff_eq_hyperCoeff_zero {C : Type*} [Field C]
    [Algebra (RatFunc Fq) C] (r : ℕ) (hr : 0 < r) :
    (carlitzRankDataF (Fq := Fq) (C := C) r hr).expCoeff =
      carlitzRankHyperCoeff (Fq := Fq) C r 0 :=
  expCoeffF_eq_hyperCoeff_zero r hr

/-- **S5, observations.** For a family of Carlitz modules `C^{(r_i)}`, the exponential
observation `e_{r_i}(ξ_i)` equals `e_{r_i}^{[0]}(ξ_i)` (`hyperObs r ev 𝔭 i 0`). -/
theorem hyperObs_zero_eq_obs {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)
    (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i))
    (ev : ℕ → (ℕ → C) → Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (i : Fin F.n) :
    F.hyperObs r ev 𝔭 i 0 = F.obs ev 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩ := by
  simp only [Family.hyperObs, Family.obs, hφ i, carlitzRankData_expCoeff_eq_hyperCoeff_zero]
  rfl

private theorem theta_pow_sub_theta_ne_zero' {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    {m : ℕ} (hm : 1 < m) : theta Fq C ^ m - theta Fq C ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap (RatFunc Fq) C) :=
    RingHom.injective (algebraMap (RatFunc Fq) C)
  have hzero : algebraMap (RatFunc Fq) C (RatFunc.X ^ m - RatFunc.X) = 0 := by
    have h1 : algebraMap (RatFunc Fq) C (RatFunc.X ^ m - RatFunc.X) =
        theta Fq C ^ m - theta Fq C := by
      rw [map_sub, map_pow]
      rfl
    rw [h1, h]
  have hpoly : (Polynomial.X ^ m - Polynomial.X : Polynomial Fq) = 0 := by
    refine RatFunc.algebraMap_injective Fq ?_
    apply hinj
    rw [map_zero]
    simpa [map_sub, map_pow, RatFunc.algebraMap_X] using hzero
  exact Polynomial.X_pow_sub_X_ne_zero hm hpoly

/-- **S6.** The recursion `crec` of the preprint, multiplied out:
`(θ^{Q₀^{n+1}} - θ) c_{n+1} = ∑_{j=1}^{min(n+1,r)} κ_j c_{n+1-j}^{Q₀^j}`, with `c_0 = 1`
(`expCoeff_zero`). This is the coefficientwise form of the functional equation
`e_φ(θ Z) = φ_T(e_φ(Z))`. -/
theorem expCoeff_succ_mul {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C) (n : ℕ) :
    (theta Fq C ^ (φ.Q0 ^ (n + 1)) - theta Fq C) * φ.expCoeff (n + 1) =
      ∑ j ∈ Finset.range (min (n + 1) φ.r), φ.κ (j + 1) * φ.expCoeff (n - j) ^ (φ.Q0 ^ (j + 1)) := by
  have hQ : 1 < φ.Q0 ^ (n + 1) :=
    Nat.one_lt_pow (Nat.succ_ne_zero n) (by have := two_le_Q0 φ; omega)
  rw [DrinfeldData.expCoeff, mul_inv_cancel_left₀ (theta_pow_sub_theta_ne_zero' hQ)]

theorem expCoeff_zero {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (φ : DrinfeldData Fq C) :
    φ.expCoeff 0 = 1 := by
  rw [DrinfeldData.expCoeff]

/-! ### S7: polynomials over `k` are admissible collections `𝒟` -/

section Polynomial

/-- **S7a.** Any collection of polynomials with coefficients in `k`, viewed in `C⟦X⟧`, has all
coefficients in one finite extension of `k` (namely `k` itself). -/
theorem finiteCoeffs_polynomial {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    {J : Type*} (p : J → MvPolynomial (Fin n) (RatFunc Fq)) :
    FiniteCoeffs Fq (fun j => (((p j).map (algebraMap (RatFunc Fq) C) :
      MvPolynomial (Fin n) C) : MvPowerSeries (Fin n) C)) := by
  refine ⟨⊥, inferInstance, fun j m => ?_⟩
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact IntermediateField.algebraMap_mem _ _

/-- **S7b.** A polynomial with coefficients in `k`, viewed in `C⟦X⟧`, is entire (`AlgEntire`):
its transport to every `CinfField` is restricted of every radius (finite support). -/
theorem algEntire_polynomial {C : Type v} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    (p : MvPolynomial (Fin n) (RatFunc Fq)) :
    AlgEntire.{u, v} Fq (((p.map (algebraMap (RatFunc Fq) C) :
      MvPolynomial (Fin n) C) : MvPowerSeries (Fin n) C)) := by
  intro M _ _ _ ι ρ _
  apply isRestricted_of_finite_supp _ _ p.support
  intro t ht
  show algEmb ι (MvPowerSeries.coeff t _) = 0
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp ht,
    map_zero, algEmb_zero]

end Polynomial

/-! ### S8: `CinfField`s in every universe -/

/-- Universe-polymorphic transport of algebraic closedness along a ring isomorphism (Mathlib's
`IsAlgClosed.of_ringEquiv` requires both fields in one universe; same proof). -/
theorem isAlgClosed_of_ringEquiv' {k k' : Type*} [Field k] [Field k'] (e : k ≃+* k')
    [IsAlgClosed k] : IsAlgClosed k' := by
  apply IsAlgClosed.of_exists_root
  intro p hmp hp
  have hpe : Polynomial.degree (p.map e.symm.toRingHom) ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hp)
  rcases IsAlgClosed.exists_root (k := k) (p.map e.symm.toRingHom) hpe with ⟨x, hx⟩
  use e x
  rw [Polynomial.IsRoot] at hx
  apply e.symm.injective
  rw [map_zero, ← hx]
  clear hx hpe hp hmp
  induction p using Polynomial.induction_on <;> simp_all

/-- **S8.** A `CinfField` exists in every universe `max w u` (with `Fq : Type w`): the lift
`ULift (Cinf Fq)` of `C_∞`. So the quantifications `∀ M : Type u, [CinfField Fq M] → ...` in
`AlgEntire` and `NumColHyp` are never vacuous when `Fq` lives in a universe `≤ u`. -/
theorem exists_cinfField_ulift (Fq : Type w) [Field Fq] [Fintype Fq] :
    ∃ (K : Type (max w u)) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K), CinfField Fq K := by
  letI : NormedField (ULift.{u} (Cinf Fq)) :=
    { ULift.normedCommRing, ULift.field with
      norm_mul := fun a b => norm_mul a.down b.down }
  have hC : CinfField Fq (Cinf Fq) := inferInstance
  refine ⟨ULift.{u} (Cinf Fq), this, inferInstance, ?_⟩
  haveI : IsUltrametricDist (Cinf Fq) := hC.ultrametric
  haveI : CompleteSpace (Cinf Fq) := hC.complete
  haveI : IsAlgClosed (Cinf Fq) := hC.algClosed
  refine ⟨⟨fun x y z => IsUltrametricDist.dist_triangle_max x.down y.down z.down⟩,
    ULift.instCompleteSpace, isAlgClosed_of_ringEquiv' ULift.ringEquiv.symm, ?_, ?_⟩
  · exact hC.norm_theta
  · intro c hc
    exact hC.norm_const c hc

/-! ### Non-vacuity of the hypotheses of the transfer statements -/

section NonVacuity

/-- A family with `n` inputs, all modules `C^{(1)}` (the Carlitz module, `Q₀ = q`) and all
lengths `1`. -/
noncomputable def carlitzOneFamily (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (n : ℕ) :
    Family Fq C where
  n := n
  φ := fun _ => carlitzRankDataF 1 Nat.one_pos
  l := fun _ => 1
  l_pos := fun _ => Nat.one_pos

theorem bot_isPrime_mvPowerSeries (C : Type*) [Field C] (n : ℕ) :
    (⊥ : Ideal (MvPowerSeries (Fin n) C)).IsPrime := Ideal.isPrime_bot

theorem zero_le_ringKrullDim_S {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C) :
    ((0 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (F.S ⊥) := by
  haveI : (⊥ : Ideal (MvPowerSeries (Fin F.n) C)).IsPrime := Ideal.isPrime_bot
  exact_mod_cast ringKrullDim_nonneg_of_nontrivial

/-- **Non-vacuity, first assertion of `thm:transfer`.** For every field `C ⊇ k` and every `n`
there is a family with `n` inputs, a prime `𝔭` of `C⟦X⟧` (`𝔭 = 0`), an admissible `h` and a `D₀`
with a witness for the hypothesis `hD` of `theoremA_relative` (`relEv`) and of
`theoremA_arithmetic` (any `ev`). (The witness is `h = D₀ = 0`; positive `D₀` is the content of
the functional results, see `transfer_second_hyps_nonvacuous_rel` for the second assertion.) -/
theorem transfer_first_hyps_nonvacuous (C : Type*) [Field C] [Algebra (RatFunc Fq) C] (n : ℕ)
    (ev : ℕ → (ℕ → C) → Fin n → C) :
    ∃ (F : Family Fq C) (hn : F.n = n) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (_ : 𝔭.IsPrime)
      (h : ℕ) (_ : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) (D₀ : ℕ),
      ∃ s : Finset F.FunIdx, s.card = D₀ ∧
        AlgebraicIndependent (RatFunc (F.L 𝔭))
          (fun j : s => (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (F.funCol (hn ▸ ev) 𝔭 j.1) :
            LaurentSeries (F.L 𝔭))) := by
  haveI : (⊥ : Ideal (MvPowerSeries (Fin (carlitzOneFamily (Fq := Fq) C n).n) C)).IsPrime :=
    Ideal.isPrime_bot
  refine ⟨carlitzOneFamily C n, rfl, ⊥, inferInstance, 0, zero_le_ringKrullDim_S _, 0, ∅, rfl, ?_⟩
  exact algebraicIndependent_empty_type

/-- The nonempty collection `𝒟` of linear forms used for non-vacuity: `R = univ`. -/
theorem nonempty_linIdx (C : Type*) [Field C] [Algebra (RatFunc Fq) C] {n : ℕ} (hn : 0 < n)
    (r : Fin n → ℕ) : Nonempty (LinIdx Fq C r Finset.univ) := by
  classical
  let i0 : {i : (Finset.univ : Finset (Fin n)) // r i.1 = r ⟨0, hn⟩} :=
    ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, rfl⟩
  refine ⟨⟨r ⟨0, hn⟩, fun i => if i = i0 then 1 else 0, fun h => ?_⟩⟩
  have := congrFun h i0
  simp at this

theorem linForm_ne_zero {C : Type*} [Field C] [Algebra (RatFunc Fq) C] {n : ℕ}
    {r : Fin n → ℕ} {R : Finset (Fin n)} (j : LinIdx Fq C r R) : linForm j ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, j.2.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact j.2.2 (funext h)
  intro h0
  apply hi
  have := coeff_linForm_single j i
  rw [h0, map_zero] at this
  exact Subtype.ext this.symm

/-- The numerical hypothesis `NumColHyp` with `d = n` for the Carlitz family with `n` inputs
and the collection of all nonzero linear forms (`carlitzFunctionalDegree_sum`,
`numColHyp_linForm`). -/
theorem numColHyp_carlitzOneFamily (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C] (n : ℕ) :
    (carlitzOneFamily (Fq := Fq) C n).NumColHyp.{u, u} Fq
      (fun j : LinIdx Fq C (fun _ : Fin n => 1) Finset.univ => linForm j) n := by
  classical
  let F : Family Fq C := carlitzOneFamily C n
  let r : Fin F.n → ℕ := fun _ => 1
  have hr : ∀ i, 0 < r i := fun _ => Nat.one_pos
  have hnum := carlitzFunctionalDegree_sum.{u} (Fq := Fq)
    (fun i : (Finset.univ : Finset (Fin F.n)) => r i.1) (fun i => hr i.1)
    (fun i : (Finset.univ : Finset (Fin F.n)) => F.l i.1)
  have hsum : (∑ i : (Finset.univ : Finset (Fin F.n)), F.l i.1) = n := by
    show (∑ _i : (Finset.univ : Finset (Fin n)), 1) = n
    simp
  rw [hsum] at hnum
  exact numColHyp_linForm F r hr (fun _ => rfl) Finset.univ n hnum

/-- **Non-vacuity, second assertion of `thm:transfer`, setting (F).** For every algebraically
closed `C ⊇ k` in `Type u` and every `n > 0` there are a family with `n` inputs (Carlitz modules,
lengths `1`), a nonempty collection `𝒟` of linear forms satisfying `FiniteCoeffs`, `AlgEntire`
and `D ∉ 𝔭` for `𝔭 = 0`, and `NumColHyp` with `d = n > 0`. So all hypotheses of
`theoremA2_relative` are met with `d > 0`. -/
theorem transfer_second_hyps_nonvacuous_rel (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C] (n : ℕ) (hn : 0 < n) :
    ∃ (F : Family Fq C) (_ : F.n = n) (J : Type u) (_ : Nonempty J)
      (D : J → MvPowerSeries (Fin F.n) C),
      FiniteCoeffs Fq D ∧ (∀ j, AlgEntire.{u, u} Fq (D j)) ∧ (∀ j, D j ∉ (⊥ : Ideal _)) ∧
        F.NumColHyp.{u, u} Fq D n :=
  ⟨carlitzOneFamily C n, rfl, LinIdx Fq C (fun _ : Fin n => 1) Finset.univ,
    nonempty_linIdx C hn _, fun j => linForm j, finiteCoeffs_linForm (fun _ => Nat.one_pos),
    fun j => algEntire_linForm j, fun j h => linForm_ne_zero j (Ideal.mem_bot.mp h),
    numColHyp_carlitzOneFamily C n⟩

/-- The Taylor expansion at any centre of a nonzero linear form is nonzero. -/
theorem shiftSeries_linForm_ne_zero {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    {n : ℕ} {r : Fin n → ℕ} {R : Finset (Fin n)} (c : Fin n → K) (j : LinIdx Fq K r R) :
    shiftSeries c (linForm j) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, j.2.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact j.2.2 (funext h)
  intro h0
  apply hi
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single i.1.1 1)) h0
  rw [shiftSeries_linForm, map_zero, map_sum, Finset.sum_eq_single i] at hc
  · rw [MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_C, if_neg
      (Finsupp.single_ne_zero.mpr one_ne_zero), MvPowerSeries.coeff_X, if_pos rfl] at hc
    simpa using hc
  · intro b _ hb
    rw [MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_C, if_neg
      (Finsupp.single_ne_zero.mpr one_ne_zero), MvPowerSeries.coeff_X, if_neg, add_zero,
      mul_zero]
    intro h
    exact hb (linSupp_inj j h).symm
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Non-vacuity, second assertion of `thm:transfer`, setting (N).** Same as
`transfer_second_hyps_nonvacuous_rel` for a `CinfField K` in `Type u` and any centres `c`: the
Taylor expansions `shiftSeries c D` are nonzero, so `shiftSeries c D ∉ 𝔭` for `𝔭 = 0`. So all
hypotheses of `theoremA2_arithmetic` are met with `d = n > 0`. -/
theorem transfer_second_hyps_nonvacuous_arith (K : Type u) [NormedField K]
    [Algebra (RatFunc Fq) K] [CinfField Fq K] (n : ℕ) (hn : 0 < n) (c : Fin n → K) :
    ∃ (F : Family Fq K) (hF : F.n = n) (J : Type u) (_ : Nonempty J)
      (D : J → MvPowerSeries (Fin F.n) K),
      FiniteCoeffs Fq D ∧ (∀ j, AlgEntire.{u, u} Fq (D j)) ∧
        (∀ j, shiftSeries (hF ▸ c) (D j) ∉ (⊥ : Ideal _)) ∧ F.NumColHyp.{u, u} Fq D n := by
  haveI : IsAlgClosed K := (inferInstance : CinfField Fq K).algClosed
  exact ⟨carlitzOneFamily K n, rfl, LinIdx Fq K (fun _ : Fin n => 1) Finset.univ,
    nonempty_linIdx K hn _, fun j => linForm j, finiteCoeffs_linForm (fun _ => Nat.one_pos),
    fun j => algEntire_linForm j, fun j h => shiftSeries_linForm_ne_zero c j (Ideal.mem_bot.mp h),
    numColHyp_carlitzOneFamily K n⟩

end NonVacuity

end DenisAxSchanuel
