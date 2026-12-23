module

public import UnifiedDrinfeldSchanuel.Foundations.CompletedClosure
public import UnifiedDrinfeldSchanuel.Foundations.KinfAlg
public import UnifiedDrinfeldSchanuel.Carlitz.Foundations.LaurentModel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# The concrete field `C_∞` (task F5)

We build the concrete `C_∞` of the arithmetic setting (N) from the Laurent series field
`KInfN Fq = Fq((θ⁻¹))` equipped with the `∞`-adic norm `‖θ‖ = q = |Fq|`: the Laurent series at
infinity is `Fq((u))` with `u = θ⁻¹` (`Verified/Carlitz/Foundations/LaurentModel.lean`), and the
norm is `q^{v}` for the `u`-adic valuation `v` of `KInfN Fq` (BGR, *Non-Archimedean Analysis*,
§2.1 and §3.4, where the completion of the algebraic closure of a discretely valued complete field
is algebraically closed; here we only assemble the instance from task F2c).

The construction reuses Mathlib's `Valued (LaurentSeries Fq) ℤᵐ⁰` instance and its completeness
(`LaurentSeries.instLaurentSeriesComplete`). We equip that valuation with a rank-one inclusion into
`ℝ≥0`, sending `exp m` to `q^m`, so `Valued.toNormedField` produces a normed field with the
`ℓ^∞` normalization `‖θ‖ = q` and with the same uniformity, hence completeness, as the Mathlib
instance.
-/

namespace DenisAxSchanuel

open scoped NNReal WithZero

/-- `KInfN Fq = Fq((θ⁻¹))`, the local field at infinity (same type as `LaurentSeries Fq`, with
the `∞`-adic norm `‖θ‖ = q`). -/
abbrev KInfN (Fq : Type*) [Field Fq] [Fintype Fq] : Type _ := LaurentSeries Fq

/-- The monoid-with-zero hom `ℤᵐ⁰ → ℝ≥0`, `exp m ↦ q^m`, `0 ↦ 0`, for nonzero `q`. -/
noncomputable def kinfExpHom (q : ℝ≥0) (hq : q ≠ 0) :
    WithZero (Multiplicative ℤ) →*₀ ℝ≥0 where
  toFun x := if x = 0 then 0 else q ^ WithZero.log x
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceIte]
        rw [WithZero.log_mul hx hy, zpow_add₀ hq]

/-- `kinfExpHom q hq` is strictly monotone when `1 < q`. -/
lemma kinfExpHom_strictMono {q : ℝ≥0} (hq : 1 < q) (hq0 : q ≠ 0) :
    StrictMono (kinfExpHom q hq0) := by
  intro x y hxy
  have hqpos : 0 < q := pos_of_ne_zero hq0
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy0
      rw [hy0, hx] at hxy
      exact lt_irrefl _ hxy
    change (if x = 0 then (0 : ℝ≥0) else q ^ WithZero.log x) <
      (if y = 0 then (0 : ℝ≥0) else q ^ WithZero.log y)
    simp only [hx, hy, ↓reduceIte]
    exact zpow_pos hqpos _
  · have hy : y ≠ 0 := by
      intro hy0
      rw [hy0] at hxy
      exact not_lt_of_ge (zero_le (a := x)) hxy
    have hlog : WithZero.log x < WithZero.log y := by
      rw [← WithZero.exp_lt_exp]
      rwa [WithZero.exp_log hx, WithZero.exp_log hy]
    change (if x = 0 then (0 : ℝ≥0) else q ^ WithZero.log x) <
      (if y = 0 then (0 : ℝ≥0) else q ^ WithZero.log y)
    simp only [hx, hy, ↓reduceIte]
    exact zpow_lt_zpow_right₀ hq hlog

section Concrete

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- The cardinality `q = |Fq|`, as a nonnegative real, which is `> 1` since `Fq` is a field. -/
noncomputable def kinfQ : ℝ≥0 := Fintype.card Fq

lemma kinfQ_one_lt : 1 < kinfQ Fq := by
  have h : (1 : ℕ) < Fintype.card Fq :=
    Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  unfold kinfQ
  exact_mod_cast h

lemma kinfQ_ne_zero : kinfQ Fq ≠ 0 := by
  have h := kinfQ_one_lt Fq
  exact ne_of_gt (zero_lt_one.trans h)

/-- The `u`-adic valuation of `LaurentSeries Fq`, as a valuation into `ℤᵐ⁰`. -/
noncomputable abbrev laurentVal (Fq : Type*) [Field Fq] [Fintype Fq] :
    Valuation (LaurentSeries Fq) (WithZero (Multiplicative ℤ)) :=
  (LaurentSeries.valued (K := Fq)).v

/-- The inclusion of the value group of `laurentVal` into `ℤᵐ⁰`. -/
noncomputable def laurentEmbed (Fq : Type*) [Field Fq] [Fintype Fq] :
    (laurentVal Fq).ValueGroup₀ →*₀ WithZero (Multiplicative ℤ) :=
  MonoidWithZeroHom.ValueGroup₀.embedding (f := (laurentVal Fq).toMonoidWithZeroHom)

/-- The rank-one hom on the value group of `laurentVal`, `exp m ↦ q^m`. -/
noncomputable def laurentValHom (Fq : Type*) [Field Fq] [Fintype Fq] :
    (laurentVal Fq).ValueGroup₀ →*₀ ℝ≥0 :=
  (kinfExpHom (kinfQ Fq) (kinfQ_ne_zero Fq)).comp (laurentEmbed Fq)

lemma laurentEmbed_strictMono (Fq : Type*) [Field Fq] [Fintype Fq] :
    StrictMono (laurentEmbed Fq) :=
  MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (f := (laurentVal Fq).toMonoidWithZeroHom)

lemma laurentValHom_strictMono (Fq : Type*) [Field Fq] [Fintype Fq] :
    StrictMono (laurentValHom Fq) := by
  intro a b hab
  exact kinfExpHom_strictMono (kinfQ_one_lt Fq) (kinfQ_ne_zero Fq)
    (laurentEmbed_strictMono Fq hab)

/-- The rank-one structure on the `u`-adic valuation of `KInfN Fq`. -/
noncomputable instance rankOneLaurent : Valuation.RankOne (laurentVal Fq) where
  hom' := laurentValHom Fq
  strictMono' := laurentValHom_strictMono Fq
  exists_val_nontrivial := by
    refine ⟨(HahnSeries.single (-1) (1 : Fq) : LaurentSeries Fq), ?_, ?_⟩
    · change laurentVal Fq (HahnSeries.single (-1) (1 : Fq)) ≠ 0
      rw [show laurentVal Fq (HahnSeries.single (-1) (1 : Fq)) =
        WithZero.exp (1 : ℤ) by
        simpa [laurentVal] using LaurentSeries.valuation_single_zpow (K := Fq) (-1)]
      simp
    · change laurentVal Fq (HahnSeries.single (-1) (1 : Fq)) ≠ 1
      rw [show laurentVal Fq (HahnSeries.single (-1) (1 : Fq)) =
        WithZero.exp (1 : ℤ) by
        simpa [laurentVal] using LaurentSeries.valuation_single_zpow (K := Fq) (-1)]
      simp

/-- The `k`-algebra structure on `KInfN Fq`, by substituting `θ = (θ⁻¹)⁻¹` in rational
functions (reusing `Verified/Carlitz/Foundations/LaurentModel.lean`). -/
noncomputable instance algKInfN : Algebra (RatFunc Fq) (KInfN Fq) :=
  (Carlitz.fractionMap (F := Fq)).toRingHom.toAlgebra

/-- `algebraMap k (KInfN Fq)` sends `RatFunc.X` to `θ = u⁻¹`. -/
lemma algebraMap_ratFunc_X_KInfN :
    algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X = Carlitz.theta := by
  change Carlitz.fractionMap (F := Fq) RatFunc.X = Carlitz.theta
  rw [← RatFunc.algebraMap_X]
  unfold Carlitz.fractionMap
  have hφ : nonZeroDivisors (Polynomial Fq) ≤
      (nonZeroDivisors (LaurentSeries Fq)).comap (Carlitz.polynomialMap (F := Fq)) := by
    intro P hP
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (map_ne_zero_iff Carlitz.polynomialMap Carlitz.polynomialMap_injective |>.2
        (mem_nonZeroDivisors_iff_ne_zero.mp hP))
  have h := RatFunc.liftAlgHom_apply_div
    (φ := Carlitz.polynomialMap (F := Fq)) hφ Polynomial.X (1 : Polynomial Fq)
  simpa [Carlitz.polynomialMap] using h

/-- The normed field structure on `KInfN Fq`, with `‖f‖ = q^{w f}` for the `u`-adic valuation
`w = Valued.v`. The uniformity is the Mathlib `Valued` uniformity. -/
noncomputable instance kinfNormedField : NormedField (KInfN Fq) :=
  Valued.toNormedField (LaurentSeries Fq) (WithZero (Multiplicative ℤ))

/-- The norm on `KInfN Fq` is `q^{w}`, with `w = Valued.v`. -/
lemma kinf_norm_eq (f : KInfN Fq) :
    ‖f‖ = kinfExpHom (kinfQ Fq) (kinfQ_ne_zero Fq) (laurentVal Fq f) := by
  rw [Valued.toNormedField.norm_def]
  rw [NNReal.coe_inj]
  change Valuation.RankOne.hom (laurentVal Fq) ((laurentVal Fq).restrict f) =
    kinfExpHom (kinfQ Fq) (kinfQ_ne_zero Fq) (laurentVal Fq f)
  rw [show Valuation.RankOne.hom (laurentVal Fq) = laurentValHom Fq from rfl]
  rw [laurentValHom, MonoidWithZeroHom.comp_apply, laurentEmbed, Valuation.restrict_def,
    MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
  rfl

/-- Norm of `θ` in `KInfN Fq`: `‖θ‖ = q`. -/
lemma kinf_norm_theta : ‖theta Fq (KInfN Fq)‖ = (Fintype.card Fq : ℝ) := by
  change ‖algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X‖ = _
  rw [algebraMap_ratFunc_X_KInfN, kinf_norm_eq, Carlitz.w_theta]
  have h : kinfExpHom (kinfQ Fq) (kinfQ_ne_zero Fq) (WithZero.exp (1 : ℤ)) =
      kinfQ Fq := by
    simp [kinfExpHom]
  rw [h]
  simp [kinfQ]

/-- Nonzero constants of `𝔽_q` have norm one in `KInfN Fq`. -/
lemma kinf_norm_const (c : Fq) (hc : c ≠ 0) :
    ‖algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) c)‖ = 1 := by
  have hmap : algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) c) =
      algebraMap Fq (KInfN Fq) c := by
    change Carlitz.fractionMap (F := Fq) (algebraMap Fq (RatFunc Fq) c) = _
    exact (Carlitz.fractionMap (F := Fq)).commutes c
  rw [hmap, kinf_norm_eq]
  have hv : (LaurentSeries.valued (K := Fq)).v (algebraMap Fq (KInfN Fq) c) = 1 := by
    change Carlitz.w (algebraMap Fq (Carlitz.KInf Fq) c) = 1
    exact Carlitz.w_const hc
  rw [hv]
  simp [kinfExpHom]

/-- `KInfN Fq` is nontrivially normed (`‖θ‖ = q > 1`). -/
noncomputable instance kinfNontriviallyNormedField : NontriviallyNormedField (KInfN Fq) :=
  { kinfNormedField Fq with
    non_trivial := by
      refine ⟨theta Fq (KInfN Fq), ?_⟩
      rw [kinf_norm_theta]
      have h : (1 : ℕ) < Fintype.card Fq :=
        Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      exact_mod_cast h }

/-- `KInfN Fq` is ultrametric. -/
instance kinfUltrametric : IsUltrametricDist (KInfN Fq) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (fun x y => Valuation.norm_add_le (v := (LaurentSeries.valued (K := Fq)).v) x y)

/-- `KInfN Fq` is complete (Mathlib's `LaurentSeries.instLaurentSeriesComplete`). -/
instance kinfComplete : CompleteSpace (KInfN Fq) :=
  inferInstanceAs (CompleteSpace (LaurentSeries Fq))

/-- The concrete `C_∞`: the completion of the algebraic closure of `KInfN Fq`. -/
abbrev Cinf (Fq : Type*) [Field Fq] [Fintype Fq] : Type _ := CompletedAlgCl (KInfN Fq)

/-- The `k`-algebra structure on `Cinf Fq`, induced from `KInfN Fq`. -/
noncomputable instance algCinf : Algebra (RatFunc Fq) (Cinf Fq) :=
  ((toCompletedAlgCl (KInfN Fq)).comp (algebraMap (RatFunc Fq) (KInfN Fq))).toAlgebra

/-- Task F5: `Cinf Fq` is a `CinfField` (from task F2c). -/
noncomputable instance cinfFieldCinf : CinfField Fq (Cinf Fq) :=
  cinfField_completedAlgCl (Fq := Fq) (L := KInfN Fq) (kinf_norm_theta Fq) (kinf_norm_const Fq)

end Concrete

end DenisAxSchanuel
