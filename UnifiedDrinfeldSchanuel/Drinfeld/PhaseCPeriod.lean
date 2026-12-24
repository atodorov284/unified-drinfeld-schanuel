module

public import UnifiedDrinfeldSchanuel.Foundations.DefsC
public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseCEnd

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase C wave 3: helpers for the period part (`periodPart_arith`)

Preprint `main.tex`, §`sec:joint`, proof of Theorem `joint`, first paragraph: for actual (or
rational) periods the functional degree of the columns over `L(t)` is at least the evaluated
degree of the observations over `k`. Route:

1. (`expVal_isAlgebraic_of_mem_span`) `e_ψ(x)` is algebraic over `k` for `x ∈ E_ψ Λ_ψ`
   (torsion), so the columns at rational periods have coefficients in the relative algebraic
   closure `K'` of `k` in `K`.
2. (`obsConst_isAlgebraic_cols`) the observation `𝒴_{ψ,len}(ω)` is algebraic over the evaluated
   column entries when `len ≥ 1` and `e_ψ(ω)` is algebraic, by (tel) (`tel_values`).
3. (`isDisc_aeval_eval`) evaluation at `θ` respects polynomial relations among convergent series.
4. (`algebraicIndependent_option_of_fibre`) the fibre-dimension argument, in elementary form:
   if `D` evaluated values are independent and `t - θ ≠ 0`, then `t` together with the `D`
   corresponding series is independent.
5. (`algebraicIndependent_ratFunc_of_option`) from `F`-independence of `(t, h)` in `F⟦t⟧` to
   `F(t)`-independence of `h` in `F((t))`.
Descent from `K'(t)` to `L(t)` is `algebraicIndependent_laurent_extend` (`PhaseCJoint.lean`).
-/

namespace DenisAxSchanuel

open scoped RatFunc

noncomputable section

/-- **W3-P1 (M). Evaluation respects polynomial expressions.** For series in `𝒜_ρ(K)` and
`‖τ‖ ≤ ρ`, polynomial expressions stay in `𝒜_ρ` and evaluation at `τ` commutes with them.
Route: `MvPolynomial.induction_on`; sums by `tsum_add`; products by the Cauchy product
`tsum_mul_tsum_eq_tsum_sum_antidiagonal` with `Summable.mul_of_nonarchimedean`;
`PowerSeries.isRestricted.add/mul`, `isRestricted_C`; `summable_eval_of_isDisc`. -/
theorem isDisc_aeval_eval {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {ρ : ℝ} (hρ : 0 < ρ) {τ : K} (hτ : ‖τ‖ ≤ ρ) (g : ι → PowerSeries K)
    (hg : ∀ i, IsDisc ρ (g i)) (P : MvPolynomial ι K) :
    IsDisc ρ (MvPolynomial.aeval g P) ∧
      ∑' b, PowerSeries.coeff b (MvPolynomial.aeval g P) * τ ^ b =
        MvPolynomial.aeval (fun i => ∑' b, PowerSeries.coeff b (g i) * τ ^ b) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    refine ⟨PowerSeries.isRestricted_C _ _, ?_⟩
    rw [tsum_eq_single 0 (fun b hb => by
      simp [PowerSeries.coeff_C, hb])]
    simp
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨by rw [map_add]; exact PowerSeries.isRestricted.add ρ hp1 hq1, ?_⟩
    rw [map_add, map_add, ← hp2, ← hq2, ← Summable.tsum_add
      (summable_eval_of_isDisc hρ hp1 hτ).1 (summable_eval_of_isDisc hρ hq1 hτ).1]
    congr 1; funext b; rw [map_add, add_mul]
  | mul_X p i hp =>
    obtain ⟨hp1, hp2⟩ := hp
    have hgi := hg i
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact PowerSeries.isRestricted.mul ρ hp1 hgi, ?_⟩
    rw [map_mul, map_mul, ← hp2, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have hs1 := (summable_eval_of_isDisc hρ hp1 hτ).1
    have hs2 := (summable_eval_of_isDisc hρ hgi hτ).1
    letI : NonarchimedeanRing K :=
      { toIsTopologicalRing := inferInstance
        is_nonarchimedean := (IsUltrametricDist.nonarchimedeanAddGroup (M := K)).is_nonarchimedean }
    have hprod := hs1.mul_of_nonarchimedean hs2
    rw [hs1.tsum_mul_tsum_eq_tsum_sum_antidiagonal hs2 hprod]
    congr 1; funext b
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl, pow_add]
    ring

/-- **W3-P2 (M). Fibre-dimension argument, elementary form** (proof of Theorem `joint`, first
paragraph: "`t - θ` cuts out a fibre of dimension at most `d`"). Let `A` be a domain and
`x = (a, h)` a family in `A` whose polynomial relations over `F` all hold at the point
`(τ, y)`. If `y` is algebraically independent and `a ≠ τ`, then `(a, h)` is algebraically
independent. Route: `h` is independent (relations pass to `y`); if `a` were algebraic over
`F[h]`, so is `z = a - τ ≠ 0`; take a relation `q(z) = 0` over `F[h]` with `q(0) ≠ 0`
(divide by the power of `X`, `A` is a domain); `q(0) = -z w` with `w ∈ F[a, h]`; evaluating at
the point kills `z` and gives a nonzero relation `q(0)(y) = 0`. -/
theorem algebraicIndependent_option_of_fibre {F A B ι : Type*} [Field F] [CommRing A] [IsDomain A]
    [CommRing B] [Algebra F A] [Algebra F B] (a : A) (h : ι → A) (τ : F) (y : ι → B)
    (hrel : ∀ P : MvPolynomial (Option ι) F, MvPolynomial.aeval (fun o => o.elim a h) P = 0 →
      MvPolynomial.aeval (fun o => o.elim (algebraMap F B τ) y) P = 0)
    (ha : a ≠ algebraMap F A τ) (hy : AlgebraicIndependent F y) :
    AlgebraicIndependent F (fun o : Option ι => o.elim a h) := by
  classical
  set x : Option ι → A := fun o => o.elim a h with hxdef
  -- `h` is independent: its relations pass to `y`
  have hh : AlgebraicIndependent F h := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    have h1 : MvPolynomial.aeval x (MvPolynomial.rename some Q) = 0 := by
      rw [MvPolynomial.aeval_rename]; exact hQ
    have h2 := hrel _ h1
    rw [MvPolynomial.aeval_rename] at h2
    exact (algebraicIndependent_iff.1 hy) Q h2
  set R0 := Algebra.adjoin F (Set.range h) with hR0
  set S := Algebra.adjoin F (Set.range x) with hS
  refine (hh.option_iff_transcendental a).2 ?_
  rintro ⟨p, hp, hpa⟩
  have hR0S : ∀ r : R0, (r : A) ∈ S := fun r =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨some i, rfl⟩) r.2
  set τ0 : R0 := algebraMap F R0 τ
  set z : A := a - algebraMap F A τ
  have hz0 : z ≠ 0 := sub_ne_zero.2 ha
  have hzS : z ∈ S := S.sub_mem (Algebra.subset_adjoin ⟨none, rfl⟩) (S.algebraMap_mem τ)
  -- a relation for `z` over `R0`
  set p₁ := p.comp (Polynomial.X + Polynomial.C τ0)
  have hp₁ : p₁ ≠ 0 := Polynomial.comp_X_add_C_ne_zero_iff.2 hp
  have hp₁z : Polynomial.aeval z p₁ = 0 := by
    rw [Polynomial.aeval_comp]
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    convert hpa using 2
    simp [z, τ0]
  obtain ⟨q, hpq, hqX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p₁ hp₁ 0
  have hqz : Polynomial.aeval z q = 0 := by
    rw [hpq, map_mul, map_pow] at hp₁z
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero] at hp₁z
    exact (mul_eq_zero.1 hp₁z).resolve_left (pow_ne_zero _ hz0)
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0; apply hqX; rw [map_zero, sub_zero]; exact Polynomial.X_dvd_iff.2 h0
  obtain ⟨q1, hq1⟩ : Polynomial.X ∣ q - Polynomial.C (q.coeff 0) :=
    Polynomial.X_dvd_iff.2 (by simp)
  have hq_eq : q = Polynomial.C (q.coeff 0) + Polynomial.X * q1 := by
    rw [← hq1]; ring
  have hwS : Polynomial.aeval z q1 ∈ S := by
    rw [Polynomial.aeval_eq_sum_range]
    exact S.sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact S.mul_mem (hR0S _) (S.pow_mem hzS _)
  have hrel0 : ((q.coeff 0 : R0) : A) + z * Polynomial.aeval z q1 = 0 := by
    rw [hq_eq] at hqz
    simpa using hqz
  -- express `q(0)` and `w` as polynomials in the family
  have hrep : ∀ {κ : Type _} (g : κ → A) (v : A), v ∈ Algebra.adjoin F (Set.range g) →
      ∃ Q : MvPolynomial κ F, MvPolynomial.aeval g Q = v := fun g v hv => by
    rw [Algebra.adjoin_range_eq_range_aeval] at hv; exact hv
  obtain ⟨Q0, hQ0⟩ := hrep h _ (q.coeff 0).2
  obtain ⟨W, hW⟩ := hrep x _ hwS
  have hrelP : MvPolynomial.aeval x (MvPolynomial.rename some Q0 +
      (MvPolynomial.X none - MvPolynomial.C τ) * W) = 0 := by
    rw [map_add, map_mul, MvPolynomial.aeval_rename, map_sub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, hW]
    exact hrel0 ▸ by rw [← hQ0]; rfl
  have h2 := hrel _ hrelP
  rw [map_add, map_mul, MvPolynomial.aeval_rename, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h2
  simp only [Option.elim, sub_self, zero_mul, add_zero] at h2
  have hQ00 : Q0 = 0 := (algebraicIndependent_iff.1 hy) Q0 h2
  apply hc0
  apply Subtype.ext
  rw [← hQ0, hQ00, map_zero]
  rfl

/-- `algebraMap K[X] K⸨X⸩` is `ofPowerSeries ∘ coe`. -/
lemma lext_algebraMap_poly {F : Type*} [Field F] (q : Polynomial F) :
    algebraMap (Polynomial F) (LaurentSeries F) q =
      HahnSeries.ofPowerSeries ℤ F (q : PowerSeries F) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (LaurentSeries F)]
  exact (RatFunc.coe_coe q).symm

/-- Evaluating a relation with polynomial coefficients on Laurent series coming from power series. -/
lemma lext_aeval_poly {F ι : Type*} [Field F] (f : ι → PowerSeries F)
    (P : MvPolynomial ι (Polynomial F)) :
    MvPolynomial.aeval (fun i => (HahnSeries.ofPowerSeries ℤ F (f i) : LaurentSeries F)) P =
      HahnSeries.ofPowerSeries ℤ F (MvPolynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom) f P) := by
  rw [MvPolynomial.aeval_def, ← RingHom.coe_coe (HahnSeries.ofPowerSeries ℤ F), MvPolynomial.hom_eval₂]
  congr 1

/-- **W3-P3 (M).** If `t` and the power series `h i` are algebraically independent over `F`
in `F⟦t⟧`, then the `h i` are algebraically independent over `F(t)` in `F((t))`. Route:
`MvPolynomial.optionEquivRight` identifies relations over `F[t]` with relations among `(t, h)`;
then `AlgebraicIndependent.extendScalars` (`F(t)` is algebraic over `F[t]`,
`IsLocalization.isAlgebraic`). -/
theorem algebraicIndependent_ratFunc_of_option {F ι : Type*} [Field F] (h : ι → PowerSeries F)
    (hX : AlgebraicIndependent F (fun o : Option ι => o.elim PowerSeries.X h)) :
    AlgebraicIndependent (RatFunc F)
      (fun i => (HahnSeries.ofPowerSeries ℤ F (h i) : LaurentSeries F)) := by
  classical
  set x : Option ι → PowerSeries F := fun o => o.elim PowerSeries.X h with hx
  have key : ∀ Q : MvPolynomial (Option ι) F,
      MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom h
        (MvPolynomial.optionEquivRight F ι Q) = MvPolynomial.aeval x Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.optionEquivRight_C, MvPolynomial.eval₂_C, MvPolynomial.aeval_C]
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    | add p q hp hq => rw [map_add, MvPolynomial.eval₂_add, hp, hq, map_add]
    | mul_X p o hp =>
      rw [map_mul, MvPolynomial.eval₂_mul, hp, map_mul]
      congr 1
      rcases o with _ | i
      · rw [MvPolynomial.optionEquivRight_X_none, MvPolynomial.eval₂_C, MvPolynomial.aeval_X]
        simp [x, Polynomial.coeToPowerSeries.ringHom_apply]
      · rw [MvPolynomial.optionEquivRight_X_some, MvPolynomial.eval₂_X, MvPolynomial.aeval_X]
        rfl
  have hF : AlgebraicIndependent (Polynomial F)
      (fun i => (HahnSeries.ofPowerSeries ℤ F (h i) : LaurentSeries F)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    rw [lext_aeval_poly] at hP
    have h1 : MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom h P = 0 :=
      HahnSeries.ofPowerSeries_injective (by rw [hP, map_zero])
    have h2 := (algebraicIndependent_iff.1 hX) ((MvPolynomial.optionEquivRight F ι).symm P)
      (by rw [← key, AlgEquiv.apply_symm_apply, h1])
    have h3 := congrArg (MvPolynomial.optionEquivRight F ι) h2
    rwa [AlgEquiv.apply_symm_apply, map_zero] at h3
  have : Algebra.IsAlgebraic (Polynomial F) (RatFunc F) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial F))
  exact hF.extendScalars (RatFunc F)

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- **W3-P4 (M). Torsion.** For `x` in the `E_ψ`-span of the period lattice, `e_ψ(x)` is
algebraic over `k`. Route: `E_ψ` is finite over `k` and generated by differentials of
endomorphisms (`endField_finiteDimensional`, `PhaseC.lean`), so `x = ∑ (d_i / a) λ_i` with
`d_i ∈ endDiffs`, `a ∈ A ∖ 0`, `λ_i ∈ Λ`; `d_i Λ ⊆ Λ` (`endDiffs_mul_kerExp`), so `a x ∈ Λ`
and `e_ψ(x)` is a root of `φ_a(Z) - 0` (`expVal_algebraMap_mul`), a nonzero polynomial with
algebraic coefficients (`κ_alg`). -/
theorem expVal_isAlgebraic_of_mem_span [CinfField Fq K] (ψ : DrinfeldData Fq K) (hs : ψ.s = 1)
    {x : K} (hx : x ∈ Submodule.span (endField ψ) ψ.kerExp) :
    IsAlgebraic (RatFunc Fq) (ψ.expVal x) := by
  classical
  have hKA : KinfAlg Fq K := CinfField.toKinfAlg
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  set ι : Polynomial Fq → K := fun a =>
    algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) with hιdef
  have hιmul : ∀ a b, ι (a * b) = ι a * ι b := fun a b => by simp [ι]
  have hι1 : ι 1 = 1 := by simp [ι]
  have hΛ0 : (0 : K) ∈ ψ.kerExp := by
    have h := u3_expVal_add ψ hs 0 0
    rw [add_zero] at h
    show ψ.expVal 0 = 0
    exact (left_eq_add.mp h)
  have hΛadd : ∀ {u v : K}, u ∈ ψ.kerExp → v ∈ ψ.kerExp → u + v ∈ ψ.kerExp := by
    intro u v hu hv
    show ψ.expVal (u + v) = 0
    rw [u3_expVal_add ψ hs, show ψ.expVal u = 0 from hu, show ψ.expVal v = 0 from hv, add_zero]
  -- the `k`-subspace of torsion points of `K / Λ`
  let V : Submodule (RatFunc Fq) K :=
    { carrier := {x | ∃ a : Polynomial Fq, a ≠ 0 ∧ ι a * x ∈ ψ.kerExp}
      zero_mem' := ⟨1, one_ne_zero, by rw [mul_zero]; exact hΛ0⟩
      add_mem' := by
        rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
        refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
        have : ι (a * b) * (x + y) = ι b * (ι a * x) + ι a * (ι b * y) := by
          rw [hιmul]; ring
        rw [this]
        exact hΛadd (kerExp_smul_mem ψ hs b hax) (kerExp_smul_mem ψ hs a hby)
      smul_mem' := by
        rintro c x ⟨a, ha, hax⟩
        refine ⟨c.denom * a, mul_ne_zero c.denom_ne_zero ha, ?_⟩
        have hden : ι c.denom ≠ 0 := by
          simp only [ι, ne_eq, map_eq_zero]
          exact (RatFunc.algebraMap_ne_zero c.denom_ne_zero)
        have hc : algebraMap (RatFunc Fq) K c = ι c.num / ι c.denom := by
          conv_lhs => rw [← RatFunc.num_div_denom c]
          rw [map_div₀]
        have : ι (c.denom * a) * (c • x) = ι c.num * (ι a * x) := by
          rw [hιmul, Algebra.smul_def, hc]
          field_simp
        rw [this]
        exact kerExp_smul_mem ψ hs _ hax }
  have hdiff : ∀ d ∈ endDiffs ψ, d ∈ stabAlg V := by
    rintro d hd x ⟨a, ha, hax⟩
    refine ⟨a, ha, ?_⟩
    rw [mul_left_comm]
    exact endDiffs_mul_kerExp hd hax
  have hfd := endField_finiteDimensional ψ hs
  have halg : ∀ d ∈ endDiffs ψ, IsAlgebraic (RatFunc Fq) d := by
    intro d hd
    have hd' : d ∈ endField ψ := IntermediateField.subset_adjoin _ _ hd
    have : IsIntegral (RatFunc Fq) (⟨d, hd'⟩ : endField ψ) := Algebra.IsIntegral.isIntegral _
    exact (this.map (endField ψ).val).isAlgebraic
  have hstab : ∀ e ∈ endField ψ, e ∈ stabAlg V := by
    intro e he
    have he' : e ∈ (endField ψ).toSubalgebra := he
    rw [endField, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at he'
    exact Algebra.adjoin_le hdiff he'
  have hxV : x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem u hu => exact ⟨1, one_ne_zero, by rw [hι1, one_mul]; exact hu⟩
    | zero => exact V.zero_mem
    | add u v _ _ hu hv => exact V.add_mem hu hv
    | smul e u _ hu => exact hstab e e.2 u hu
  obtain ⟨a, ha, hax⟩ := hxV
  set N := a.natDegree * ψ.r
  have hroot : ∑ n ∈ Finset.range (N + 1),
      ψ.phiA a n * ψ.expVal x ^ (Fintype.card Fq ^ n) = 0 := by
    rw [← expVal_algebraMap_mul ψ hs a x]
    exact hax
  -- the coefficients of `φ_a` are algebraic
  set F := algebraicClosure (RatFunc Fq) K
  have hcoef : ∀ i, ψ.phiCoeffs i ∈ F := by
    intro i
    unfold DrinfeldData.phiCoeffs
    split_ifs
    · exact F.algebraMap_mem _
    · exact mem_algebraicClosure_iff.2 (ψ.κ_alg i)
  have hpow : ∀ k n, ψ.phiPow k n ∈ F := by
    intro k
    induction k with
    | zero =>
      intro n
      simp only [DrinfeldData.phiPow, addId]
      split_ifs
      · exact F.one_mem
      · exact F.zero_mem
    | succ k ih =>
      intro n
      simp only [DrinfeldData.phiPow, addComp]
      exact F.sum_mem fun i _ => F.mul_mem (hcoef i) (pow_mem (ih (n - i)) _)
  have hA : ∀ n, ψ.phiA a n ∈ F := by
    intro n
    unfold DrinfeldData.phiA
    exact F.sum_mem fun k _ => F.mul_mem (F.algebraMap_mem _) (hpow k n)
  let pF : Polynomial F := ∑ n ∈ Finset.range (N + 1),
    Polynomial.C (⟨ψ.phiA a n, hA n⟩ : F) * Polynomial.X ^ (Fintype.card Fq ^ n)
  have haeval : ∀ z : K, Polynomial.aeval z pF =
      ∑ n ∈ Finset.range (N + 1), ψ.phiA a n * z ^ (Fintype.card Fq ^ n) := by
    intro z
    simp [pF]
  have hpF : pF ≠ 0 := by
    intro h0
    have hcard := card_roots_phiA ψ hs a ha
    have huniv : {z : K | ∑ n ∈ Finset.range (a.natDegree * ψ.r + 1),
        ψ.phiA a n * z ^ (Fintype.card Fq ^ n) = 0} = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      show ∑ n ∈ Finset.range (N + 1), ψ.phiA a n * z ^ (Fintype.card Fq ^ n) = 0
      rw [← haeval, h0, map_zero]
    have : Infinite K := inferInstance
    rw [huniv, Set.ncard_univ, Nat.card_eq_zero_of_infinite] at hcard
    exact absurd hcard.symm (pow_ne_zero _ Fintype.card_ne_zero)
  have hF : IsAlgebraic F (ψ.expVal x) := ⟨pF, hpF, by rw [haeval]; exact hroot⟩
  exact hF.restrictScalars (RatFunc Fq)

/-- **W3-P5 (M). Observations are algebraic over the evaluated columns** (`len ≥ 1`). The
column entries `γ_{ψ,j,a}(ω)` are among the generators; `e_ψ(ω)` is algebraic by hypothesis;
`ω = e_ψ(ω) - ∑_j κ_{j+1} F_j(ω)` by (tel) (`tel_values`), with `F_j(ω)` the entries `a = 0`. -/
theorem obsConst_isAlgebraic_cols [CinfField Fq K] (ψ : DrinfeldData Fq K) {len : ℕ}
    (hlen : 0 < len) (ω : K) (hω : IsAlgebraic (RatFunc Fq) (ψ.expVal ω))
    (idx : ObsIdxAt ψ len) :
    IsAlgebraic (IntermediateField.adjoin (RatFunc Fq)
        (Set.range fun aj : Fin len × Fin ψ.r => obsConst ψ len ω (Sum.inr (Sum.inr aj))))
      (obsConst ψ len ω idx) := by
  have hKA : KinfAlg Fq K := CinfField.toKinfAlg
  set E := IntermediateField.adjoin (RatFunc Fq)
    (Set.range fun aj : Fin len × Fin ψ.r => obsConst ψ len ω (Sum.inr (Sum.inr aj)))
  -- work inside the relative algebraic closure of `E` in `K`
  let M := algebraicClosure E K
  suffices h : obsConst ψ len ω idx ∈ M from mem_algebraicClosure_iff.1 h
  have hgen : ∀ aj : Fin len × Fin ψ.r, obsConst ψ len ω (Sum.inr (Sum.inr aj)) ∈ M := by
    intro aj
    refine mem_algebraicClosure_iff.2 ?_
    have hmem : obsConst ψ len ω (Sum.inr (Sum.inr aj)) ∈ E :=
      IntermediateField.subset_adjoin _ _ ⟨aj, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : E)
  have hk : ∀ x : K, IsAlgebraic (RatFunc Fq) x → x ∈ M := fun x hx =>
    mem_algebraicClosure_iff.2 (hx.tower_top E)
  have hexp : ψ.expVal ω ∈ M := hk _ hω
  rcases idx with _ | _ | aj
  · -- `ω = e(ω) - ∑ κ_{j+1} F_j(ω)` by (tel)
    have hω' : obsConst ψ len ω (Sum.inl ()) = ω := by
      change addConst ψ.Q0 DrinfeldData.inputCoeff ω = ω
      unfold addConst
      rw [tsum_eq_single 0 (fun m hm => by simp [DrinfeldData.inputCoeff, hm])]
      simp [DrinfeldData.inputCoeff]
    rw [hω']
    have htel := ψ.tel_values ω
    have : ω = ψ.expVal ω - ∑ j : Fin ψ.r, ψ.κ (j.1 + 1) * ψ.Fval ω j := by
      rw [htel]; ring
    rw [this]
    refine M.sub_mem hexp (M.sum_mem fun j _ => M.mul_mem (hk _ (ψ.κ_alg _)) ?_)
    exact hgen (⟨0, hlen⟩, j)
  · exact hexp
  · exact hgen aj

end

end DenisAxSchanuel
