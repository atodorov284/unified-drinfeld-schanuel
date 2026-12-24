module

public import UnifiedDrinfeldSchanuel.Transfer.Main
public import UnifiedDrinfeldSchanuel.Transfer.Relative
public import UnifiedDrinfeldSchanuel.Foundations.DefsA2
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Order.Filter.Cofinite.Lift
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RingTheory.Huber.Bounded
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Transfer: the second assertion of `thm:transfer`, setting (N) (task A2)

Preprint `main.tex`, §`sec:transfer`: "For the additional assertion of the theorem include all
coefficients of the specified series in the finite field extension `k_0`. Every nonvanishing in
the assertion will be preserved by exactly the same prime ideal argument as the determinants" and
"For the second assertion, all `D ∈ 𝒟` avoid `𝔮` by the same contraction argument. Thus `D(u) ≠ 0`
simultaneously, and we may use `d` instead of `D₀` in the last estimate."

`theoremA2_arithmetic_proof` has exactly the statement of `theoremA2_arithmetic`
(`StatementA2.lean`) and is assembled like `theoremA_arithmetic_proof` (`Transfer/Main.lean`, X7b):
the pipeline X0b - X2 - P2 - X4 - L9 - X7a is reused verbatim, with `D₀ = 0` for the germ and the
transfer system. The functional independence at the point `u` of `special` is no longer produced
by the determinant argument (`funIndep_of_expansion`) but taken from the numerical hypothesis `hd`
at `u`, which is applicable because `D_j(u) ≠ 0` (the prime `𝔓 ⊆ 𝔮` avoids the lifts `δ_j` of
`D_j`, since `𝔮 = ker ex` does: `ex (δ_j) = D_j(ξ) ≠ 0`).

New steps (all `sorry`, with routes), in assembly order:
* `a2_baseGaussField_arith` (A2-1): base Gauss field containing the finite extension `k₀`.
* `a2_entire_lift` (A2-2): lifts `δ_j` of `D_j` to the polydisc algebra of `L_c`.
* `a2_expansion_hom` (A2-3): the expansion hom `ex` of X2a also sends `δ_j` to `D_j(c + x)`.
* `a2_polydiscEval_tsum` (A2-4), `a2_tsum_ambient` (A2-5): evaluation as a `tsum`, transport.
* `a2_numHyp_lc` (A2-6): the numerical hypothesis `hd` stated for `CinfField`s, specialized to the
  fields `M` of the transfer system (`Lc`-based form).
* `transfer_system_D` (A2-7): `transfer_system` with the functional independence supplied by A2-6.
-/

namespace DenisAxSchanuel

open MvPolynomial
open scoped RatFunc

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### A2-1: base Gauss field containing a finite extension -/

omit [Fintype Fq] in
/-- Helper for A2-1: a subfield containing `θ` and the constants `Fq` contains the image of `k`. -/
theorem a2_algebraMap_ratFunc_mem {K : Type*} [Field K] [Algebra (RatFunc Fq) K] (E : Subfield K)
    (hθ : theta Fq K ∈ E) (hc : ∀ x : Fq, algebraMap (RatFunc Fq) K (algebraMap Fq _ x) ∈ E)
    (r : RatFunc Fq) : algebraMap (RatFunc Fq) K r ∈ E := by
  have hpoly : ∀ p : Polynomial Fq,
      algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) p) ∈ E := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      refine mul_mem ?_ (pow_mem hθ n)
      rw [← RatFunc.algebraMap_eq_C]
      exact hc a
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Fq) r
  rw [map_div₀]
  exact div_mem (hpoly p) (hpoly q)

/-- **A2-1** (`sec:transfer`, "include all coefficients of the specified series in the finite
field extension `k_0`"). `exists_baseGaussField_arith` with the additional output that a given
finite extension `k₀` of `k` inside `K` lies in the image of `ι_K`.
Proof route: the proof of `exists_baseGaussField_arith` with the finite set `T` of algebraic
elements enlarged by a `k`-basis of `k₀` (`x0b_gauss_closure`); every element of `k₀` is then in
the subfield generated by `θ`, `T` and `𝔽` (`Fq ⊆ 𝔽` by the fourth output). -/
theorem a2_baseGaussField_arith {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (F : Family Fq K) (k₀ : IntermediateField (RatFunc Fq) K)
    [FiniteDimensional (RatFunc Fq) k₀] :
    ∃ (𝔽 : Type) (_ : Field 𝔽) (_ : Fintype 𝔽) (_ : Algebra 𝔽 K) (p : ℕ) (_ : Fact p.Prime)
      (Lc : Type u) (_ : NontriviallyNormedField Lc) (_ : Algebra 𝔽 Lc) (_ : CharP Lc p)
      (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K),
      (∀ x, ‖ιK x‖ = ‖x‖) ∧ ιK Gc.θ = theta Fq K ∧
      (∀ i, ∃ s : ℕ, 1 ≤ s ∧ Fintype.card 𝔽 = (F.φ i).Q0 ^ s) ∧
      (∀ x : Fq, ∃ y : 𝔽, algebraMap 𝔽 K y = algebraMap (RatFunc Fq) K (algebraMap Fq _ x)) ∧
      (∀ i j, ∃ x, ιK x = (F.φ i).κ j) ∧ (∀ i, ∃ x, ιK x = ((F.φ i).κ (F.φ i).r)⁻¹) ∧
      (∀ j m, ∃ x, ιK x = F.obsCoeff j m) ∧
      (∀ i b m, ∃ x, ιK x = (F.φ i).funCoeff b m) ∧
      (∀ x ∈ k₀, ∃ y, ιK y = x) := by
  classical
  have hN : 0 < ∏ j : Fin F.n, (F.φ j).s := Finset.prod_pos fun j _ => (F.φ j).s_pos
  obtain ⟨𝔽, hF, hFin, hAlg, hcard, hFq⟩ := x0b_finite_field (K := K) (Fq := Fq) _ hN
  let bk := Module.finBasis (RatFunc Fq) k₀
  let T₁ : Finset K := Finset.univ.biUnion fun i : Fin F.n =>
    insert (((F.φ i).κ (F.φ i).r)⁻¹) ((Finset.range ((F.φ i).r + 1)).image (F.φ i).κ)
  let T : Finset K := T₁ ∪ Finset.univ.image fun b => (bk b : K)
  have hT : ∀ x ∈ T, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [T₁, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi⟩ := hx
      rcases hi with rfl | ⟨j, _, rfl⟩
      · exact IsAlgebraic.inv_iff.mpr ((F.φ i).κ_alg _)
      · exact (F.φ i).κ_alg _
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
      have : IsAlgebraic (RatFunc Fq) (bk b) := Algebra.IsAlgebraic.isAlgebraic _
      exact IntermediateField.isAlgebraic_iff.mp this
  set E : Subfield K :=
    Subfield.closure (insert (theta Fq K) ((T : Set K) ∪ Set.range (algebraMap 𝔽 K))) with hEdef
  obtain ⟨Lc, hNN, hA, ιK, hι, hrange, Gc, hθ⟩ :=
    x0b_gauss_closure (𝔽 := 𝔽) T hT E hEdef
  have hTmem' : ∀ x ∈ T, x ∈ E := fun x hx => by
    rw [hEdef]
    exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_union_left _ (Finset.mem_coe.mpr hx)))
  have hTmem : ∀ x ∈ T₁, x ∈ E := fun x hx => hTmem' x (Finset.mem_union_left _ hx)
  have hθE : theta Fq K ∈ E := by
    rw [hEdef]; exact Subfield.subset_closure (Set.mem_insert _ _)
  have hκE : ∀ i j, (F.φ i).κ j ∈ E := by
    intro i j
    by_cases hj : j = 0 ∨ (F.φ i).r < j
    · rw [(F.φ i).κ_supp j hj]; exact zero_mem E
    · rw [not_or, not_lt] at hj
      refine hTmem _ ?_
      simp only [T₁, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, Finset.mem_range]
      exact ⟨i, Or.inr ⟨j, by omega, rfl⟩⟩
  have hκinvE : ∀ i, ((F.φ i).κ (F.φ i).r)⁻¹ ∈ E := fun i => hTmem _ (by
    simp only [T₁, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨i, Or.inl rfl⟩)
  have hexp : ∀ i n, (F.φ i).expCoeff n ∈ E := fun i n =>
    x0b_expCoeff_mem (F.φ i) E hθE (hκE i) n
  have hobs : ∀ (j : F.ObsIdx) (m : ℕ), F.obsCoeff j m ∈ E := by
    rintro ⟨i, (u | u | ⟨a, j⟩)⟩ m
    · show (DrinfeldData.inputCoeff : ℕ → K) m ∈ E
      unfold DrinfeldData.inputCoeff
      split_ifs
      · exact one_mem E
      · exact zero_mem E
    · exact hexp i m
    · show (F.φ i).colCoeff a.1 j.1 m ∈ E
      unfold DrinfeldData.colCoeff
      split_ifs
      · rw [div_eq_mul_inv]
        exact mul_mem (pow_mem (hexp i _) _) (inv_mem (pow_mem (sub_mem (pow_mem hθE _) hθE) _))
      · exact zero_mem E
  have hfun : ∀ i b m, (F.φ i).funCoeff b m ∈ E := by
    intro i b m
    unfold DrinfeldData.funCoeff
    exact mul_mem (hexp i m) (pow_mem (inv_mem hθE) _)
  have hcharK : CharP K (ringChar Fq) := x0b_charP
  have hinj : Function.Injective ιK := (RingHom.injective (ιK : Lc →+* K))
  have hCharLc : CharP Lc (ringChar Fq) := by
    refine ⟨fun n => ?_⟩
    rw [← CharP.cast_eq_zero_iff K (ringChar Fq) n, ← map_natCast ιK n,
      map_eq_zero_iff ιK hinj]
  refine ⟨𝔽, hF, hFin, hAlg, ringChar Fq, ⟨CharP.char_is_prime Fq (ringChar Fq)⟩, Lc, hNN, hA,
    hCharLc, Gc, ιK, hι, hθ, ?_, hFq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(∏ j : Fin F.n, (F.φ j).s) / (F.φ i).s, ?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hN (Finset.dvd_prod_of_mem (fun j : Fin F.n => (F.φ j).s)
        (Finset.mem_univ i))) (F.φ i).s_pos
    · simp only [DrinfeldData.Q0]
      rw [hcard, ← pow_mul, Nat.mul_div_cancel' (Finset.dvd_prod_of_mem
        (fun j : Fin F.n => (F.φ j).s) (Finset.mem_univ i))]
  · intro i j
    exact hrange _ (hκE i j)
  · intro i
    exact hrange _ (hκinvE i)
  · intro j m
    exact hrange _ (hobs j m)
  · intro i b m
    exact hrange _ (hfun i b m)
  · intro x hx
    have hcE : ∀ y : Fq, algebraMap (RatFunc Fq) K (algebraMap Fq _ y) ∈ E := by
      intro y
      obtain ⟨z, hz⟩ := hFq y
      rw [← hz, hEdef]
      exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨z, rfl⟩))
    have hkE : ∀ r : RatFunc Fq, algebraMap (RatFunc Fq) K r ∈ E :=
      a2_algebraMap_ratFunc_mem E hθE hcE
    have hbE : ∀ b, (bk b : K) ∈ E := fun b =>
      hTmem' _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))
    refine hrange _ ?_
    have hsum := bk.sum_repr (⟨x, hx⟩ : k₀)
    have hx' : x = ∑ b, algebraMap (RatFunc Fq) K (bk.repr ⟨x, hx⟩ b) * (bk b : K) := by
      have := congrArg (fun y : k₀ => (y : K)) hsum
      simp only [IntermediateField.coe_sum, Algebra.smul_def] at this
      exact this.symm
    rw [hx']
    exact sum_mem fun b _ => mul_mem (hkE _) (hbE b)

/-! ### A2-2, A2-3: the series `D_j` in the polydisc algebra and under the expansion -/

/-- **A2-2** (entire series with coefficients in the image of `ι_K` are polydisc elements).
Given lifts `dco j m ∈ L_c` of the coefficients of the entire series `D j`, the series
`∑ dco j m U^m` lies in `L_c⟨θ^a U⟩`.
Proof route: `‖dco j m‖ = ‖coeff m (D j)‖` (`hιK`); `AlgEntire` applied to `M = K` and the
inclusion `ι = (algebraicClosure k K).val` (so `mapAlgSeries ι (D j) = D j`, as the coefficients
are algebraic by `FiniteCoeffs`) gives restrictedness of `D j` at radius `‖θ‖^{-a}`; transport
along the isometry `ι_K`. -/
theorem a2_entire_lift {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    {n : ℕ} {J : Type*} (D : J → MvPowerSeries (Fin n) K)
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j))
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K]
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc]
    (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K) (hιK : ∀ x, ‖ιK x‖ = ‖x‖) (a : ℤ)
    (dco : J → (Fin n →₀ ℕ) → Lc) (hdco : ∀ j m, ιK (dco j m) = MvPowerSeries.coeff m (D j)) :
    ∃ δ : J → @PolydiscAlg Lc _ Gc.ultrametric n (‖Gc.θ‖ ^ (-a)),
      ∀ j m, MvPowerSeries.coeff m (δ j : MvPowerSeries (Fin n) Lc) = dco j m := by
  obtain ⟨k₀, hk₀fin, hk₀⟩ := hDfin
  letI := Gc.ultrametric
  have hθpos : 0 < ‖Gc.θ‖ := lt_trans zero_lt_one Gc.one_lt_norm_theta
  have hr : 0 < ‖Gc.θ‖ ^ (-a) := zpow_pos hθpos _
  have hmap : ∀ j, mapAlgSeries (algebraicClosure (RatFunc Fq) K).val (D j) = D j := by
    intro j
    funext m
    have hx := hk₀ j m
    have halg : IsAlgebraic (RatFunc Fq) (MvPowerSeries.coeff m (D j)) := by
      have : IsAlgebraic (RatFunc Fq) (⟨_, hx⟩ : k₀) := Algebra.IsAlgebraic.isAlgebraic _
      exact IntermediateField.isAlgebraic_iff.mp this
    change algEmb _ (MvPowerSeries.coeff m (D j)) = MvPowerSeries.coeff m (D j)
    rw [algEmb, dif_pos halg]
    rfl
  have hres : ∀ j, MvPowerSeries.IsRestricted (fun _ : Fin n => ‖Gc.θ‖ ^ (-a))
      (fun m => dco j m : MvPowerSeries (Fin n) Lc) := by
    intro j
    have h1 := hDent j K (algebraicClosure (RatFunc Fq) K).val _ hr
    rw [hmap j] at h1
    unfold MvPowerSeries.IsRestricted at h1 ⊢
    convert h1 using 2 with t
    congr 1
    change ‖dco j t‖ = ‖MvPowerSeries.coeff t (D j)‖
    rw [← hdco j t, hιK]
  exact ⟨fun j => ⟨fun m => dco j m, hres j⟩, fun j m => rfl⟩

/-- Helper for A2-3: the coefficients of the translate `f(X + c)` (`restrictedTranslate`) are the
Taylor sums `shiftSeries c f`. -/
theorem a2_coe_translate_eq_shiftSeries {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {n : ℕ} {r : ℝ} [Fact (0 < r)] (c : Fin n → K) (hc : ∀ i, ‖c i‖ ≤ r)
    (f : PolydiscAlg K n r) :
    ((TauCeti.MvPowerSeries.restrictedTranslate (r := fun _ : Fin n => r) c hc f :
      PolydiscAlg K n r) : MvPowerSeries (Fin n) K) = shiftSeries c (f : MvPowerSeries (Fin n) K) := by
  classical
  ext β
  have hs := TauCeti.MvPowerSeries.hasSum_coeff_restrictedTranslate c hc f β
  rw [← hs.tsum_eq]
  change _ = ∑' m : Fin n →₀ ℕ, MvPowerSeries.coeff m (f : MvPowerSeries (Fin n) K) *
    ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i)
  have hinj : Function.Injective (fun m : Fin n →₀ ℕ => m + β) := add_left_injective β
  rw [eq_comm, ← hinj.tsum_eq]
  · apply tsum_congr
    intro m
    simp only [Finsupp.add_apply, Nat.add_sub_cancel]
    rw [Finsupp.prod_fintype _ _ (fun i => by simp), Nat.cast_prod, Finset.prod_mul_distrib]
    ring
  · intro m hm
    by_cases hle : β ≤ m
    · exact ⟨m - β, tsub_add_cancel_of_le hle⟩
    · exfalso
      apply hm
      obtain ⟨i, hi⟩ : ∃ i, m i < β i := by
        by_contra h
        push Not at h
        exact hle (fun i => h i)
      have : ∏ i, (((m i).choose (β i) : ℕ) : K) * c i ^ (m i - β i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi]; simp)
      simp only [this, mul_zero]
/-- **A2-3** (`sec:transfer`, X2a for the series `D_j`: "Every nonvanishing in the assertion will
be preserved by exactly the same prime ideal argument"). `exists_expansion_hom` with `D₀ = 0`,
whose map `ex` additionally sends the lift `δ j` of `D j` to the class of the Taylor expansion
`D_j(c + X)` (`shiftSeries c (D j)`) in `S ⊆ L`.
Proof route: as for the `φ_k`: `ex = x2aExpansionHom` is `f ↦ (ι_K f)(c + X) mod 𝔭` through
`restrictedTranslate`, whose coefficients are exactly the sums `shiftSeries c`; the lift `δ j`
maps to `D j` under `ι_K` coefficientwise. -/
theorem a2_expansion_hom {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K] (p : ℕ) [Fact p.Prime]
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc] [CharP Lc p]
    (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K) (hιK : ∀ x, ‖ιK x‖ = ‖x‖)
    (a : ℤ) (m' : ℕ) (e : Fin m' → F.ObsIdx)
    (φ : Fin m' → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))
    (hc : ∀ i, ‖c i‖ ≤ ‖Gc.θ‖ ^ (-a))
    (hφ : ∀ k, MvPowerSeries.map ιK.toRingHom (φ k : MvPowerSeries (Fin F.n) Lc) =
      F.obsSeries (e k))
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) K) (dco : J → (Fin F.n →₀ ℕ) → Lc)
    (hdco : ∀ j m, ιK (dco j m) = MvPowerSeries.coeff m (D j))
    (δ : J → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))
    (hδ : ∀ j m, MvPowerSeries.coeff m (δ j : MvPowerSeries (Fin F.n) Lc) = dco j m) :
    letI := Gc.ultrametric
    ∃ ex : PolydiscAlg Lc F.n (‖Gc.θ‖ ^ (-a)) →+* F.L 𝔭,
      (∀ x : Lc, ex (algebraMap Lc _ x) = F.toL 𝔭 (ιK x)) ∧
      (∀ i, ex ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩ =
        F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩) ∧
      (∀ k, ex (φ k) = F.obs (arithEv c) 𝔭 (e k)) ∧
      (∀ j, ex (δ j) = algebraMap (F.S 𝔭) (F.L 𝔭)
        (Ideal.Quotient.mk 𝔭 (shiftSeries c (D j)))) ∧
      (h : WithBot ℕ∞) ≤ ringKrullDim (PolydiscAlg Lc F.n (‖Gc.θ‖ ^ (-a)) ⧸ RingHom.ker ex) := by
  letI := Gc.ultrametric
  obtain ⟨hC, hX, hφ', hψ'⟩ := x2aExpansionHom_spec F c 𝔭 0 Fin.elim0 p Gc ιK hιK a m' e φ
    (fun i => i.elim0) hc hφ (fun i => i.elim0)
  refine ⟨x2aExpansionHom F c 𝔭 Gc ιK hιK a hc, hC, hX, hφ', ?_,
    expansion_ringKrullDim_ge F c 𝔭 h hh 0 Fin.elim0 p Gc ιK hιK a m' e φ (fun i => i.elim0) _ hc
      rfl hC hX hφ' hψ'⟩
  intro j
  haveI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  letI : IsUltrametricDist K := (inferInstance : KinfAlg Fq K).ultrametric
  letI : CompleteSpace K := (inferInstance : KinfAlg Fq K).complete
  have hθpos : 0 < ‖Gc.θ‖ := lt_trans zero_lt_one Gc.one_lt_norm_theta
  haveI : Fact (0 < ‖Gc.θ‖ ^ (-a)) := ⟨zpow_pos hθpos (-a)⟩
  let mp : PolydiscAlg Lc F.n (‖Gc.θ‖ ^ (-a)) →+* PolydiscAlg K F.n (‖Gc.θ‖ ^ (-a)) :=
    TauCeti.MvPowerSeries.restrictedMap (c := fun _ : Fin F.n => ‖Gc.θ‖ ^ (-a))
      (ιK : Lc →+* K) (C := 1) (fun x => by show ‖(ιK x : K)‖ ≤ 1 * ‖x‖; rw [hιK x]; simp)
  have hmp : ((mp (δ j) : PolydiscAlg K F.n (‖Gc.θ‖ ^ (-a))) : MvPowerSeries (Fin F.n) K) =
      D j := by
    rw [TauCeti.MvPowerSeries.coe_restrictedMap]
    ext m
    rw [MvPowerSeries.coeff_map]
    change ιK (MvPowerSeries.coeff m (δ j : MvPowerSeries (Fin F.n) Lc)) = _
    rw [hδ, hdco]
  change algebraMap (F.S 𝔭) (F.L 𝔭) (Ideal.Quotient.mk 𝔭
    ((TauCeti.MvPowerSeries.restrictedTranslate (r := fun _ : Fin F.n => ‖Gc.θ‖ ^ (-a)) c hc
      (mp (δ j)) : PolydiscAlg K F.n (‖Gc.θ‖ ^ (-a))) : MvPowerSeries (Fin F.n) K)) = _
  rw [a2_coe_translate_eq_shiftSeries, hmp]

/-! ### A2-4, A2-5: evaluation as a `tsum` -/

/-- **A2-4** (evaluation of a polydisc series at a point of the polydisc is the sum of its
monomials). Proof route: `MvPowerSeries.restrictedEval₂` is defined as the `tsum`/limit of the
partial sums (unfold, `hasSum`), ultrametric summability of a restricted series. -/
theorem a2_polydiscEval_tsum {𝔽 : Type} [Field 𝔽] [Fintype 𝔽]
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc] {b : ℕ}
    (Gc : GaussField 𝔽 Lc b) (a : ℤ) {n : ℕ}
    {L : Type u} [NontriviallyNormedField L] [Algebra 𝔽 L] {H : ℕ}
    (G : GaussField 𝔽 L (b + H)) (ιc : Lc →ₐ[𝔽] L) (hιc : ∀ x, ‖ιc x‖ = ‖x‖)
    (u : Fin n → L) (hu : ∀ i, ‖u i‖ ≤ ‖Gc.θ‖ ^ (-a))
    (f : @PolydiscAlg Lc _ Gc.ultrametric n (‖Gc.θ‖ ^ (-a))) :
    letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
    polydiscEval ιc.toRingHom hιc u hu f =
      ∑' m : Fin n →₀ ℕ, ιc (MvPowerSeries.coeff m (f : MvPowerSeries (Fin n) Lc)) *
        ∏ i, u i ^ (m i) := by
  letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
  have hsum := MvPowerSeries.hasSum_restrictedEval₂ (c := fun _ : Fin n => ‖Gc.θ‖ ^ (-a))
    ιc.toRingHom u (fun x => (hιc x).le) hu f
  rw [polydiscEval, ← hsum.tsum_eq]
  exact tsum_congr fun m => by rw [TauCeti.Huber.weightedEvalTerm_def]; rfl

/-- **A2-5** (an isometric embedding commutes with a nonzero `tsum`). A nonzero `tsum` is
summable; an isometric field embedding is continuous and additive (`HasSum.map`), and injective. -/
theorem a2_tsum_ambient {𝔽 : Type*} [Field 𝔽] {L M : Type*} [NontriviallyNormedField L]
    [Algebra 𝔽 L] [NontriviallyNormedField M] [Algebra 𝔽 M] (amb : AmbientData 𝔽 L M)
    {ι : Type*} (f : ι → L) (h : ∑' i, f i ≠ 0) :
    ∑' i, amb.ι (f i) = amb.ι (∑' i, f i) := by
  have hs : Summable f := by
    by_contra hns
    exact h (tsum_eq_zero_of_not_summable hns)
  have hcont : Continuous (amb.ι.toRingHom.toAddMonoidHom) := by
    have hiso : Isometry amb.ι :=
      AddMonoidHomClass.isometry_of_norm amb.ι.toRingHom.toAddMonoidHom (fun x => amb.isometry x)
    exact hiso.continuous
  exact ((hs.hasSum.map amb.ι.toRingHom.toAddMonoidHom hcont).tsum_eq)

/-! ### A2-6: the numerical hypothesis at the fields of the transfer system -/

/-- Helper for A2-6: a `k`-embedding `ι : k̄_K → M'` extending `ι_M ∘ ι_K⁻¹` on the algebraic
elements of the image of `ι_K` (`IsAlgClosed.lift` over the relative algebraic closure of `k` in
`L_c`). -/
theorem a2_exists_algEmb {k K M' Lc : Type*} [Field k] [Field K] [Algebra k K] [Field M']
    [IsAlgClosed M'] [Algebra k M'] [Field Lc] (ιK : Lc →+* K) (ιM : Lc →+* M') (ρ : k →+* Lc)
    (hK : ιK.comp ρ = algebraMap k K) (hM : ιM.comp ρ = algebraMap k M') :
    ∃ ι : algebraicClosure k K →ₐ[k] M', ∀ (y : Lc) (hy : ιK y ∈ algebraicClosure k K),
      ι ⟨ιK y, hy⟩ = ιM y := by
  letI : Algebra k Lc := ρ.toAlgebra
  let fK : Lc →ₐ[k] K := { ιK with commutes' := fun r => RingHom.congr_fun hK r }
  let fM : Lc →ₐ[k] M' := { ιM with commutes' := fun r => RingHom.congr_fun hM r }
  let A := algebraicClosure k Lc
  have hjmem : ∀ a : A, fK a ∈ (algebraicClosure k K).toSubalgebra := fun a =>
    mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff fK fK.injective).2
      (mem_algebraicClosure_iff.1 a.2))
  let j : A →ₐ[k] algebraicClosure k K := (fK.comp A.val).codRestrict _ hjmem
  letI : Algebra A (algebraicClosure k K) := j.toRingHom.toAlgebra
  letI : Algebra A M' := (fM.comp A.val).toRingHom.toAlgebra
  haveI : IsScalarTower k A (algebraicClosure k K) :=
    IsScalarTower.of_algebraMap_eq (fun r => (j.commutes r).symm)
  haveI : IsScalarTower k A M' :=
    IsScalarTower.of_algebraMap_eq (fun r => ((fM.comp A.val).commutes r).symm)
  haveI : Algebra.IsAlgebraic A (algebraicClosure k K) := Algebra.IsAlgebraic.tower_top (K := k) _
  haveI : Module.IsTorsionFree A (algebraicClosure k K) := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree A M' := DivisionSemiring.to_moduleIsTorsionFree
  let g : algebraicClosure k K →ₐ[A] M' := IsAlgClosed.lift
  refine ⟨g.restrictScalars k, fun y hy => ?_⟩
  have hyA : y ∈ A := mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff fK fK.injective).1
    (mem_algebraicClosure_iff.1 hy))
  have h1 := g.commutes ⟨y, hyA⟩
  have h2 : algebraMap A (algebraicClosure k K) ⟨y, hyA⟩ = ⟨ιK y, hy⟩ := rfl
  rw [h2] at h1
  exact h1

/-- **A2-6** (translation of the numerical hypothesis `hd : F.NumColHyp Fq D d` into the language
of the Gauss base field). For every complete algebraically closed `M'` with an isometric
`𝔽`-embedding `ιM : L_c → M'` and every `u' ∈ M'^n` with `D_j(u') ≠ 0` (written through the lifts
`dco`), `d` entries of the transported functional columns `funColM ιM cf u'` are algebraically
independent over `M'(t)`.
Proof route: `M'` becomes a `CinfField Fq M'` (the `RatFunc Fq`-algebra structure from `θ ↦ ιM θ`
and `Fq ⊆ 𝔽` (`hFq`), `‖θ‖ = q`, `‖c‖ = 1` from `ιM` isometric); choose a `k`-embedding
`ι : k̄_K → M'` extending `ιM ∘ ιK⁻¹` on the image of `ι_K` (`IsAlgClosed.lift`, `k̄_K` algebraic
over that subfield); then `evalEntire ι (D j) u' = ∑' ιM (dco j m) u'^m`, and `numCol ι u'` is
`funColM ιM cf u'` (coefficientwise: `algEmb ι (funCoeff b m) = ιM (cf i b m)` by `hcf`); apply
`hd`. The hypothesis `hDalg` (algebraic coefficients, from `FiniteCoeffs`) is needed: `algEmb`
is `0` on transcendental elements, and without it the statement fails for a transcendental
constant `D j`. -/
theorem a2_numHyp_lc {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (F : Family Fq K) {J : Type*} (D : J → MvPowerSeries (Fin F.n) K) (d : ℕ)
    (hd : F.NumColHyp.{u, u} Fq D d)
    (hDalg : ∀ j m, IsAlgebraic (RatFunc Fq) (MvPowerSeries.coeff m (D j)))
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K]
    (hFq : ∀ x : Fq, ∃ y : 𝔽, algebraMap 𝔽 K y = algebraMap (RatFunc Fq) K (algebraMap Fq _ x))
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc]
    (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K) (hιK : ∀ x, ‖ιK x‖ = ‖x‖)
    (hθ : ιK Gc.θ = theta Fq K)
    (cf : Fin F.n → ℕ → ℕ → Lc) (hcf : ∀ i b m, ιK (cf i b m) = (F.φ i).funCoeff b m)
    (dco : J → (Fin F.n →₀ ℕ) → Lc) (hdco : ∀ j m, ιK (dco j m) = MvPowerSeries.coeff m (D j)) :
    ∀ (M' : Type u) [NontriviallyNormedField M'] [IsUltrametricDist M'] [CompleteSpace M']
      [IsAlgClosed M'] [Algebra 𝔽 M'] (ιM : Lc →ₐ[𝔽] M') (_ : ∀ x, ‖ιM x‖ = ‖x‖)
      (u' : Fin F.n → M'),
      (∀ j, ∑' m : Fin F.n →₀ ℕ, ιM (dco j m) * ∏ i, u' i ^ (m i) ≠ 0) →
      ∃ s : Finset F.FunIdx, s.card = d ∧
        AlgebraicIndependent (RatFunc M')
          (fun j : s => (HahnSeries.ofPowerSeries ℤ M' (F.funColM ιM.toRingHom cf u' j.1) :
            LaurentSeries M')) := by
  intro M' _ _ _ _ _ ιM hιM u' hu'
  classical
  choose εf hεf using hFq
  have hinj : Function.Injective (algebraMap 𝔽 K) := (algebraMap 𝔽 K).injective
  let ε : Fq →+* 𝔽 :=
    { toFun := εf
      map_one' := hinj (by simp only [hεf, map_one])
      map_mul' := fun x y => hinj (by simp only [hεf, map_mul])
      map_zero' := hinj (by simp only [hεf, map_zero])
      map_add' := fun x y => hinj (by simp only [hεf, map_add]) }
  have hε : ∀ c : Fq, algebraMap 𝔽 K (ε c) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) := hεf
  let ρ : RatFunc Fq →+* Lc := ratHom ε ιK Gc.θ hθ hε
  have hK : (ιK : Lc →+* K).comp ρ = algebraMap (RatFunc Fq) K := ιK_comp_ratHom ε ιK Gc.θ hθ hε
  letI : Algebra (RatFunc Fq) M' := ((ιM : Lc →+* M').comp ρ).toAlgebra
  let T : MTransport Fq K Lc M' := ⟨ρ, ιK, ιM, hK, rfl⟩
  haveI hKinf : KinfAlg Fq M' := T.kinfAlg hιK hιM inferInstance inferInstance
  haveI : CinfField Fq M' :=
    ⟨hKinf.ultrametric, hKinf.complete, inferInstance, hKinf.norm_theta, hKinf.norm_const⟩
  obtain ⟨ι, hι⟩ := a2_exists_algEmb (k := RatFunc Fq) (ιK : Lc →+* K) (ιM : Lc →+* M') ρ hK rfl
  have hemb : ∀ y : Lc, IsAlgebraic (RatFunc Fq) (ιK y) → algEmb ι (ιK y) = ιM y := by
    intro y hy
    rw [algEmb, dif_pos hy]
    exact hι y _
  haveI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hfalg : ∀ i b m, IsAlgebraic (RatFunc Fq) ((F.φ i).funCoeff b m) := by
    intro i b m
    unfold DrinfeldData.funCoeff
    exact ((F.φ i).expCoeff_isAlgebraic m).mul
      ((isAlgebraic_algebraMap (RatFunc.X : RatFunc Fq)).inv.pow _)
  have hnz : ∀ j, evalEntire ι (D j) u' ≠ 0 := by
    intro j
    have : evalEntire ι (D j) u' = ∑' m : Fin F.n →₀ ℕ, ιM (dco j m) * ∏ i, u' i ^ (m i) := by
      unfold evalEntire
      congr 1
      funext m
      rw [← hdco j m, hemb _ (by rw [hdco]; exact hDalg j m)]
    rw [this]
    exact hu' j
  obtain ⟨s, hs, hsi⟩ := hd M' ι u' hnz
  refine ⟨s, hs, ?_⟩
  convert hsi using 4 with j
  obtain ⟨⟨i, a, jj⟩, -⟩ := j
  simp only [Family.funColM, Family.numCol]
  congr 1
  funext b
  congr 3
  funext m
  rw [← hcf, hemb _ (by rw [hcf]; exact hfalg _ _ _)]
  rfl

/-- Reindexing an algebraically independent finite family along a bijection of index types. -/
theorem a2_indep_reindex {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A] (col : ι ≃ κ)
    (f : κ → A) (s : Finset κ) (hs : AlgebraicIndependent R (fun j : s => f j)) :
    ∃ s' : Finset ι, s'.card = s.card ∧ AlgebraicIndependent R (fun j : s' => f (col j)) := by
  classical
  refine ⟨s.map col.symm.toEmbedding, Finset.card_map _, ?_⟩
  let g : (s.map col.symm.toEmbedding) → s := fun j =>
    ⟨col j.1, by
      obtain ⟨x, hx, hxj⟩ := Finset.mem_map.mp j.2
      have : col j.1 = x := by
        rw [← hxj]
        exact col.apply_symm_apply x
      rw [this]; exact hx⟩
  have hinj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact col.injective (congrArg Subtype.val hab)
  exact hs.comp g hinj

/-! ### A2-7: the transfer system with numerical functional independence -/

/-- **A2-7** (`sec:transfer`, "Verification of the lifting hypotheses", for the second
assertion). `transfer_system` with `D₀ = 0` (no selected entries, no `ψ`), whose output
`AlgebraicIndependent` clause for `d` entries of `𝒢(u)` is derived from the numerical hypothesis
`hnum` (A2-6) at the point `ι u`, where `D_j(ι u) ≠ 0` by `hDu`.
Proof: copy of the proof of `transfer_system` with `D₀ = 0`; keep the bijection `col` of
`exists_transferSystem` and use `hT.Gs_eq` to identify `Gs` with `funColM`; `hnum` at
`ιM = amb.ι ∘ ιc`, `u' = amb.ι ∘ u` (`a2_tsum_ambient` for the nonvanishing), then
`a2_indep_reindex`. -/
theorem transfer_system_D {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
    (F : Family Fq K) (d : ℕ)
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 K] (p : ℕ) [Fact p.Prime]
    (hQ : ∀ i, ∃ s : ℕ, 1 ≤ s ∧ Fintype.card 𝔽 = (F.φ i).Q0 ^ s)
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc] [CharP Lc p]
    (Gc : GaussField 𝔽 Lc 0) (ιK : Lc →ₐ[𝔽] K) (hιK : ∀ x, ‖ιK x‖ = ‖x‖)
    (hθ : ιK Gc.θ = theta Fq K)
    (co : F.ObsIdx → ℕ → Lc) (hco : ∀ j m, ιK (co j m) = F.obsCoeff j m)
    (cf : Fin F.n → ℕ → ℕ → Lc) (hcf : ∀ i b m, ιK (cf i b m) = (F.φ i).funCoeff b m)
    (a : ℤ) (m' : ℕ) (e : Fin m' → F.ObsIdx)
    (φ : Fin m' → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))
    (g : ℕ) (γ : Fin g → Lc)
    (𝔓 : Ideal (@PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)))) (H : ℕ)
    (he : ∀ j, ∃ k, e k = j)
    (hφ : ∀ k, MvPowerSeries.map ιK.toRingHom (φ k : MvPowerSeries (Fin F.n) Lc) =
      F.obsSeries (e k))
    (hγκ : ∀ i j, ∃ l, ιK (γ l) = (F.φ i).κ j)
    (hγinv : ∀ i, ∃ l, ιK (γ l) = ((F.φ i).κ (F.φ i).r)⁻¹)
    (hγ : ∀ l, ∃ μ : Polynomial (MvPolynomial (Fin (0 + 1)) 𝔽), μ ≠ 0 ∧
      (μ.map (MvPolynomial.aeval Gc.marking).toRingHom).eval (γ l) = 0)
    {J : Type*} (dco : J → (Fin F.n →₀ ℕ) → Lc)
    (hnum : ∀ (M' : Type u) [NontriviallyNormedField M'] [IsUltrametricDist M'] [CompleteSpace M']
      [IsAlgClosed M'] [Algebra 𝔽 M'] (ιM : Lc →ₐ[𝔽] M') (_ : ∀ x, ‖ιM x‖ = ‖x‖)
      (u' : Fin F.n → M'),
      (∀ j, ∑' m : Fin F.n →₀ ℕ, ιM (dco j m) * ∏ i, u' i ^ (m i) ≠ 0) →
      ∃ s : Finset F.FunIdx, s.card = d ∧
        AlgebraicIndependent (RatFunc M')
          (fun j : s => (HahnSeries.ofPowerSeries ℤ M' (F.funColM ιM.toRingHom cf u' j.1) :
            LaurentSeries M')))
    -- output of `special`
    (L : Type u) [NontriviallyNormedField L] [Algebra 𝔽 L] [CharP L p]
    (G : GaussField 𝔽 L (0 + H)) (ιc : Lc →ₐ[𝔽] L) (hιc : ∀ x, ‖ιc x‖ = ‖x‖)
    (u : Fin F.n → L) (hu : ∀ i, ‖u i‖ ≤ ‖Gc.θ‖ ^ (-a))
    (hGθ : G.θ = ιc Gc.θ)
    (hker : ∀ f, (letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
          polydiscEval ιc.toRingHom hιc u hu f) = 0 ↔ f ∈ 𝔓)
    (hDu : ∀ j, ∑' m : Fin F.n →₀ ℕ, ιc (dco j m) * ∏ i, u i ^ (m i) ≠ 0)
    (hiso : letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
       let φu : Fin m' → L := fun k => polydiscEval ιc.toRingHom hιc u hu (φ k)
       let η : Fin (1 + (0 + H) + g + F.n + m') → L :=
         Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => G.θ) G.ζ)
           (fun l => ιc (γ l))) u) φu
       ∀ (M : Type u) [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
         [IsAlgClosed M] [Algebra 𝔽 M] (ιM : L →ₐ[𝔽] M) (hιM : ∀ x, ‖ιM x‖ = ‖x‖),
         ∃ ρ : ℝ, 0 < ρ ∧ ∀ x' ∈ Var.locus 𝔽 M (fun i => ιM (η i)),
           (∀ i : Fin (1 + (0 + H)), x' (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))) =
              ιM (η (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))))) →
           (∀ i, ‖x' i - ιM (η i)‖ ≤ ρ) →
           (∀ (hu' : ∀ i, ‖x' (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))‖ ≤
                ‖Gc.θ‖ ^ (-a)) (k : Fin m'),
              x' (Fin.natAdd (1 + (0 + H) + g + F.n) k) =
                polydiscEval (ιM.comp ιc).toRingHom (fun x => (hιM (ιc x)).trans (hιc x))
                  (fun i => x' (Fin.castAdd m' (Fin.natAdd (1 + (0 + H) + g) i))) hu' (φ k)) →
           x' = fun i => ιM (η i)) :
    letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
    ∃ (M : Type u) (_ : NontriviallyNormedField M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : IsAlgClosed M) (_ : Algebra 𝔽 M)
      (amb : AmbientData 𝔽 L M) (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
      (ηS : Fin S.m → L) (Gs : Fin S.D → PowerSeries M),
      S.h = H ∧ IsFrobPoint S Gf amb ηS Gs ∧ IsAdmissible S Gf amb ηS Gs ∧
      (∀ j, ηS j ∈ Algebra.adjoin 𝔽 (Set.range (Fin.append (Fin.append (Fin.append
        (Fin.append (fun _ : Fin 1 => G.θ) G.ζ) (fun l => ιc (γ l))) u)
        (fun k => polydiscEval ιc.toRingHom hιc u hu (φ k))))) ∧
      ∃ s : Finset (Fin S.D), s.card = d ∧
        AlgebraicIndependent (RatFunc M)
          (fun i : s => (HahnSeries.ofPowerSeries ℤ M (Gs i.1) : LaurentSeries M)) := by
  have hfun0 : ∀ (E : Type u) [Field E]
      (ev : @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a)) →+* E),
      RingHom.ker ev = 𝔓 →
      AlgebraicIndependent (RatFunc E) (fun i : Fin 0 =>
        (HahnSeries.ofPowerSeries ℤ E (PowerSeries.mk fun b => ev
          ((fun i : Fin 0 => i.elim0 : Fin 0 → ℕ → @PolydiscAlg Lc _ Gc.ultrametric F.n
            (‖Gc.θ‖ ^ (-a))) i b)) : LaurentSeries E)) :=
    fun E _ ev _ => algebraicIndependent_empty_type
  have hψ0 : ∀ i b, MvPowerSeries.map ιK.toRingHom
      (((fun i : Fin 0 => i.elim0 : Fin 0 → ℕ → @PolydiscAlg Lc _ Gc.ultrametric F.n
        (‖Gc.θ‖ ^ (-a))) i b : @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-a))) :
        MvPowerSeries (Fin F.n) Lc) = F.funSeries ((Fin.elim0 : Fin 0 → F.FunIdx) i) b :=
    fun i => i.elim0
  obtain ⟨M, _, _, _, _, _, amb, S, Gf, ηS, Gs, col, hT⟩ :=
    exists_transferSystem F 0 Fin.elim0 p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ
      (fun i => i.elim0) g γ 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hker hiso
  have hDu' : ∀ j, ∑' m : Fin F.n →₀ ℕ, (amb.ι.comp ιc) (dco j m) * ∏ i, (amb.ι (u i)) ^ (m i) ≠
      0 := by
    intro j
    have h1 : ∑' m : Fin F.n →₀ ℕ, (amb.ι.comp ιc) (dco j m) * ∏ i, (amb.ι (u i)) ^ (m i) =
        amb.ι (∑' m : Fin F.n →₀ ℕ, ιc (dco j m) * ∏ i, u i ^ (m i)) := by
      rw [← a2_tsum_ambient amb _ (hDu j)]
      congr 1
      funext m
      simp [map_mul, map_prod, map_pow]
    rw [h1]
    exact (map_ne_zero amb.ι).mpr (hDu j)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, amb, S,
    Gf, ηS, Gs, hT.h_eq,
    isFrobPoint_transferSystem F 0 Fin.elim0 p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ
      (fun i => i.elim0) g γ 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hker hiso
      amb S Gf ηS Gs col hT,
    ⟨transferSystem_L1 F 0 Fin.elim0 p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ
      (fun i => i.elim0) g γ 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hker hiso
      amb S Gf ηS Gs col hT,
      transferSystem_L2 F 0 Fin.elim0 p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ
      (fun i => i.elim0) g γ 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hker hiso
      amb S Gf ηS Gs col hT hγ,
      transferSystem_L3 F 0 Fin.elim0 p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ
      (fun i => i.elim0) g γ 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hker hiso
      amb S Gf ηS Gs col hT,
      transferSystem_L4 F 0 Fin.elim0 p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ
      (fun i => i.elim0) g γ 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hker hiso
      amb S Gf ηS Gs col hT hγ⟩,
    fun j => ?_, ?_⟩
  · rw [hT.pt j]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · obtain ⟨s, hs, hsi⟩ := hnum M (amb.ι.comp ιc) (fun x => (amb.isometry _).trans (hιc x))
      (fun i => amb.ι (u i)) hDu'
    obtain ⟨s', hs', hs'i⟩ := a2_indep_reindex col
      (fun j => (HahnSeries.ofPowerSeries ℤ M
        (F.funColM (amb.ι.comp ιc).toRingHom cf (fun i => amb.ι (u i)) j) : LaurentSeries M))
      s hsi
    refine ⟨s', hs'.trans hs, ?_⟩
    convert hs'i using 3 with i
    rw [hT.Gs_eq]

/-! ### A2-8: assembly -/

/-- **A2-8** (`sec:transfer`, final display `1 + b_0 + d_0 ≥ dim X ≥ 1 + b_0 + H + d`, second
assertion). Theorem A, second assertion, arithmetic convention, with exactly the statement of
`theoremA2_arithmetic`. The assembly mirrors `theoremA_arithmetic_proof`. -/
theorem theoremA2_arithmetic_proof {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) K)
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j))
    (hDξ : ∀ j, shiftSeries c (D j) ∉ 𝔭)
    (d : ℕ) (hd : F.NumColHyp.{u, u} Fq D d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  classical
  obtain ⟨k₀, hk₀fin, hk₀⟩ := hDfin
  -- A2-1: base Gauss field containing `k₀`
  obtain ⟨𝔽, _, _, _, p, _, Lc, _, _, _, Gc, ιK, hιK, hθ, hQ, hFq, hκ, hκinv, hobs, hfc, hk₀L⟩ :=
    a2_baseGaussField_arith F k₀
  choose dco hdco using fun j m => hk₀L _ (hk₀ j m)
  -- X2-0 with `D₀ = 0`: germ series and constants
  obtain ⟨a, m', e, φ, -, g, γ, hc, he, hφ, -, hγ, hγκ, hγinv⟩ :=
    exists_germ_series F c 0 Fin.elim0 p Gc ιK hιK hθ hκ hκinv hobs hfc
  -- A2-2: lifts of the series `D j`
  obtain ⟨δ, hδ⟩ := a2_entire_lift D ⟨k₀, hk₀fin, hk₀⟩ hDent Gc ιK hιK a dco hdco
  -- A2-3: expansion homomorphism
  obtain ⟨ex, hexC, hexX, hexφ, hexδ, hdim⟩ :=
    a2_expansion_hom F c 𝔭 h hh p Gc ιK hιK a m' e φ hc hφ D dco hdco δ hδ
  -- X2c: graph prime
  obtain ⟨𝔍, 𝔓, H, h𝔓, h𝔓le, hH, hhH, hrel⟩ :=
    exists_graph_prime F c 𝔭 h Gc ιK hθ a m' e φ g γ ex hexC hexX hexφ hdim
  -- the prime `𝔓 ⊆ ker ex` avoids every lift `δ j`
  have hδ𝔓 : ∀ j, δ j ∉ 𝔓 := by
    intro j hj
    have h0 : ex (δ j) = 0 := RingHom.mem_ker.mp (h𝔓le hj)
    rw [hexδ j] at h0
    have h1 : Ideal.Quotient.mk 𝔭 (shiftSeries c (D j)) = 0 :=
      (IsFractionRing.injective (F.S 𝔭) (F.L 𝔭)) (by rw [h0, map_zero])
    exact hDξ j (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  -- P2: isolated Gauss point
  obtain ⟨L, _, _, _, G, ιc, hιc, u, hu, hGθ, -, hker, -, htr, hiso⟩ :=
    special p Gc a φ γ hγ (fun j => j.elim0) 𝔍 𝔓 h𝔓 H hH
  have hDu : ∀ j, ∑' m : Fin F.n →₀ ℕ, ιc (dco j m) * ∏ i, u i ^ (m i) ≠ 0 := by
    intro j hj
    apply hδ𝔓 j
    rw [← hker]
    rw [a2_polydiscEval_tsum Gc a G ιc hιc u hu (δ j)]
    simpa [hδ j] using hj
  -- X4-X6 with numerical functional independence
  choose co hco using hobs
  choose cf hcf using hfc
  obtain ⟨M, _, _, _, _, _, amb, S, Gf, ηS, Gs, hSh, hpt, hadm, hadj, s₁, hs₁, hs₁i⟩ :=
    transfer_system_D F d p hQ Gc ιK hιK hθ co hco cf hcf a m' e φ g γ 𝔓 H he hφ hγκ hγinv hγ dco
      (a2_numHyp_lc F D d hd (fun j m => IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk₀ j m⟩ : k₀))) hFq Gc ιK hιK hθ cf hcf dco hdco)
      L G ιc hιc u hu hGθ hker hDu hiso
  -- L9: Frobenius lifting
  obtain ⟨t, ht, hti⟩ := frobenius_lifting S Gf amb ηS Gs hpt hadm d ⟨s₁, hs₁, hs₁i⟩
  -- X7a: counting
  obtain ⟨t', ht', hti'⟩ := exists_indep_of_mem_adjoin _ _ _ hadj htr t hti
  obtain ⟨s, hs, hsi⟩ := exists_obs_indep_of_specialization F c 𝔭 (fun l => ιK (γ l))
    (fun l => isAlgebraic_of_baseGauss Gc ιK hθ (γ l) (hγ l)) e _
    (fun P hP => specialization_relations Gc a φ γ 𝔓 G ιc hιc u hu hGθ hker P (hrel P hP))
    t' hti'
  exact exists_indep_card_le _ s hsi (h + d) (by omega)


/-! ## Setting (F): the second assertion, relative convention

The same pipeline as `theoremA_relative_proof` (`Transfer/Relative.lean`, X7c) with `D₀ = 0`.
New steps: `a2_baseGaussField_rel` (A2-R1), `rel_germ_D` (A2-R2), `a2_numHyp_rel` (A2-R3) and
`transfer_system_rel_D` (A2-R4, proved from A2-R3 and the relative transfer-system lemmas). -/

/-- **A2-R1** (`sec:transfer`, "Take generators of the ideal of the locus ... and let `K` be
generated over `k_0` by their coefficients", with `k_0` enlarged by the finite extension `k₀`
carrying the coefficients of `𝒟`). `exists_baseGaussField_rel` with the additional outputs
`k₀ ⊆ K'` and `Fq ⊆ 𝔽`.
Proof route: as `exists_baseGaussField_rel`, adding a `k`-basis of `k₀` to the generators of `K'`
(the field `k_0` of that proof is any finite extension containing the module coefficients);
`Fq ⊆ 𝔽` since `𝔽 ⊆ C` is the splitting field of `X^Q - X` with `Fq ⊆ 𝔽_Q`. -/
theorem a2_baseGaussField_rel {C : Type u} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (k₀ : IntermediateField (RatFunc Fq) C) [FiniteDimensional (RatFunc Fq) k₀] :
    ∃ (𝔽 : Type) (_ : Field 𝔽) (_ : Fintype 𝔽) (_ : Algebra 𝔽 C) (p : ℕ) (_ : Fact p.Prime)
      (K' : IntermediateField 𝔽 C) (b₀ : ℕ)
      (Lc : Type u) (_ : NontriviallyNormedField Lc) (_ : Algebra 𝔽 Lc) (_ : CharP Lc p)
      (Gc : GaussField 𝔽 Lc b₀) (ιK : K' →ₐ[𝔽] Lc) (hθK : theta Fq C ∈ K')
      (g : ℕ) (γK : Fin g → K'),
      ιK ⟨theta Fq C, hθK⟩ = Gc.θ ∧ ‖Gc.θ‖ = (Fintype.card Fq : ℝ) ∧
      (∀ i, ∃ s : ℕ, 1 ≤ s ∧ Fintype.card 𝔽 = (F.φ i).Q0 ^ s) ∧
      Algebra.trdeg 𝔽 K' ≤ ((1 + b₀ : ℕ) : Cardinal) ∧
      (∀ j m, F.obsCoeff j m ∈ K') ∧ (∀ i b m, (F.φ i).funCoeff b m ∈ K') ∧
      (∀ i j, ∃ l, (γK l : C) = (F.φ i).κ j) ∧
      (∀ i, ∃ l, (γK l : C) = ((F.φ i).κ (F.φ i).r)⁻¹) ∧
      (∀ j : Fin b₀, ∃ l, ιK (γK l) = Gc.ζ j) ∧
      (∀ x : K', ∃ μ : Polynomial (MvPolynomial (Fin (b₀ + 1)) 𝔽), μ ≠ 0 ∧
        (μ.map (aeval Gc.marking).toRingHom).eval (ιK x) = 0) ∧
      (∀ P : MvPolynomial F.ObsIdx C,
        eval₂ (algebraMap C (F.L 𝔭)) (fun j => F.obs relEv 𝔭 j) P = 0 →
        P ∈ Ideal.span (MvPolynomial.map (algebraMap K' C) ''
          {Q : MvPolynomial F.ObsIdx K' |
            eval₂ ((algebraMap C (F.L 𝔭)).comp (algebraMap K' C))
              (fun j => F.obs relEv 𝔭 j) Q = 0})) ∧
      (∀ x ∈ k₀, x ∈ K') ∧
      (∀ x : Fq, ∃ y : 𝔽, algebraMap 𝔽 C y = algebraMap (RatFunc Fq) C (algebraMap Fq _ x)) := by
  classical
  have hN : 0 < ∏ j : Fin F.n, (F.φ j).s := Finset.prod_pos fun j _ => (F.φ j).s_pos
  obtain ⟨𝔽, hF, hFin, hAlg, hcard⟩ := x0c_finite_field (C := C) (Fq := Fq) _ hN
  obtain ⟨ε, hε⟩ := exists_constEmb (Fq := Fq) (𝔽 := 𝔽) (K := C) ⟨_, hcard⟩
  obtain ⟨g₁, γ₁, hθ₁, hκ₁, hκr₁, hobs₁, hfun₁, hdef₁⟩ := x0c_field_of_definition (𝔽 := 𝔽) F 𝔭
  let bk := Module.finBasis (RatFunc Fq) k₀
  let nb := Module.finrank (RatFunc Fq) k₀
  let γ : Fin (g₁ + nb) → C := Fin.append γ₁ (fun b => (bk b : C))
  have hle : x0cField 𝔽 γ₁ ≤ x0cField 𝔽 γ := by
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨Fin.castAdd nb l, Fin.append_left _ _ _⟩
  have hθ : theta Fq C ∈ x0cField 𝔽 γ := hle hθ₁
  have hκ : ∀ i j, ∃ l, γ l = (F.φ i).κ j := fun i j => by
    obtain ⟨l, hl⟩ := hκ₁ i j
    exact ⟨Fin.castAdd nb l, by simp [γ, hl]⟩
  have hκr : ∀ i, ∃ l, γ l = ((F.φ i).κ (F.φ i).r)⁻¹ := fun i => by
    obtain ⟨l, hl⟩ := hκr₁ i
    exact ⟨Fin.castAdd nb l, by simp [γ, hl]⟩
  have hobs : ∀ j m, F.obsCoeff j m ∈ x0cField 𝔽 γ := fun j m => hle (hobs₁ j m)
  have hfun : ∀ i b m, (F.φ i).funCoeff b m ∈ x0cField 𝔽 γ := fun i b m => hle (hfun₁ i b m)
  have hdef : ∀ P : MvPolynomial F.ObsIdx C,
      eval₂ (algebraMap C (F.L 𝔭)) (fun j => F.obs relEv 𝔭 j) P = 0 →
      P ∈ Ideal.span (MvPolynomial.map (algebraMap (x0cField 𝔽 γ) C) ''
        {Q : MvPolynomial F.ObsIdx (x0cField 𝔽 γ) |
          eval₂ ((algebraMap C (F.L 𝔭)).comp (algebraMap (x0cField 𝔽 γ) C))
            (fun j => F.obs relEv 𝔭 j) Q = 0}) := by
    intro P hP
    refine Ideal.span_mono ?_ (hdef₁ P hP)
    rintro _ ⟨Q, hQ, rfl⟩
    have hcomp : (algebraMap (x0cField 𝔽 γ) C).comp
        (IntermediateField.inclusion hle).toRingHom = algebraMap (x0cField 𝔽 γ₁) C :=
      RingHom.ext fun _ => rfl
    refine ⟨Q.map (IntermediateField.inclusion hle).toRingHom, ?_, ?_⟩
    · change eval₂ _ _ _ = 0
      rw [MvPolynomial.eval₂_map, RingHom.comp_assoc, hcomp]
      exact hQ
    · rw [MvPolynomial.map_map, hcomp]
  obtain ⟨b₀, σ, hind, halg, htr⟩ := x0c_transcendence_basis (𝔽 := 𝔽) γ hθ
  have hp : CharP C (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap (RatFunc Fq) C).injective (ringChar Fq)
  have hv0 : (Fin.cons (theta Fq C) (fun j => γ (σ j)) : Fin (b₀ + 1) → C) 0 = theta Fq C :=
    Fin.cons_zero _ _
  have hvK : ∀ j, (Fin.cons (theta Fq C) (fun j => γ (σ j)) : Fin (b₀ + 1) → C) j ∈
      x0cField 𝔽 γ := by
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact hθ
    | succ k =>
      simp only [Fin.cons_succ]
      exact IntermediateField.subset_adjoin 𝔽 (Set.range γ) ⟨σ k, rfl⟩
  obtain ⟨Lc0, hNN0, hA0, G0, hG0, ι0, hι0⟩ := x0c_gauss_base (Fq := Fq) (𝔽 := 𝔽)
    (Fin.cons (theta Fq C) (fun j => γ (σ j)) : Fin (b₀ + 1) → C) hind
  obtain ⟨Lc, hNN, hA, hCL, Gc, ιK, hnorm, hθG, hζ, halgG⟩ :=
    x0c_finite_ext (𝔽 := 𝔽) (ringChar Fq) hp (x0cField 𝔽 γ)
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range γ))
      (Fin.cons (theta Fq C) (fun j => γ (σ j)) : Fin (b₀ + 1) → C) hv0 hθ hvK hind halg Lc0 G0
      ι0 hι0
  let γK : Fin (g₁ + nb) → x0cField 𝔽 γ := fun l =>
    ⟨γ l, IntermediateField.subset_adjoin 𝔽 (Set.range γ) ⟨l, rfl⟩⟩
  refine ⟨𝔽, hF, hFin, hAlg, ringChar Fq, ⟨CharP.char_is_prime Fq (ringChar Fq)⟩,
    x0cField 𝔽 γ, b₀, Lc, hNN, hA, hCL, Gc, ιK, hθ, g₁ + nb, γK, hθG, hnorm.trans hG0, ?_, htr,
    hobs, hfun, ?_, ?_, fun j => ⟨σ j, hζ j⟩, halgG, hdef, ?_, fun x => ⟨ε x, hε x⟩⟩
  · intro i
    refine ⟨(∏ j : Fin F.n, (F.φ j).s) / (F.φ i).s, ?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hN (Finset.dvd_prod_of_mem
        (fun j : Fin F.n => (F.φ j).s) (Finset.mem_univ i))) (F.φ i).s_pos
    · simp only [DrinfeldData.Q0]
      rw [hcard, ← pow_mul, Nat.mul_div_cancel' (Finset.dvd_prod_of_mem
        (fun j : Fin F.n => (F.φ j).s) (Finset.mem_univ i))]
  · intro i j
    obtain ⟨l, hl⟩ := hκ i j
    exact ⟨l, hl⟩
  · intro i
    obtain ⟨l, hl⟩ := hκr i
    exact ⟨l, hl⟩
  · intro x hx
    have hcE : ∀ y : Fq, algebraMap (RatFunc Fq) C (algebraMap Fq _ y) ∈
        (x0cField 𝔽 γ).toSubfield := fun y => by
      rw [← hε y]
      exact (x0cField 𝔽 γ).algebraMap_mem (ε y)
    have hkE : ∀ r : RatFunc Fq, algebraMap (RatFunc Fq) C r ∈ x0cField 𝔽 γ :=
      a2_algebraMap_ratFunc_mem (x0cField 𝔽 γ).toSubfield hθ hcE
    have hbE : ∀ b, (bk b : C) ∈ x0cField 𝔽 γ := fun b =>
      IntermediateField.subset_adjoin 𝔽 (Set.range γ) ⟨Fin.natAdd g₁ b, Fin.append_right _ _ _⟩
    have hsum := bk.sum_repr (⟨x, hx⟩ : k₀)
    have hx' : x = ∑ b, algebraMap (RatFunc Fq) C (bk.repr ⟨x, hx⟩ b) * (bk b : C) := by
      have := congrArg (fun y : k₀ => (y : C)) hsum
      simp only [IntermediateField.coe_sum, Algebra.smul_def] at this
      exact this.symm
    rw [hx']
    exact sum_mem fun b _ => mul_mem (hkE _) (hbE b)

/-- **A2-R2** (`sec:transfer`, "For the second assertion, all `D ∈ 𝒟` avoid `𝔮` by the same
contraction argument"). `rel_germ` with `D₀ = 0` (no selected entries, no `ψ`, no (fun) clause)
and, in addition, lifts `δ j ∈ L_c⟨U⟩` of the series `D j` (coefficients `ιK (dco j m)`) which lie
outside the minimal prime `𝔓`.
Proof route: lift as in A2-2 (entireness from `AlgEntire`, radius `1`). Let `𝔮₀` be the prime of
`L_c⟦U⟧` and `𝔮 = 𝔮₀ ∩ L_c⟨U⟩ ⊇ 𝔓` constructed in the proof of `rel_germ`. Since
`𝔮₀ ∩ K'⟦U⟧ = 𝔭₀ = 𝔭 ∩ K'⟦U⟧` (`exists_minimalPrime_comap_eq`) and `D j ∈ K'⟦U⟧ ∖ 𝔭`
(coefficients in `k₀ ⊆ K'`), we get `δ j ∉ 𝔮₀`, hence `δ j ∉ 𝔓`. The hypothesis `hFq`
(`Fq ⊆ 𝔽`, output of A2-R1) makes `K'` a `k`-algebra, so that the completed algebraic closure of
`L_c` becomes a `CinfField` to which `AlgEntire` applies. -/
theorem rel_germ_D {C : Type u} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 C] (K' : IntermediateField 𝔽 C) {b₀ : ℕ}
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc]
    (Gc : GaussField 𝔽 Lc b₀) (ιK : K' →ₐ[𝔽] Lc) (hθK : theta Fq C ∈ K')
    (hιθ : ιK ⟨theta Fq C, hθK⟩ = Gc.θ) (hθn : ‖Gc.θ‖ = (Fintype.card Fq : ℝ))
    (co : F.ObsIdx → ℕ → K') (hco : ∀ j m, (co j m : C) = F.obsCoeff j m)
    (cf : Fin F.n → ℕ → ℕ → K') (hcf : ∀ i b m, (cf i b m : C) = (F.φ i).funCoeff b m)
    (g : ℕ) (γK : Fin g → K')
    (hζ : ∀ j : Fin b₀, ∃ l, ιK (γK l) = Gc.ζ j)
    (halg : ∀ x : K', ∃ μ : Polynomial (MvPolynomial (Fin (b₀ + 1)) 𝔽), μ ≠ 0 ∧
      (μ.map (aeval Gc.marking).toRingHom).eval (ιK x) = 0)
    (m' : ℕ) (e : Fin m' → F.ObsIdx)
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) C) (hDfin : FiniteCoeffs Fq D)
    (hDent : ∀ j, AlgEntire.{u, u} Fq (D j)) (hDξ : ∀ j, D j ∉ 𝔭)
    (dco : J → (Fin F.n →₀ ℕ) → K') (hdco : ∀ j m, (dco j m : C) = MvPowerSeries.coeff m (D j)) (hFq : ∀ x : Fq, ∃ y : 𝔽, algebraMap 𝔽 C y =
      algebraMap (RatFunc Fq) C (algebraMap Fq _ x)) :
    ∃ (φ : Fin m' → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))))
      (δ : J → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))))
      (𝔍 : Finset (MvPolynomial (Fin (1 + g + F.n + m')) 𝔽))
      (𝔓 : Ideal (@PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))))) (H : ℕ),
      (∀ k, (φ k : MvPowerSeries (Fin F.n) Lc) =
        F.obsSeriesWith (fun j m => ιK (co j m)) (e k)) ∧
      (∀ l, ∃ μ : Polynomial (MvPolynomial (Fin (b₀ + 1)) 𝔽), μ ≠ 0 ∧
        (μ.map (aeval Gc.marking).toRingHom).eval (ιK (γK l)) = 0) ∧
      (∀ j : Fin b₀, ∃ l, ιK (γK l) = Gc.ζ j) ∧
      (𝔓 ∈ (Ideal.span ((fun P => letI := Gc.ultrametric
        aeval (Fin.append (Fin.append (Fin.append
          (fun _ : Fin 1 => algebraMap Lc _ Gc.θ) (fun l => algebraMap Lc _ (ιK (γK l))))
          (fun i => (⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩ :
            @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ)))))) φ) P) ''
          (↑𝔍 : Set (MvPolynomial (Fin (1 + g + F.n + m')) 𝔽)))).minimalPrimes) ∧
      ringKrullDim (@PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))) ⧸ 𝔓) = H ∧
      h ≤ H ∧
      (∀ P : MvPolynomial (Fin (1 + g + F.n + m')) 𝔽,
        eval₂ ((F.toL 𝔭).comp (algebraMap 𝔽 C))
          (F.arithPoint relEv 𝔭 (fun l => (γK l : C)) e) P = 0 →
        (letI := Gc.ultrametric
         aeval (Fin.append (Fin.append (Fin.append
          (fun _ : Fin 1 => algebraMap Lc _ Gc.θ) (fun l => algebraMap Lc _ (ιK (γK l))))
          (fun i => (⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩ :
            @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ)))))) φ) P) ∈ 𝔓) ∧
      (∀ j m, MvPowerSeries.coeff m (δ j : MvPowerSeries (Fin F.n) Lc) = ιK (dco j m)) ∧
      (∀ j, δ j ∉ 𝔓) := by
  classical
  letI := Gc.ultrametric
  haveI := Gc.complete
  obtain ⟨k₀, hk₀fin, hk₀⟩ := hDfin
  have hDalg : ∀ j m, IsAlgebraic (RatFunc Fq) (MvPowerSeries.coeff m (D j)) := fun j m =>
    IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk₀ j m⟩ : k₀))
  obtain ⟨φ, ψ, hφ, -⟩ :=
    exists_germ_series_rel F 0 Fin.elim0 K' Gc ιK hθK hιθ hθn co hco cf hcf m' e
  -- the lifts `δ j`: entireness through a complete algebraically closed `M ⊇ L_c`
  have hres : ∀ j, MvPowerSeries.IsRestricted (fun _ : Fin F.n => ‖Gc.θ‖ ^ (-(0 : ℤ)))
      (fun m => ιK (dco j m) : MvPowerSeries (Fin F.n) Lc) := by
    obtain ⟨M, _, _, _, _, _, ⟨amb⟩⟩ := x4a_ambient (𝔽 := 𝔽) Lc
    have hcK : ∀ y : Fq, algebraMap (RatFunc Fq) C (algebraMap Fq _ y) ∈ K'.toSubfield :=
      fun y => by
        obtain ⟨z, hz⟩ := hFq y
        rw [← hz]
        exact K'.algebraMap_mem z
    have hkK : ∀ r, algebraMap (RatFunc Fq) C r ∈ K' :=
      a2_algebraMap_ratFunc_mem K'.toSubfield hθK hcK
    let ρ : RatFunc Fq →+* K' :=
      { toFun := fun r => ⟨_, hkK r⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
    have hK : (K'.val : K' →+* C).comp ρ = algebraMap (RatFunc Fq) C := RingHom.ext fun _ => rfl
    let ιMK : K' →+* M := (amb.ι : Lc →+* M).comp (ιK : K' →+* Lc)
    letI : Algebra (RatFunc Fq) M := (ιMK.comp ρ).toAlgebra
    have hρX : ρ RatFunc.X = ⟨theta Fq C, hθK⟩ := Subtype.ext rfl
    have hθM : theta Fq M = amb.ι Gc.θ := by
      change amb.ι (ιK (ρ RatFunc.X)) = _
      rw [hρX, hιθ]
    haveI hKinf : KinfAlg Fq M := kinfAlg_of_norm_theta (Fq := Fq) inferInstance inferInstance
      (by rw [hθM, amb.isometry, hθn])
    haveI : CinfField Fq M :=
      ⟨hKinf.ultrametric, hKinf.complete, inferInstance, hKinf.norm_theta, hKinf.norm_const⟩
    obtain ⟨ι, hι⟩ := a2_exists_algEmb (k := RatFunc Fq) (K'.val : K' →+* C) ιMK ρ hK rfl
    intro j
    have h1 := hDent j M ι 1 one_pos
    unfold MvPowerSeries.IsRestricted at h1 ⊢
    have hr1 : ‖Gc.θ‖ ^ (-(0 : ℤ)) = 1 := by simp
    rw [hr1]
    convert h1 using 2 with t
    congr 1
    change ‖ιK (dco j t)‖ = ‖algEmb ι (MvPowerSeries.coeff t (D j))‖
    rw [← hdco j t, algEmb, dif_pos (by rw [hdco]; exact hDalg j t)]
    exact ((congrArg norm (hι (dco j t) _)).trans (amb.isometry _)).symm
  let δ : J → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))) := fun j =>
    ⟨fun m => ιK (dco j m), hres j⟩
  -- X3d: contraction to `K'⟦U⟧` keeps the dimension `≥ h`
  set 𝔭₀ : Ideal (MvPowerSeries (Fin F.n) K') :=
    𝔭.comap (MvPowerSeries.map (algebraMap K' C)) with h𝔭₀
  have : 𝔭₀.IsPrime := Ideal.IsPrime.comap _
  have hdim₀ : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin F.n) K' ⧸ 𝔭₀) :=
    hh.trans (ringKrullDim_le_comap_mvPowerSeries (K := K') (K' := C) 𝔭)
  -- X3c: a minimal prime `𝔮₀` of `𝔭₀ L_c⟦U⟧` contracting to `𝔭₀`, same dimension
  letI : Algebra K' Lc := ιK.toRingHom.toAlgebra
  obtain ⟨𝔮₀, h𝔮₀min, h𝔮₀c, h𝔮₀d⟩ := exists_minimalPrime_comap_eq (K := K') (K' := Lc) 𝔭₀
  have : 𝔮₀.IsPrime := h𝔮₀min.1.1
  -- `𝔮 = 𝔮₀ ∩ 𝒯`
  set ι𝒯 := (MvPowerSeries.IsRestricted.subring (R := Lc)
    (fun _ : Fin F.n => ‖Gc.θ‖ ^ (-(0 : ℤ)))).subtype with hι𝒯
  set 𝔮 := 𝔮₀.comap ι𝒯 with h𝔮
  have : 𝔮.IsPrime := Ideal.IsPrime.comap _
  have hdim : (h : WithBot ℕ∞) ≤ ringKrullDim
      (@PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))) ⧸ 𝔮) :=
    (hdim₀.trans_eq h𝔮₀d.symm).trans (ringKrullDim_le_comap_polydisc Gc 0 𝔮₀)
  -- X3e-4: graph equations and the minimal prime
  obtain ⟨𝔍, 𝔓, H, h𝔓, h𝔓le, hH, hhH, hrel⟩ :=
    exists_graph_prime_gen F.n (ringKrullDim_polydisc_le Gc 0 F.n)
      (aeval (Fin.append (Fin.append (Fin.append
          (fun _ : Fin 1 => algebraMap Lc _ Gc.θ) (fun l => algebraMap Lc _ (ιK (γK l))))
          (fun i => (⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩ :
            @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ)))))) φ))
      (eval₂Hom ((F.toL 𝔭).comp (algebraMap 𝔽 C)) (F.arithPoint relEv 𝔭 (fun l => (γK l : C)) e))
      𝔮 h hdim
      (fun P hP => rel_relation_mem F 𝔭 K' Gc ιK hθK hιθ co hco m' e φ hφ g γK 𝔮₀ h𝔮₀c P hP)
  refine ⟨φ, δ, 𝔍, 𝔓, H, hφ, fun l => halg (γK l), hζ, h𝔓, hH, hhH, hrel, fun j m => rfl,
    fun j hj => ?_⟩
  -- the contraction argument: `δ j ∈ 𝔓 ⊆ 𝔮₀` would put `D j` into `𝔭`
  let dK : MvPowerSeries (Fin F.n) K' := fun m => dco j m
  have h1 : ι𝒯 (δ j) ∈ 𝔮₀ := h𝔓le hj
  have h2 : ι𝒯 (δ j) = MvPowerSeries.map (algebraMap K' Lc) dK := by
    ext m
    rw [MvPowerSeries.coeff_map]
    rfl
  have h3 : dK ∈ 𝔭₀ := by
    rw [← h𝔮₀c, Ideal.mem_comap, ← h2]
    exact h1
  have h4 : MvPowerSeries.map (algebraMap K' C) dK = D j := by
    ext m
    rw [MvPowerSeries.coeff_map]
    exact hdco j m
  apply hDξ j
  rw [← h4]
  exact h3

/-- Helper for A2-R3: the coefficients `expCoeff` of a Drinfeld datum over any `k`-field are
algebraic over `k` (copy of `expCoeff_isAlgebraic` without norm). -/
theorem a2_expCoeff_isAlgebraic {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (n : ℕ) : IsAlgebraic (RatFunc Fq) (φ.expCoeff n) := by
  classical
  have hθ : IsAlgebraic (RatFunc Fq) (theta Fq C) := isAlgebraic_algebraMap _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [DrinfeldData.expCoeff]
      exact isAlgebraic_one
    · rw [DrinfeldData.expCoeff]
      refine IsAlgebraic.mul (IsAlgebraic.inv ((hθ.pow _).sub hθ)) ?_
      refine Finset.sum_induction _ (IsAlgebraic (RatFunc Fq)) (fun _ _ ha hb => ha.add hb)
        isAlgebraic_zero (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      exact IsAlgebraic.mul (φ.κ_alg (j + 1)) ((ih (m - j) (by omega)).pow _)

/-- Helper for A2-R3: the coefficients `funCoeff` are algebraic over `k`. -/
theorem a2_funCoeff_isAlgebraic {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) (b m : ℕ) : IsAlgebraic (RatFunc Fq) (φ.funCoeff b m) := by
  unfold DrinfeldData.funCoeff
  exact (a2_expCoeff_isAlgebraic φ m).mul
    ((isAlgebraic_algebraMap (RatFunc.X : RatFunc Fq)).inv.pow _)

/-- **A2-R3** (relative analogue of A2-6: the numerical hypothesis `hd` in the language of the
Gauss base field `L_c`, with the tables `ι_K ∘ cf`, `ι_K ∘ dco`).
Proof route: as A2-6, with the `k`-algebra structure of `M'` from `θ ↦ ιM θ` and `Fq ⊆ 𝔽`
(`hFq`); `ι : k̄_C → M'` extends `ιM ∘ ιK` on `K' ∩ k̄_C` (`IsAlgClosed.lift`). As in A2-6 the
coefficients of `D` must be algebraic (`hDalg`). -/
theorem a2_numHyp_rel {C : Type u} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) {J : Type*} (D : J → MvPowerSeries (Fin F.n) C) (d : ℕ)
    (hd : F.NumColHyp.{u, u} Fq D d)
    (hDalg : ∀ j m, IsAlgebraic (RatFunc Fq) (MvPowerSeries.coeff m (D j)))
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 C] (K' : IntermediateField 𝔽 C) {b₀ : ℕ}
    (hFq : ∀ x : Fq, ∃ y : 𝔽, algebraMap 𝔽 C y = algebraMap (RatFunc Fq) C (algebraMap Fq _ x))
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc]
    (Gc : GaussField 𝔽 Lc b₀) (ιK : K' →ₐ[𝔽] Lc) (hθK : theta Fq C ∈ K')
    (hιθ : ιK ⟨theta Fq C, hθK⟩ = Gc.θ) (hθn : ‖Gc.θ‖ = (Fintype.card Fq : ℝ))
    (cf : Fin F.n → ℕ → ℕ → K') (hcf : ∀ i b m, (cf i b m : C) = (F.φ i).funCoeff b m)
    (dco : J → (Fin F.n →₀ ℕ) → K') (hdco : ∀ j m, (dco j m : C) = MvPowerSeries.coeff m (D j)) :
    ∀ (M' : Type u) [NontriviallyNormedField M'] [IsUltrametricDist M'] [CompleteSpace M']
      [IsAlgClosed M'] [Algebra 𝔽 M'] (ιM : Lc →ₐ[𝔽] M') (_ : ∀ x, ‖ιM x‖ = ‖x‖)
      (u' : Fin F.n → M'),
      (∀ j, ∑' m : Fin F.n →₀ ℕ, ιM (ιK (dco j m)) * ∏ i, u' i ^ (m i) ≠ 0) →
      ∃ s : Finset F.FunIdx, s.card = d ∧
        AlgebraicIndependent (RatFunc M')
          (fun j : s => (HahnSeries.ofPowerSeries ℤ M'
            (F.funColM ιM.toRingHom (fun i₀ t m => ιK (cf i₀ t m)) u' j.1) : LaurentSeries M')) := by
  intro M' _ _ _ _ _ ιM hιM u' hu'
  classical
  have hcK : ∀ y : Fq, algebraMap (RatFunc Fq) C (algebraMap Fq _ y) ∈ K'.toSubfield := fun y => by
    obtain ⟨z, hz⟩ := hFq y
    rw [← hz]
    exact K'.algebraMap_mem z
  have hkK : ∀ r, algebraMap (RatFunc Fq) C r ∈ K' :=
    a2_algebraMap_ratFunc_mem K'.toSubfield hθK hcK
  let ρ : RatFunc Fq →+* K' :=
    { toFun := fun r => ⟨_, hkK r⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hK : (K'.val : K' →+* C).comp ρ = algebraMap (RatFunc Fq) C := RingHom.ext fun _ => rfl
  let ιMK : K' →+* M' := (ιM : Lc →+* M').comp (ιK : K' →+* Lc)
  letI : Algebra (RatFunc Fq) M' := (ιMK.comp ρ).toAlgebra
  have hρX : ρ RatFunc.X = ⟨theta Fq C, hθK⟩ := Subtype.ext rfl
  have hθM : theta Fq M' = ιM Gc.θ := by
    change ιM (ιK (ρ RatFunc.X)) = _
    rw [hρX, hιθ]
  haveI hKinf : KinfAlg Fq M' := kinfAlg_of_norm_theta (Fq := Fq) inferInstance inferInstance
    (by rw [hθM, hιM, hθn])
  haveI : CinfField Fq M' :=
    ⟨hKinf.ultrametric, hKinf.complete, inferInstance, hKinf.norm_theta, hKinf.norm_const⟩
  obtain ⟨ι, hι⟩ := a2_exists_algEmb (k := RatFunc Fq) (K'.val : K' →+* C) ιMK ρ hK rfl
  have hemb : ∀ y : K', IsAlgebraic (RatFunc Fq) (y : C) → algEmb ι (y : C) = ιM (ιK y) := by
    intro y hy
    rw [algEmb, dif_pos hy]
    exact hι y _
  have hnz : ∀ j, evalEntire ι (D j) u' ≠ 0 := by
    intro j
    have : evalEntire ι (D j) u' =
        ∑' m : Fin F.n →₀ ℕ, ιM (ιK (dco j m)) * ∏ i, u' i ^ (m i) := by
      unfold evalEntire
      congr 1
      funext m
      rw [← hdco j m, hemb _ (by rw [hdco]; exact hDalg j m)]
    rw [this]
    exact hu' j
  obtain ⟨s, hs, hsi⟩ := hd M' ι u' hnz
  refine ⟨s, hs, ?_⟩
  convert hsi using 4 with j
  obtain ⟨⟨i, a, jj⟩, -⟩ := j
  simp only [Family.funColM, Family.numCol]
  congr 1
  funext b
  congr 3
  funext m
  rw [← hcf, hemb _ (by rw [hcf]; exact a2_funCoeff_isAlgebraic _ _ _)]
  rfl

/-- **A2-R4** (relative analogue of `transfer_system_D`). `transfer_system_rel` with `D₀ = 0`,
whose clause "`d` entries of `𝒢(u)` are independent" comes from A2-R3 at `ιM = amb.ι ∘ ιc`,
`u' = amb.ι ∘ u`. -/
theorem transfer_system_rel_D {C : Type u} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (d : ℕ)
    {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [Algebra 𝔽 C] (p : ℕ) [Fact p.Prime]
    (hQ : ∀ i, ∃ s : ℕ, 1 ≤ s ∧ Fintype.card 𝔽 = (F.φ i).Q0 ^ s)
    (K' : IntermediateField 𝔽 C) {b₀ : ℕ}
    {Lc : Type u} [NontriviallyNormedField Lc] [Algebra 𝔽 Lc] [CharP Lc p]
    (Gc : GaussField 𝔽 Lc b₀) (ιK : K' →ₐ[𝔽] Lc) (hθK : theta Fq C ∈ K')
    (hιθ : ιK ⟨theta Fq C, hθK⟩ = Gc.θ) (hθn : ‖Gc.θ‖ = (Fintype.card Fq : ℝ))
    (co : F.ObsIdx → ℕ → K') (hco : ∀ j m, (co j m : C) = F.obsCoeff j m)
    (cf : Fin F.n → ℕ → ℕ → K') (hcf : ∀ i b m, (cf i b m : C) = (F.φ i).funCoeff b m)
    (m' : ℕ) (e : Fin m' → F.ObsIdx)
    (φ : Fin m' → @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))))
    (g : ℕ) (γK : Fin g → K')
    (𝔓 : Ideal (@PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))))) (H : ℕ)
    (he : ∀ j, ∃ k, e k = j)
    (hφ : ∀ k, (φ k : MvPowerSeries (Fin F.n) Lc) =
      F.obsSeriesWith (fun j m => ιK (co j m)) (e k))
    (hγκ : ∀ i j, ∃ l, (γK l : C) = (F.φ i).κ j)
    (hγinv : ∀ i, ∃ l, (γK l : C) = ((F.φ i).κ (F.φ i).r)⁻¹)
    (hγR : ∀ l, ∃ μ : Polynomial (MvPolynomial (Fin (b₀ + 1)) 𝔽), μ ≠ 0 ∧
      (μ.map (MvPolynomial.aeval Gc.marking).toRingHom).eval (ιK (γK l)) = 0)
    {J : Type*} (dco : J → (Fin F.n →₀ ℕ) → K')
    (hnum : ∀ (M' : Type u) [NontriviallyNormedField M'] [IsUltrametricDist M'] [CompleteSpace M']
      [IsAlgClosed M'] [Algebra 𝔽 M'] (ιM : Lc →ₐ[𝔽] M') (_ : ∀ x, ‖ιM x‖ = ‖x‖)
      (u' : Fin F.n → M'),
      (∀ j, ∑' m : Fin F.n →₀ ℕ, ιM (ιK (dco j m)) * ∏ i, u' i ^ (m i) ≠ 0) →
      ∃ s : Finset F.FunIdx, s.card = d ∧
        AlgebraicIndependent (RatFunc M')
          (fun j : s => (HahnSeries.ofPowerSeries ℤ M'
            (F.funColM ιM.toRingHom (fun i₀ t m => ιK (cf i₀ t m)) u' j.1) : LaurentSeries M')))
    -- output of `special` at `b = b₀`
    (L : Type u) [NontriviallyNormedField L] [Algebra 𝔽 L] [CharP L p]
    (G : GaussField 𝔽 L (b₀ + H)) (ιc : Lc →ₐ[𝔽] L) (hιc : ∀ x, ‖ιc x‖ = ‖x‖)
    (u : Fin F.n → L) (hu : ∀ i, ‖u i‖ ≤ ‖Gc.θ‖ ^ (-(0 : ℤ)))
    (hGθ : G.θ = ιc Gc.θ) (hGζ : ∀ j : Fin b₀, G.ζ (Fin.castAdd H j) = ιc (Gc.ζ j))
    (hker : ∀ f, (letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
          polydiscEval ιc.toRingHom hιc u hu f) = 0 ↔ f ∈ 𝔓)
    (hDu : ∀ j, ∑' m : Fin F.n →₀ ℕ, ιc (ιK (dco j m)) * ∏ i, u i ^ (m i) ≠ 0)
    (hiso : letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
       let φu : Fin m' → L := fun k => polydiscEval ιc.toRingHom hιc u hu (φ k)
       let η : Fin (1 + (b₀ + H) + g + F.n + m') → L :=
         Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => G.θ) G.ζ)
           (fun l => ιc (ιK (γK l)))) u) φu
       ∀ (M : Type u) [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
         [IsAlgClosed M] [Algebra 𝔽 M] (ιM : L →ₐ[𝔽] M) (hιM : ∀ x, ‖ιM x‖ = ‖x‖),
         ∃ ρ : ℝ, 0 < ρ ∧ ∀ x' ∈ Var.locus 𝔽 M (fun i => ιM (η i)),
           (∀ i : Fin (1 + (b₀ + H)), x' (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))) =
              ιM (η (Fin.castAdd m' (Fin.castAdd F.n (Fin.castAdd g i))))) →
           (∀ i, ‖x' i - ιM (η i)‖ ≤ ρ) →
           (∀ (hu' : ∀ i, ‖x' (Fin.castAdd m' (Fin.natAdd (1 + (b₀ + H) + g) i))‖ ≤
                ‖Gc.θ‖ ^ (-(0 : ℤ))) (k : Fin m'),
              x' (Fin.natAdd (1 + (b₀ + H) + g + F.n) k) =
                polydiscEval (ιM.comp ιc).toRingHom (fun x => (hιM (ιc x)).trans (hιc x))
                  (fun i => x' (Fin.castAdd m' (Fin.natAdd (1 + (b₀ + H) + g) i))) hu' (φ k)) →
           x' = fun i => ιM (η i)) :
    letI := Gc.ultrametric; letI := G.ultrametric; letI := G.complete
    ∃ (M : Type u) (_ : NontriviallyNormedField M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : IsAlgClosed M) (_ : Algebra 𝔽 M)
      (amb : AmbientData 𝔽 L M) (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
      (ηS : Fin S.m → L) (Gs : Fin S.D → PowerSeries M),
      S.h = b₀ + H ∧ IsFrobPoint S Gf amb ηS Gs ∧ IsAdmissible S Gf amb ηS Gs ∧
      (∀ j, ηS j ∈ Algebra.adjoin 𝔽 (Set.range (Fin.append (Fin.append (Fin.append
        (Fin.append (fun _ : Fin 1 => G.θ) G.ζ) (fun l => ιc (ιK (γK l)))) u)
        (fun k => polydiscEval ιc.toRingHom hιc u hu (φ k))))) ∧
      ∃ s : Finset (Fin S.D), s.card = d ∧
        AlgebraicIndependent (RatFunc M)
          (fun i : s => (HahnSeries.ofPowerSeries ℤ M (Gs i.1) : LaurentSeries M)) := by
  have hfun0 : ∀ (E : Type u) [Field E]
      (ev : @PolydiscAlg Lc _ Gc.ultrametric F.n (‖Gc.θ‖ ^ (-(0 : ℤ))) →+* E),
      RingHom.ker ev = 𝔓 →
      AlgebraicIndependent (RatFunc E) (fun i : Fin 0 =>
        (HahnSeries.ofPowerSeries ℤ E (PowerSeries.mk fun b => ev
          ((fun i : Fin 0 => i.elim0 : Fin 0 → ℕ → @PolydiscAlg Lc _ Gc.ultrametric F.n
            (‖Gc.θ‖ ^ (-(0 : ℤ)))) i b)) : LaurentSeries E)) :=
    fun E _ ev _ => algebraicIndependent_empty_type
  have hψ0 : ∀ i b,
      (((fun i : Fin 0 => i.elim0 : Fin 0 → ℕ → @PolydiscAlg Lc _ Gc.ultrametric F.n
        (‖Gc.θ‖ ^ (-(0 : ℤ)))) i b : @PolydiscAlg Lc _ Gc.ultrametric F.n
          (‖Gc.θ‖ ^ (-(0 : ℤ)))) : MvPowerSeries (Fin F.n) Lc) =
        F.funSeriesWith (fun i b m => ιK (cf i b m)) ((Fin.elim0 : Fin 0 → F.FunIdx) i) b :=
    fun i => i.elim0
  obtain ⟨M, _, _, _, _, _, amb, S, Gf, ηS, Gs, col, hT⟩ :=
    exists_transferSystem_rel F 0 Fin.elim0 p hQ K' Gc ιK hθK hιθ hθn co hco cf hcf m' e φ
      (fun i => i.elim0) g γK 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hGζ hker hiso
  have hDu' : ∀ j, ∑' m : Fin F.n →₀ ℕ, (amb.ι.comp ιc) (ιK (dco j m)) *
      ∏ i, (amb.ι (u i)) ^ (m i) ≠ 0 := by
    intro j
    have h1 : ∑' m : Fin F.n →₀ ℕ, (amb.ι.comp ιc) (ιK (dco j m)) *
        ∏ i, (amb.ι (u i)) ^ (m i) =
        amb.ι (∑' m : Fin F.n →₀ ℕ, ιc (ιK (dco j m)) * ∏ i, u i ^ (m i)) := by
      rw [← a2_tsum_ambient amb _ (hDu j)]
      congr 1
      funext m
      simp [map_mul, map_prod, map_pow]
    rw [h1]
    exact (map_ne_zero amb.ι).mpr (hDu j)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, amb, S,
    Gf, ηS, Gs, hT.h_eq,
    x4r_frobPoint F 0 Fin.elim0 p hQ K' Gc ιK hθK hιθ hθn co hco cf hcf m' e φ
      (fun i => i.elim0) g γK 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hGζ hker hiso
      amb S Gf ηS Gs col hT,
    ⟨x4r_L1 F 0 Fin.elim0 p hQ K' Gc ιK hθK hιθ hθn co hco cf hcf m' e φ
      (fun i => i.elim0) g γK 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hGζ hker hiso
      amb S Gf ηS Gs col hT,
      x4r_L2 F 0 Fin.elim0 p hQ K' Gc ιK hθK hιθ hθn co hco cf hcf m' e φ
      (fun i => i.elim0) g γK 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hGζ hker hiso
      amb S Gf ηS Gs col hT hγR,
      x4r_L3 F 0 Fin.elim0 p hQ K' Gc ιK hθK hιθ hθn co hco cf hcf m' e φ
      (fun i => i.elim0) g γK 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hGζ hker hiso
      amb S Gf ηS Gs col hT,
      x4r_L4 F 0 Fin.elim0 p hQ K' Gc ιK hθK hιθ hθn co hco cf hcf m' e φ
      (fun i => i.elim0) g γK 𝔓 H he hφ hψ0 hγκ hγinv hfun0 L G ιc hιc u hu hGθ hGζ hker hiso
      amb S Gf ηS Gs col hT hγR⟩,
    fun j => ?_, ?_⟩
  · rw [hT.pt j]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · obtain ⟨s, hs, hsi⟩ := hnum M (amb.ι.comp ιc) (fun x => (amb.isometry _).trans (hιc x))
      (fun i => amb.ι (u i)) hDu'
    obtain ⟨s', hs', hs'i⟩ := a2_indep_reindex col
      (fun j => (HahnSeries.ofPowerSeries ℤ M
        (F.funColM (amb.ι.comp ιc).toRingHom (fun i₀ t m => ιK (cf i₀ t m))
          (fun i => amb.ι (u i)) j) : LaurentSeries M))
      s hsi
    refine ⟨s', hs'.trans hs, ?_⟩
    convert hs'i using 3 with i
    rw [hT.Gs_eq]

/-- **A2-R5** (`sec:transfer`, final display, second assertion, setting (F)). Theorem A, second
assertion, relative convention, with exactly the statement of `theoremA2_relative`. The assembly
mirrors `theoremA_relative_proof`. -/
theorem theoremA2_relative_proof {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    {J : Type*} (D : J → MvPowerSeries (Fin F.n) C)
    (hDfin : FiniteCoeffs Fq D) (hDent : ∀ j, AlgEntire.{u, u} Fq (D j))
    (hDξ : ∀ j, D j ∉ 𝔭)
    (d : ℕ) (hd : F.NumColHyp.{u, u} Fq D d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  classical
  obtain ⟨k₀, hk₀fin, hk₀⟩ := hDfin
  -- A2-R1: base Gauss field and the field of definition `K'`, containing `k₀`
  obtain ⟨𝔽, _, _, _, p, _, K', b₀, Lc, _, _, _, Gc, ιK, hθK, g, γK, hιθ, hθn, hQ, htrK,
    hobs, hfc, hγκ, hγinv, hζ, halg, hdef, hk₀K, hFq⟩ := a2_baseGaussField_rel F 𝔭 k₀
  let co : F.ObsIdx → ℕ → K' := fun j m => ⟨F.obsCoeff j m, hobs j m⟩
  let cf : Fin F.n → ℕ → ℕ → K' := fun i b m => ⟨(F.φ i).funCoeff b m, hfc i b m⟩
  have hco : ∀ j m, (co j m : C) = F.obsCoeff j m := fun _ _ => rfl
  have hcf : ∀ i b m, (cf i b m : C) = (F.φ i).funCoeff b m := fun _ _ _ => rfl
  let dco : J → (Fin F.n →₀ ℕ) → K' := fun j m => ⟨MvPowerSeries.coeff m (D j), hk₀K _ (hk₀ j m)⟩
  have hdco : ∀ j m, (dco j m : C) = MvPowerSeries.coeff m (D j) := fun _ _ => rfl
  -- enumerate all observations
  let m' := Fintype.card F.ObsIdx
  let e : Fin m' → F.ObsIdx := (Fintype.equivFin F.ObsIdx).symm
  have he : ∀ j, ∃ k, e k = j := fun j => ⟨Fintype.equivFin F.ObsIdx j, by simp [e]⟩
  -- A2-R2: germ, graph equations, minimal prime avoiding the lifts `δ j` (`a = 0`)
  obtain ⟨φ, δ, 𝔍, 𝔓, H, hφ, hγ, hζγ, h𝔓, hH, hhH, hrel, hδ, hδ𝔓⟩ :=
    rel_germ_D F 𝔭 h hh K' Gc ιK hθK hιθ hθn co hco cf hcf g γK hζ halg m' e D
      ⟨k₀, hk₀fin, hk₀⟩ hDent hDξ dco hdco hFq
  -- P2: isolated Gauss point at `b = b₀`
  obtain ⟨L, _, _, _, G, ιc, hιc, u, hu, hGθ, hGζ, hker, -, htr, hiso⟩ :=
    special p Gc 0 φ (fun l => ιK (γK l)) hγ hζγ 𝔍 𝔓 h𝔓 H hH
  have hDu : ∀ j, ∑' m : Fin F.n →₀ ℕ, ιc (ιK (dco j m)) * ∏ i, u i ^ (m i) ≠ 0 := by
    intro j hj
    apply hδ𝔓 j
    rw [← hker]
    rw [a2_polydiscEval_tsum Gc 0 G ιc hιc u hu (δ j)]
    simpa [hδ j] using hj
  -- X4r: Frobenius system with admissible point and numerical functional independence
  obtain ⟨M, _, _, _, _, _, amb, S, Gf, ηS, Gs, hSh, hpt, hadm, hadj, s₁, hs₁, hs₁i⟩ :=
    transfer_system_rel_D F d p hQ K' Gc ιK hθK hιθ hθn co hco cf hcf m' e φ g γK 𝔓 H he hφ
      hγκ hγinv (fun l => halg (γK l)) dco (a2_numHyp_rel F D d hd (fun j m => IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk₀ j m⟩ : k₀))) K' hFq Gc ιK hθK hιθ hθn cf hcf
        dco hdco)
      L G ιc hιc u hu hGθ hGζ hker hDu hiso
  -- L9: Frobenius lifting
  obtain ⟨t, ht, hti⟩ := frobenius_lifting S Gf amb ηS Gs hpt hadm d ⟨s₁, hs₁, hs₁i⟩
  -- X7a: counting
  obtain ⟨t', ht', hti'⟩ := exists_indep_of_mem_adjoin _ _ _ hadj htr t hti
  obtain ⟨s, hs, hsi⟩ := exists_obs_indep_of_specialization_rel F 𝔭 K' b₀ htrK hθK γK e hdef _
    (fun P hP => specialization_relations Gc 0 φ (fun l => ιK (γK l)) 𝔓 G ιc hιc u hu hGθ hker P
      (hrel P hP))
    t' hti'
  exact exists_indep_card_le _ s hsi (h + d) (by omega)

end DenisAxSchanuel
