module

public import Mathlib
public import TauCeti.RingTheory.MvPowerSeries.Ideal
public import TauCeti.RingTheory.MvPowerSeries.Completion
public import TauCeti.RingTheory.Flat.LocalCriterion
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.RingTheory.Ideal.GoingDown
public import TauCeti.Algebra.Module.Submodule.LinearMap
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.Algebra.Ring.Subgroup
public import TauCeti.GroupTheory.Torsion
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
public import TauCeti.LinearAlgebra.TensorProduct.Submodule
public import TauCeti.LinearAlgebra.TensorProduct.Torsion
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.Filtered
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.FilteredAlgebra.Basic
public import TauCeti.RingTheory.FilteredAlgebra.Completion
public import TauCeti.RingTheory.FilteredAlgebra.Map
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Order
public import TauCeti.RingTheory.Ideal.TensorProduct
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.Localization.Annihilator
public import TauCeti.RingTheory.Localization.Ideal
public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.Polynomial.Ideal
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.Support
public import TauCeti.RingTheory.TensorProduct.Finite
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Transfer: algebraic lemmas (owner task S3, part 1; worker tasks X1, X3)

Preprint `body.tex`, §`sec:transfer` ("Preserving the functional degree", "The coefficient field
and the dimension of the germ"). The analytic statements X2, X4–X7 are written in
`Transfer/Main.lean` (owner task S3b) once E and P are merged.
-/

namespace DenisAxSchanuel

open scoped RatFunc

/-- The coefficient matrix of `t^j f^a` (`j, a_i ≤ b`) truncated to the first `R` coefficients:
rows are coefficient indices `< R`, columns are pairs `(j, a)`. -/
noncomputable def monomialCoeffMatrix {L : Type*} [Field L] {D₀ : ℕ} (f : Fin D₀ → PowerSeries L)
    (b R : ℕ) : Matrix (Fin R) (Fin (b + 1) × (Fin D₀ → Fin (b + 1))) L :=
  fun r ja => PowerSeries.coeff r.1
    (PowerSeries.X ^ ja.1.1 * ∏ i, f i ^ (ja.2 i).1)

/-- X1 helper: `ofPowerSeries ℤ L` maps `Polynomial.toPowerSeries` compatibly with
`algebraMap (Polynomial L) (RatFunc L)` via `RatFunc.liftAlgebra`. -/
private lemma algebraMap_ratFunc_polynomial_eq {L : Type*} [Field L] (q : Polynomial L) :
    algebraMap (RatFunc L) (LaurentSeries L) (algebraMap (Polynomial L) (RatFunc L) q) =
      HahnSeries.ofPowerSeries ℤ L (q : PowerSeries L) := by
  rw [← IsScalarTower.algebraMap_apply (Polynomial L) (RatFunc L) (LaurentSeries L)]
  exact rfl

/-- X1a helper: the monomials `t^j ∏ f_i^{a_i}` are `L`-linearly independent in `L⟦t⟧`
when the `f_i` are algebraically independent over `L(t)`. -/
private lemma linearIndependent_monomials {L : Type*} [Field L] {D₀ : ℕ}
    (f : Fin D₀ → PowerSeries L)
    (hf : AlgebraicIndependent (RatFunc L)
      (fun i => (HahnSeries.ofPowerSeries ℤ L (f i) : LaurentSeries L)))
    (b : ℕ) :
    LinearIndependent L
      (fun ja : Fin (b + 1) × (Fin D₀ → Fin (b + 1)) =>
        PowerSeries.X ^ ja.1.1 * ∏ i, f i ^ (ja.2 i).1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let coeffPoly : (Fin D₀ → Fin (b + 1)) → Polynomial L := fun a =>
    ∑ j : Fin (b + 1), Polynomial.C (c (j, a)) * Polynomial.X ^ j.1
  let P : MvPolynomial (Fin D₀) (RatFunc L) :=
    ∑ a : Fin D₀ → Fin (b + 1),
      MvPolynomial.C (algebraMap (Polynomial L) (RatFunc L) (coeffPoly a)) *
        ∏ i : Fin D₀, MvPolynomial.X i ^ (a i).1
  have hP_eval : MvPolynomial.aeval
      (fun i => (HahnSeries.ofPowerSeries ℤ L (f i) : LaurentSeries L)) P = 0 := by
    have h1 : HahnSeries.ofPowerSeries ℤ L
        (∑ ja : Fin (b + 1) × (Fin D₀ → Fin (b + 1)),
          c ja • (PowerSeries.X ^ ja.1.1 * ∏ i, f i ^ (ja.2 i).1)) = 0 := by
      rw [hc, map_zero]
    rw [← h1]
    simp only [P, coeffPoly, map_sum, map_mul, map_pow, map_prod,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, algebraMap_ratFunc_polynomial_eq]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.smul_eq_C_mul]
    simp only [Polynomial.coe_C, Polynomial.coe_X, map_mul, map_pow, map_prod]
    ring
  have hP_zero : P = 0 := hf (by simpa using hP_eval)
  have hcoeffPoly_zero : ∀ a : Fin D₀ → Fin (b + 1), coeffPoly a = 0 := by
    intro a
    let exp : Fin D₀ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).1)
    have hcoeff : P.coeff exp = 0 := by rw [hP_zero]; simp
    have hprod_eq : ∀ a' : Fin D₀ → Fin (b + 1),
        (∏ i : Fin D₀, (MvPolynomial.X i : MvPolynomial (Fin D₀) (RatFunc L)) ^ (a' i).1) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (a' i).1)) 1 := by
      intro a'
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp)]
      rfl
    have heval_coeff : P.coeff exp =
        algebraMap (Polynomial L) (RatFunc L) (coeffPoly a) := by
      simp only [P, hprod_eq, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single a]
      · simp [exp]
      · intro a' _ hne
        refine ite_eq_right fun heq => hne ?_
        funext i
        apply Fin.ext
        have := congr_arg (fun d : Fin D₀ →₀ ℕ => d i) heq
        simpa [exp] using this
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [heval_coeff] at hcoeff
    exact (IsFractionRing.injective (Polynomial L) (RatFunc L)) (by simpa using hcoeff)
  intro ⟨j, a⟩
  have h := congr_arg (Polynomial.lcoeff L j.1) (hcoeffPoly_zero a)
  simp only [coeffPoly, map_sum, map_zero, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_mul_X_pow] at h
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro j' _ hne
    exact ite_eq_right (fun heq => hne (Fin.ext heq.symm))
  · intro hm; exact absurd (Finset.mem_univ j) hm

/-- X1a (`sec:transfer`, first paragraph). If `f_1..f_{D₀} ∈ L⟦t⟧` are algebraically independent
over `L(t)` (in `L((t))`), then for every `b` some finite truncation of the coefficient matrix of
the monomials `t^j f^a` has full column rank (a nonzero maximal minor). -/
theorem exists_rank_monomialCoeffMatrix {L : Type*} [Field L] {D₀ : ℕ}
    (f : Fin D₀ → PowerSeries L)
    (hf : AlgebraicIndependent (RatFunc L) (fun i => (HahnSeries.ofPowerSeries ℤ L (f i) : LaurentSeries L)))
    (b : ℕ) : ∃ R : ℕ, (monomialCoeffMatrix f b R).rank = (b + 1) * (b + 1) ^ D₀ := by
  let ι := Fin (b + 1) × (Fin D₀ → Fin (b + 1))
  have hcard : Fintype.card ι = (b + 1) * (b + 1) ^ D₀ := by
    simp [ι, Fintype.card_prod]
  have hli := linearIndependent_monomials f hf b
  let kerR (R : ℕ) : Submodule L (ι → L) :=
    LinearMap.ker (monomialCoeffMatrix f b R).mulVecLin
  have hanti : ∀ R₁ R₂ : ℕ, R₁ ≤ R₂ → kerR R₂ ≤ kerR R₁ := by
    intro R₁ R₂ hle c hc
    ext r
    have := congr_fun hc ⟨r.1, lt_of_lt_of_le r.2 hle⟩
    simpa [monomialCoeffMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  have hne : Set.Nonempty (Set.range fun R => Module.finrank L (kerR R)) :=
    ⟨Module.finrank L (kerR 0), 0, rfl⟩
  obtain ⟨R₀, hR₀⟩ := Nat.sInf_mem hne
  dsimp at hR₀
  have hker_bot : kerR R₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hmem_all : ∀ R : ℕ, c ∈ kerR R := by
      intro R
      rcases le_total R R₀ with hle | hge
      · exact hanti R R₀ hle hc
      · have hle_sub : kerR R ≤ kerR R₀ := hanti R₀ R hge
        have hmin : Module.finrank L (kerR R₀) ≤ Module.finrank L (kerR R) := by
          rw [hR₀]
          exact Nat.sInf_le ⟨R, rfl⟩
        have heq : kerR R = kerR R₀ :=
          Submodule.eq_of_le_of_finrank_le hle_sub hmin
        rw [heq]; exact hc
    have hsum_zero : ∑ ja : ι,
        c ja • (PowerSeries.X ^ ja.1.1 * ∏ i, f i ^ (ja.2 i).1) = 0 := by
      ext r
      have hr := congr_fun (hmem_all (r + 1)) ⟨r, Nat.lt_succ_self r⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, monomialCoeffMatrix,
        Pi.zero_apply] at hr
      rw [map_sum, map_zero]
      rw [← hr]
      refine Finset.sum_congr rfl fun ja _ => ?_
      rw [PowerSeries.coeff_smul, smul_eq_mul, mul_comm]
    have hc_zero := Fintype.linearIndependent_iff.mp hli c hsum_zero
    funext ja; exact hc_zero ja
  refine ⟨R₀, ?_⟩
  rw [← hcard, Matrix.rank]
  have h := LinearMap.finrank_range_add_finrank_ker (monomialCoeffMatrix f b R₀).mulVecLin
  have hker0 : Module.finrank L (LinearMap.ker (monomialCoeffMatrix f b R₀).mulVecLin) = 0 := by
    change Module.finrank L (kerR R₀) = 0
    rw [hker_bot, finrank_bot]
  rw [hker0, add_zero, Module.finrank_pi] at h
  exact h

/-- X1b (converse, used after specialization). If for every `b` some truncation of the coefficient
matrix has full column rank, then the `f_i` are algebraically independent over `L(t)`. -/
theorem algebraicIndependent_of_rank {L : Type*} [Field L] {D₀ : ℕ} (f : Fin D₀ → PowerSeries L)
    (h : ∀ b, ∃ R, (monomialCoeffMatrix f b R).rank = (b + 1) * (b + 1) ^ D₀) :
    AlgebraicIndependent (RatFunc L) (fun i => (HahnSeries.ofPowerSeries ℤ L (f i) : LaurentSeries L)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  -- Clear denominators of `P` in `Polynomial L`.
  have hdenom : ∀ a ∈ P.support, ∃ (n : Polynomial L) (d : nonZeroDivisors (Polynomial L)),
      P.coeff a = IsLocalization.mk' (RatFunc L) n d := by
    intro a _
    obtain ⟨⟨n, d⟩, hnd⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) (P.coeff a)
    exact ⟨n, d, hnd.symm⟩
  choose num den hnd using hdenom
  let D : Polynomial L := ∏ a ∈ P.support.attach, (den a.1 a.2).1
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ =>
      mem_nonZeroDivisors_iff_ne_zero.mp (den a.1 a.2).2
  have hclear : ∀ a ∈ P.support, ∃ q : Polynomial L,
      algebraMap (Polynomial L) (RatFunc L) q =
        algebraMap (Polynomial L) (RatFunc L) D * P.coeff a := by
    intro a ha
    let rest : Polynomial L :=
      ∏ a' ∈ (P.support.attach.erase ⟨a, ha⟩), (den a'.1 a'.2).1
    refine ⟨rest * num a ha, ?_⟩
    have hD_split : D = (den a ha).1 * rest :=
      (Finset.mul_prod_erase P.support.attach (fun a' => (den a'.1 a'.2).1)
        (Finset.mem_attach _ ⟨a, ha⟩)).symm
    rw [hD_split, hnd a ha, map_mul, map_mul, mul_comm (algebraMap _ _ (den a ha).1),
      mul_assoc, IsLocalization.mk'_spec']
  choose qcoeff hqcoeff using hclear
  let Q : MvPolynomial (Fin D₀) (Polynomial L) :=
    ∑ a ∈ P.support.attach, MvPolynomial.monomial a.1 (qcoeff a.1 a.2)
  have hQ_eq : MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L)) Q =
      MvPolynomial.C (algebraMap (Polynomial L) (RatFunc L) D) * P := by
    ext a
    by_cases ha : a ∈ P.support
    · simp only [Q, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul]
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp [hqcoeff a ha]
      · intro a' _ hne
        exact ite_eq_right (fun heq => hne (Subtype.ext heq))
      · intro hm; exact absurd (Finset.mem_attach _ ⟨a, ha⟩) hm
    · simp only [Q, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul]
      have h0 : P.coeff a = 0 := by simpa [MvPolynomial.mem_support_iff] using ha
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun a' _ => ?_
      split_ifs with heq
      · exact absurd (heq ▸ a'.2) ha
      · rfl
  have hQ_eval_laurent : HahnSeries.ofPowerSeries ℤ L (MvPolynomial.aeval f Q) = 0 := by
    have h1 : MvPolynomial.aeval
        (fun i => (HahnSeries.ofPowerSeries ℤ L (f i) : LaurentSeries L))
        (MvPolynomial.map (algebraMap (Polynomial L) (RatFunc L)) Q) = 0 := by
      rw [hQ_eq, map_mul, hP, mul_zero]
    rw [← h1]
    simp only [Q, map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
      algebraMap_ratFunc_polynomial_eq, map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [map_finsuppProd (HahnSeries.ofPowerSeries ℤ L)]
    exact Finsupp.prod_congr fun _ _ => map_pow (HahnSeries.ofPowerSeries ℤ L) _ _
  have hQ_eval_ps : MvPolynomial.aeval f Q = 0 :=
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := L)) (by rw [map_zero]; exact hQ_eval_laurent)
  -- Pick `b` bounding all exponents of `Q` and all degrees of `qcoeff`.
  let b : ℕ := P.support.attach.sup fun a =>
    max ((qcoeff a.1 a.2).natDegree) (Finset.univ.sup fun i => a.1 i)
  obtain ⟨R, hrank⟩ := h b
  let ι := Fin (b + 1) × (Fin D₀ → Fin (b + 1))
  have hcard : Fintype.card ι = (b + 1) * (b + 1) ^ D₀ := by
    simp [ι, Fintype.card_prod]
  have hinj : Function.Injective (monomialCoeffMatrix f b R).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hdim := LinearMap.finrank_range_add_finrank_ker (monomialCoeffMatrix f b R).mulVecLin
    rw [Module.finrank_pi, hcard] at hdim
    change (monomialCoeffMatrix f b R).rank + _ = _ at hdim
    omega
  -- Write `MvPolynomial.aeval f Q` as a linear combination of `t^j ∏ f_i^{a_i}` (`j, a_i ≤ b`).
  let cv : ι → L := fun ja =>
    (Q.coeff (Finsupp.equivFunOnFinite.symm (fun i => (ja.2 i).1))).coeff ja.1.1
  have hsum_eq : ∑ ja : ι, cv ja • (PowerSeries.X ^ ja.1.1 * ∏ i, f i ^ (ja.2 i).1) =
      MvPolynomial.aeval f Q := by
    rw [Fintype.sum_prod_type_right]
    have hQ_sum : MvPolynomial.aeval f Q =
        ∑ a ∈ P.support.attach,
          (qcoeff a.1 a.2 : PowerSeries L) *
            a.1.prod (fun i k => f i ^ k) := by
      simp [Q, map_sum, MvPolynomial.aeval_monomial]
      rfl
    rw [hQ_sum]
    have hcoe_poly : ∀ q : Polynomial L, q.natDegree ≤ b →
        (q : PowerSeries L) =
          ∑ j : Fin (b + 1), PowerSeries.C (q.coeff j.1) * PowerSeries.X ^ j.1 := by
      intro q hdeg
      ext n
      rw [Polynomial.coeff_coe, map_sum]
      simp_rw [PowerSeries.coeff_C_mul_X_pow]
      by_cases hn : n ≤ b
      · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
        · simp
        · intro j _ hne; exact ite_eq_right (fun heq => hne (Fin.ext heq.symm))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        exact ite_eq_right (by omega)
    let toFin (a : Fin D₀ →₀ ℕ) (ha : ∀ i, a i ≤ b) : Fin D₀ → Fin (b + 1) :=
      fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩
    have hQ_coeff : ∀ a : Fin D₀ → Fin (b + 1),
        Q.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a i).1)) =
        if h : Finsupp.equivFunOnFinite.symm (fun i => (a i).1) ∈ P.support
        then qcoeff _ h else 0 := by
      intro a
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      split_ifs with ha
      · rw [Finset.sum_eq_single ⟨_, ha⟩]
        · simp
        · intro a' _ hne; exact ite_eq_right (fun heq => hne (Subtype.ext heq))
        · intro hm; exact absurd (Finset.mem_attach _ ⟨_, ha⟩) hm
      · refine Finset.sum_eq_zero fun a' _ => ?_
        split_ifs with heq
        · exact absurd (heq ▸ a'.2) ha
        · rfl
    let toFin' (a : {x // x ∈ P.support}) : Fin D₀ → Fin (b + 1) :=
      fun i => ⟨a.1 i, Nat.lt_succ_of_le
        (le_trans (Finset.le_sup (f := fun i => a.1 i) (Finset.mem_univ i))
          (le_trans (le_max_right _ _)
            (Finset.le_sup (f := fun a => max ((qcoeff a.1 a.2).natDegree)
              (Finset.univ.sup fun i => a.1 i)) (Finset.mem_attach _ a))))⟩
    have hfinset : Finset.sum (Finset.univ : Finset (Fin D₀ → Fin (b + 1)))
        (fun a => ∑ j : Fin (b + 1), cv (j, a) • (PowerSeries.X ^ j.1 * ∏ i, f i ^ (a i).1)) =
      Finset.sum (P.support.attach.image toFin')
        (fun a => ∑ j : Fin (b + 1), cv (j, a) • (PowerSeries.X ^ j.1 * ∏ i, f i ^ (a i).1)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ hnot
      have hnot_supp : Finsupp.equivFunOnFinite.symm (fun i => (a i).1) ∉ P.support := by
        intro hmem
        apply hnot
        refine Finset.mem_image.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, ?_⟩
        funext i; apply Fin.ext; rfl
      have h0 : ∀ j : Fin (b + 1), cv (j, a) = 0 := fun j => by
        simp [cv, hQ_coeff, hnot_supp]
      simp [h0]
    rw [hfinset]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hdeg : (qcoeff a.1 a.2).natDegree ≤ b :=
        le_trans (le_max_left _ _)
          (Finset.le_sup (f := fun a => max ((qcoeff a.1 a.2).natDegree)
            (Finset.univ.sup fun i => a.1 i)) (Finset.mem_attach _ a))
      rw [hcoe_poly _ hdeg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq_supp : Finsupp.equivFunOnFinite.symm (fun i => (toFin' a i).1) = a.1 := by
        ext i; rfl
      rw [PowerSeries.smul_eq_C_mul]
      simp only [cv, hQ_coeff, heq_supp, dif_pos a.2, toFin']
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
      ring
    · intro a₁ _ a₂ _ heq
      apply Subtype.ext; ext i
      exact congr_arg (fun g : Fin D₀ → Fin (b + 1) => (g i).1) heq
  have hmul : (monomialCoeffMatrix f b R).mulVecLin cv = 0 := by
    ext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, monomialCoeffMatrix,
      Pi.zero_apply]
    have hr := congr_arg (PowerSeries.coeff r.1) (hsum_eq.trans hQ_eval_ps)
    rw [map_sum, map_zero] at hr
    rw [← hr]
    refine Finset.sum_congr rfl fun ja _ => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, mul_comm]
  have hcv_zero : cv = 0 := hinj (by simpa using hmul)
  have hD_alg_ne : algebraMap (Polynomial L) (RatFunc L) D ≠ 0 := by
    intro h0
    exact hD_ne ((IsFractionRing.injective (Polynomial L) (RatFunc L)) (by simpa using h0))
  have hQ_zero : Q = 0 := by
    ext a j
    by_cases ha : a ∈ P.support
    · have hbound : ∀ i, a i ≤ b := fun i =>
        le_trans (Finset.le_sup (f := fun i => a i) (Finset.mem_univ i))
          (le_trans (le_max_right _ _)
            (Finset.le_sup (f := fun a => max ((qcoeff a.1 a.2).natDegree)
              (Finset.univ.sup fun i => a.1 i)) (Finset.mem_attach _ ⟨a, ha⟩)))
      have hdeg : (qcoeff a ha).natDegree ≤ b :=
        le_trans (le_max_left _ _)
          (Finset.le_sup (f := fun a => max ((qcoeff a.1 a.2).natDegree)
            (Finset.univ.sup fun i => a.1 i)) (Finset.mem_attach _ ⟨a, ha⟩))
      by_cases hj : j ≤ b
      · let ja : ι := (⟨j, Nat.lt_succ_of_le hj⟩, fun i => ⟨a i, Nat.lt_succ_of_le (hbound i)⟩)
        have hja := congr_fun hcv_zero ja
        simpa [cv, ja] using hja
      · have hQ_a : Q.coeff a = qcoeff a ha := by
          simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single ⟨a, ha⟩]
          · simp
          · intro a' _ hne; exact ite_eq_right (fun heq => hne (Subtype.ext heq))
          · intro hm; exact absurd (Finset.mem_attach _ ⟨a, ha⟩) hm
        rw [hQ_a, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · have hQ_a : Q.coeff a = 0 := by
        simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun a' _ => ?_
        split_ifs with heq
        · exact absurd (heq ▸ a'.2) ha
        · rfl
      rw [hQ_a]; simp
  have hP_mul : MvPolynomial.C (algebraMap (Polynomial L) (RatFunc L) D) * P = 0 := by
    rw [← hQ_eq, hQ_zero, map_zero]
  exact (mul_eq_zero.mp hP_mul).resolve_left (by simpa using hD_alg_ne)

section X3Truncation

open scoped TensorProduct
open MvPowerSeries MvPolynomial

variable {σ : Type*} [Finite σ] {R : Type*} [CommRing R]

/-- Kernel of the total-degree truncation map modulo variable ideal powers. -/
private lemma ker_truncTotalAlgHom_eq (k : ℕ) :
    RingHom.ker (MvPowerSeries.truncTotalAlgHom σ R k).toRingHom =
      (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ k := by
  ext f
  rw [RingHom.mem_ker]
  change (Ideal.Quotient.mk (MvPolynomial.idealOfVars σ R ^ k))
      (MvPowerSeries.truncTotal k f) = 0 ↔ f ∈ _
  rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order]
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order
    intro d hd
    have h0 := h d hd
    rwa [MvPowerSeries.coeff_truncTotal_eq_ite, if_pos hd] at h0
  · intro h d hd
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, if_pos hd]
    exact MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hd).trans_le h)

/-- The truncation map is surjective. -/
private lemma truncTotalAlgHom_surjective (k : ℕ) :
    Function.Surjective (MvPowerSeries.truncTotalAlgHom σ R k) := by
  intro y
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := MvPolynomial.idealOfVars σ R ^ k) y
  refine ⟨MvPolynomial.toMvPowerSeries q, ?_⟩
  have h := (MvPowerSeries.truncTotalAlgHom σ R k).commutes q
  change (MvPowerSeries.truncTotalAlgHom σ R k)
      (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R) q) =
    algebraMap (MvPolynomial σ R) (MvPolynomial σ R ⧸ MvPolynomial.idealOfVars σ R ^ k) q
  exact h

/-- Equivalence between the power-series quotient by variable ideal powers and the
truncated polynomial quotient. -/
private noncomputable def truncQuotEquiv (k : ℕ) :
    (MvPowerSeries σ R ⧸ (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ k)
      ≃+* (MvPolynomial σ R ⧸ MvPolynomial.idealOfVars σ R ^ k) := by
  classical
  let I : Ideal (MvPowerSeries σ R) :=
    (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ k
  let φ : MvPowerSeries σ R ⧸ I →+* (MvPolynomial σ R ⧸ MvPolynomial.idealOfVars σ R ^ k) :=
    Ideal.Quotient.lift I (MvPowerSeries.truncTotalAlgHom σ R k).toRingHom (by
      intro a ha
      have ha' : a ∈ RingHom.ker (MvPowerSeries.truncTotalAlgHom σ R k).toRingHom := by
        rwa [ker_truncTotalAlgHom_eq]
      exact ha')
  have hφmk : ∀ f, φ (Ideal.Quotient.mk I f) = (MvPowerSeries.truncTotalAlgHom σ R k) f := by
    intro f
    exact Ideal.Quotient.lift_mk (a := f) I _ _
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    rw [Ideal.Quotient.eq]
    have hzero : (MvPowerSeries.truncTotalAlgHom σ R k) (a - b) = 0 := by
      rw [map_sub]
      have hxy' : φ (Ideal.Quotient.mk I a) = φ (Ideal.Quotient.mk I b) := hxy
      rw [hφmk, hφmk] at hxy'
      exact sub_eq_zero.mpr hxy'
    have hmem : a - b ∈ RingHom.ker (MvPowerSeries.truncTotalAlgHom σ R k).toRingHom :=
      RingHom.mem_ker.mpr hzero
    have hmemI : a - b ∈ I := by
      rwa [ker_truncTotalAlgHom_eq] at hmem
    exact hmemI
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨f, rfl⟩ := truncTotalAlgHom_surjective (σ := σ) (R := R) k y
    exact ⟨Ideal.Quotient.mk I f, by rw [hφmk]⟩
  exact RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Induced map between truncated polynomial quotients from a coefficient ring map. -/
private noncomputable def polyQuotMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) :
    (MvPolynomial σ R ⧸ MvPolynomial.idealOfVars σ R ^ k) →+*
      (MvPolynomial σ S ⧸ MvPolynomial.idealOfVars σ S ^ k) :=
  Ideal.quotientMap (MvPolynomial.idealOfVars σ S ^ k) (MvPolynomial.map φ)
    (MvPolynomial.pow_idealOfVars_le_comap_map φ k)

private lemma polyQuotMap_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) (q : MvPolynomial σ R) :
    polyQuotMap φ k (Ideal.Quotient.mk (MvPolynomial.idealOfVars σ R ^ k) q) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars σ S ^ k) (MvPolynomial.map φ q) := by
  exact Ideal.quotientMap_mk (x := q)

private lemma truncQuotEquiv_natural_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) (f : MvPowerSeries σ R) :
    truncQuotEquiv (σ := σ) (R := S) k
        (Ideal.Quotient.mk _ (MvPowerSeries.map φ f)) =
      polyQuotMap φ k
        (truncQuotEquiv (σ := σ) (R := R) k (Ideal.Quotient.mk _ f)) := by
  classical
  change (MvPowerSeries.truncTotalAlgHom σ S k) (MvPowerSeries.map φ f) =
    polyQuotMap φ k ((MvPowerSeries.truncTotalAlgHom σ R k) f)
  have hleft : (MvPowerSeries.truncTotalAlgHom σ S k) (MvPowerSeries.map φ f) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars σ S ^ k)
        (MvPowerSeries.truncTotal k (MvPowerSeries.map φ f)) := rfl
  rw [hleft]
  change Ideal.Quotient.mk (MvPolynomial.idealOfVars σ S ^ k)
        (MvPowerSeries.truncTotal k (MvPowerSeries.map φ f)) =
      polyQuotMap φ k (Ideal.Quotient.mk (MvPolynomial.idealOfVars σ R ^ k)
        (MvPowerSeries.truncTotal k f))
  rw [polyQuotMap_mk]
  apply Ideal.Quotient.eq.mpr
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  intro x hx
  rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal_eq_ite, if_pos hx,
    MvPolynomial.coeff_map, MvPowerSeries.coeff_map, MvPowerSeries.coeff_truncTotal_eq_ite,
    if_pos hx, sub_self]

/-- The coefficient map sends variable ideal powers into variable ideal powers. -/
private lemma psMap_variable_pow_le {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) :
    (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ k ≤
      Ideal.comap (MvPowerSeries.map φ)
        ((Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ S))) ^ k) := by
  have hX : (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ≤
      Ideal.comap (MvPowerSeries.map φ)
        (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ S))) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.mpr ?_
    rw [MvPowerSeries.map_X]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hmap : Ideal.map (MvPowerSeries.map φ)
      (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ≤
      Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ S)) :=
    Ideal.map_le_iff_le_comap.mpr hX
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact pow_le_pow_left₀ bot_le hmap k

/-- Induced map between power-series quotients from a coefficient ring map. -/
private noncomputable def psQuotMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) :
    (MvPowerSeries σ R ⧸ (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ k)
      →+* (MvPowerSeries σ S ⧸
        (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ S))) ^ k) :=
  Ideal.quotientMap _ (MvPowerSeries.map φ) (psMap_variable_pow_le φ k)

private lemma psQuotMap_mk {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) (f : MvPowerSeries σ R) :
    psQuotMap φ k (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (MvPowerSeries.map φ f) := by
  exact Ideal.quotientMap_mk (x := f)

private lemma truncQuotEquiv_natural {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) :
    (truncQuotEquiv (σ := σ) (R := S) k).toRingHom.comp (psQuotMap φ k) =
      (polyQuotMap φ k).comp (truncQuotEquiv (σ := σ) (R := R) k).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I :=
    (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ k) x
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
  rw [psQuotMap_mk]
  exact truncQuotEquiv_natural_mk φ k f

private lemma map_idealOfVars_eq {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    {σ : Type*} :
    Ideal.map (MvPolynomial.map (algebraMap K K')) (MvPolynomial.idealOfVars σ K) =
      MvPolynomial.idealOfVars σ K' := by
  rw [MvPolynomial.idealOfVars, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, rfl⟩ := hq
    refine ⟨i, ?_⟩
    simp [MvPolynomial.map_X]
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, ⟨i, rfl⟩, by simp [MvPolynomial.map_X]⟩

private noncomputable def polyTensorEquiv {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {σ : Type*} :
    TensorProduct K (MvPolynomial σ K) K' ≃+* MvPolynomial σ K' :=
  (Algebra.TensorProduct.comm K (MvPolynomial σ K) K').toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv K K' (σ := σ)).toRingEquiv

private lemma polyTensorEquiv_tmul_one {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {σ : Type*} (p : MvPolynomial σ K) :
    polyTensorEquiv (K := K) (K' := K') (σ := σ) (p ⊗ₜ[K] (1 : K')) =
      MvPolynomial.map (algebraMap K K') p := by
  change (MvPolynomial.algebraTensorAlgEquiv K K')
    ((Algebra.TensorProduct.comm K (MvPolynomial σ K) K') (p ⊗ₜ[K] (1 : K'))) = _
  rw [Algebra.TensorProduct.comm_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

private lemma polyTensorEquiv_image {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {σ : Type*} (k : ℕ) :
    Ideal.map (polyTensorEquiv (K := K) (K' := K') (σ := σ) :
      TensorProduct K (MvPolynomial σ K) K' →+* MvPolynomial σ K')
      (Ideal.map (algebraMap (MvPolynomial σ K)
        (TensorProduct K (MvPolynomial σ K) K'))
          (MvPolynomial.idealOfVars σ K ^ k)) =
      MvPolynomial.idealOfVars σ K' ^ k := by
  have hcomp : (polyTensorEquiv (K := K) (K' := K') (σ := σ) :
      TensorProduct K (MvPolynomial σ K) K' →+* MvPolynomial σ K').comp
      (algebraMap (MvPolynomial σ K) (TensorProduct K (MvPolynomial σ K) K')) =
      MvPolynomial.map (algebraMap K K') := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply]
    change polyTensorEquiv (K := K) (K' := K') (σ := σ) (p ⊗ₜ[K] (1 : K')) = _
    exact polyTensorEquiv_tmul_one p
  rw [Ideal.map_map, hcomp, Ideal.map_pow, map_idealOfVars_eq]

/-- Base change identifies the truncated polynomial quotient over `K'` with the tensor product of
the quotient over `K` with `K'`. -/
private noncomputable def polyQuotTensorEquiv {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {σ : Type*} (k : ℕ) :
    TensorProduct K (MvPolynomial σ K ⧸ MvPolynomial.idealOfVars σ K ^ k) K' ≃+*
      (MvPolynomial σ K' ⧸ MvPolynomial.idealOfVars σ K' ^ k) := by
  classical
  let e0 := (Algebra.TensorProduct.quotientTensorEquiv (R := K) (S := K) (T := K')
    (A := MvPolynomial σ K) (MvPolynomial.idealOfVars σ K ^ k)).toRingEquiv
  let e2 := Ideal.quotientEquiv _ _ (polyTensorEquiv (K := K) (K' := K') (σ := σ))
    (polyTensorEquiv_image (K := K) (K' := K') (σ := σ) k).symm
  exact e0.trans e2

private lemma polyQuotTensorEquiv_mk_tmul_one {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {σ : Type*} (k : ℕ) (p : MvPolynomial σ K) :
    polyQuotTensorEquiv (K := K) (K' := K') (σ := σ) k
        (Ideal.Quotient.mk _ p ⊗ₜ[K] (1 : K')) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K K') p) := by
  classical
  change (Ideal.quotientEquiv _ _
      (polyTensorEquiv (K := K) (K' := K') (σ := σ))
      (polyTensorEquiv_image (K := K) (K' := K') (σ := σ) k).symm)
    ((Algebra.TensorProduct.quotientTensorEquiv (R := K) (S := K) (T := K')
      (A := MvPolynomial σ K) (MvPolynomial.idealOfVars σ K ^ k))
      (Ideal.Quotient.mk _ p ⊗ₜ[K] (1 : K'))) = _
  rw [Algebra.TensorProduct.quotientTensorEquiv_apply_tmul]
  rw [Ideal.quotientEquiv_mk]
  rw [polyTensorEquiv_tmul_one]

private lemma polyQuotMap_eq_tensor {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {σ : Type*} [Finite σ] (k : ℕ) :
    polyQuotMap (algebraMap K K') (σ := σ) k =
      (polyQuotTensorEquiv (K := K) (K' := K') (σ := σ) k).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom (R := K)
          (A := MvPolynomial σ K ⧸ MvPolynomial.idealOfVars σ K ^ k) (B := K')) := by
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I :=
    MvPolynomial.idealOfVars σ K ^ k) x
  rw [RingHom.comp_apply, polyQuotMap_mk]
  rw [Algebra.TensorProduct.includeLeftRingHom_apply]
  exact (polyQuotTensorEquiv_mk_tmul_one (K := K) (K' := K') (σ := σ) k p).symm

private lemma polyQuotMap_flat {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    {σ : Type*} [Finite σ] (k : ℕ) :
    letI : Algebra (MvPolynomial σ K ⧸ MvPolynomial.idealOfVars σ K ^ k)
      (MvPolynomial σ K' ⧸ MvPolynomial.idealOfVars σ K' ^ k) :=
      (polyQuotMap (algebraMap K K') (σ := σ) k).toAlgebra
    Module.Flat (MvPolynomial σ K ⧸ MvPolynomial.idealOfVars σ K ^ k)
      (MvPolynomial σ K' ⧸ MvPolynomial.idealOfVars σ K' ^ k) := by
  classical
  let P := MvPolynomial σ K ⧸ MvPolynomial.idealOfVars σ K ^ k
  let P' := MvPolynomial σ K' ⧸ MvPolynomial.idealOfVars σ K' ^ k
  let θ : TensorProduct K P K' ≃+* P' := polyQuotTensorEquiv (K := K) (K' := K') (σ := σ) k
  let algPP' : Algebra P P' := (polyQuotMap (algebraMap K K') (σ := σ) k).toAlgebra
  letI : Algebra P P' := algPP'
  let algPT : Algebra P (TensorProduct K P K') :=
    Algebra.TensorProduct.leftAlgebra (R := K) (S := P) (A := P) (B := K')
  letI : Algebra P (TensorProduct K P K') := algPT
  have hθ_include : ∀ r : P,
      θ (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := P) (B := K') r) =
        polyQuotMap (algebraMap K K') (σ := σ) k r := by
    intro r
    have h := congrArg (fun f : P →+* P' => f r)
      (polyQuotMap_eq_tensor (K := K) (K' := K') (σ := σ) k)
    exact h.symm
  have hinclude_apply : ∀ r : P,
      algPT.algebraMap r =
        Algebra.TensorProduct.includeLeftRingHom (R := K) (A := P) (B := K') r := by
    intro r
    change (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := P) (B := K') ∘
      algebraMap P P) r = _
    simp [Algebra.algebraMap_self]
  have hθ_smul : ∀ (r : P) (x : TensorProduct K P K'),
      θ (r • x) = polyQuotMap (algebraMap K K') (σ := σ) k r * θ x := by
    intro r x
    rw [algPT.smul_def', hinclude_apply r, map_mul, hθ_include]
  have hscalar : ∀ (r : P) (x : P'), r • x =
      polyQuotMap (algebraMap K K') (σ := σ) k r * x := by
    intro r x
    rw [algPP'.smul_def']
    congr 1
  let eLin : P' ≃ₗ[P] TensorProduct K P K' :=
  { toFun := θ.symm
    invFun := θ
    left_inv := fun x => θ.apply_symm_apply x
    right_inv := fun x => θ.symm_apply_apply x
    map_add' := fun x y => by
      apply θ.injective
      simp only [θ.apply_symm_apply, map_add]
    map_smul' := fun r x => by
      apply θ.injective
      rw [θ.apply_symm_apply, hθ_smul, θ.apply_symm_apply]
      exact (hscalar r x) }
  have hbase : Module.Flat P (TensorProduct K P K') :=
    Module.Flat.baseChange K P K'
  exact Module.Flat.of_linearEquiv eLin

private lemma psQuotMap_flat {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    {σ : Type*} [Finite σ] (k : ℕ) :
    (psQuotMap (algebraMap K K') (σ := σ) k).Flat := by
  classical
  let eK : (MvPowerSeries σ K ⧸ (Ideal.span (Set.range (MvPowerSeries.X :
      σ → MvPowerSeries σ K))) ^ k) ≃+*
      (MvPolynomial σ K ⧸ MvPolynomial.idealOfVars σ K ^ k) :=
    truncQuotEquiv (σ := σ) (R := K) k
  let eK' : (MvPowerSeries σ K' ⧸ (Ideal.span (Set.range (MvPowerSeries.X :
      σ → MvPowerSeries σ K'))) ^ k) ≃+*
      (MvPolynomial σ K' ⧸ MvPolynomial.idealOfVars σ K' ^ k) :=
    truncQuotEquiv (σ := σ) (R := K') k
  have hnat := truncQuotEquiv_natural (algebraMap K K') (σ := σ) k
  have hpoly : (polyQuotMap (algebraMap K K') (σ := σ) k).Flat :=
    polyQuotMap_flat (K := K) (K' := K') (σ := σ) k
  have hps_eq : psQuotMap (algebraMap K K') (σ := σ) k =
      eK'.symm.toRingHom.comp
        ((polyQuotMap (algebraMap K K') (σ := σ) k).comp eK.toRingHom) := by
    apply RingHom.ext
    intro x
    change psQuotMap (algebraMap K K') (σ := σ) k x =
      eK'.symm (polyQuotMap (algebraMap K K') (σ := σ) k (eK x))
    have hx := RingHom.congr_fun hnat x
    change eK' (psQuotMap (algebraMap K K') (σ := σ) k x) =
      polyQuotMap (algebraMap K K') (σ := σ) k (eK x) at hx
    rw [← hx, eK'.symm_apply_apply]
  rw [hps_eq]
  have h1 : ((polyQuotMap (algebraMap K K') (σ := σ) k).comp eK.toRingHom).Flat :=
    RingHom.Flat.comp (RingHom.Flat.of_bijective eK.bijective) hpoly
  exact RingHom.Flat.comp h1 (RingHom.Flat.of_bijective eK'.symm.bijective)


end X3Truncation

section X3Dimension

open scoped TensorProduct

/-- The coefficient map sends powers of the variable ideal onto powers of the variable ideal. -/
private lemma map_span_range_X_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {σ : Type*} [Finite σ] (k : ℕ) :
    ((Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R))) ^ k).map
        (MvPowerSeries.map φ) =
      (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ S))) ^ k := by
  rw [Ideal.map_pow]
  congr 1
  rw [Ideal.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨g, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by rw [MvPowerSeries.map_X]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPowerSeries.X i, ⟨i, rfl⟩, by rw [MvPowerSeries.map_X]⟩

private lemma flat_mvPowerSeries_map_aux {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {σ : Type*} [Finite σ] :
    letI : Algebra (MvPowerSeries σ K) (MvPowerSeries σ K') :=
      (MvPowerSeries.map (algebraMap K K')).toAlgebra
    Module.Flat (MvPowerSeries σ K) (MvPowerSeries σ K') := by
  classical
  let A := MvPowerSeries σ K
  let B := MvPowerSeries σ K'
  let f : A →+* B := MvPowerSeries.map (algebraMap K K')
  letI : Algebra A B := f.toAlgebra
  let I : Ideal A := IsLocalRing.maximalIdeal A
  have hI : I = Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ K)) :=
    MvPowerSeries.maximalIdeal_eq_span_range_X
  have hmap_alg : algebraMap A B = f := RingHom.algebraMap_toAlgebra f
  have hIS : I.map (algebraMap A B) ≤ (⊥ : Ideal B).jacobson := by
    rw [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal, hI, hmap_alg]
    change (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ K))).map
      (MvPowerSeries.map (algebraMap K K')) ≤ IsLocalRing.maximalIdeal B
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X (k := K')]
    have hspan := map_span_range_X_pow (algebraMap K K') (σ := σ) 1
    simpa only [pow_one] using hspan.le
  refine Module.Flat.of_forall_flat_quotient_pow (R := A) (S := B) (M := B) (I := I) hIS ?_
  intro k
  let J : Ideal B := (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ K'))) ^ k
  have hps : (psQuotMap (algebraMap K K') (σ := σ) k).Flat :=
    psQuotMap_flat (K := K) (K' := K') (σ := σ) k
  have hR : (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ K))) ^ k = I ^ k := by
    rw [hI]
  let R := A ⧸ I ^ k
  let S := B ⧸ J
  have hmod : (I ^ k • (⊤ : Submodule A B)) = J.restrictScalars A := by
    rw [Ideal.smul_top_eq_map, hI, hmap_alg, map_span_range_X_pow]
  let e0 : (B ⧸ (I ^ k • (⊤ : Submodule A B))) ≃ₗ[A] (B ⧸ J.restrictScalars A) :=
    Submodule.quotEquivOfEq _ _ hmod
  let e1 : (B ⧸ J.restrictScalars A) ≃ₗ[A] (B ⧸ J) :=
    Submodule.Quotient.restrictScalarsEquiv A J
  let eA : (B ⧸ (I ^ k • (⊤ : Submodule A B))) ≃ₗ[A] S := e0.trans e1
  let eRI : (A ⧸ (Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ K))) ^ k) ≃+*
      R := Ideal.quotEquivOfEq hR
  let g : R →+* S :=
    (psQuotMap (algebraMap K K') (σ := σ) k).comp eRI.symm.toRingHom
  have hg_flat : g.Flat := by
    have h1 : (eRI.symm.toRingHom).Flat := RingHom.Flat.of_bijective eRI.symm.bijective
    exact RingHom.Flat.comp h1 hps
  letI : Algebra R S := g.toAlgebra
  have hflatR : Module.Flat R S := hg_flat
  haveI hst : IsScalarTower A R S := by
    refine IsScalarTower.of_algebraMap_eq' (R := A) (S := R) (A := S) ?_
    apply RingHom.ext
    intro a
    change algebraMap A S a = g (algebraMap A R a)
    rw [Ideal.Quotient.alg_map_eq (R₁ := A) (A := B) J]
    change Ideal.Quotient.mk J (algebraMap A B a) = g (algebraMap A R a)
    have hAR : algebraMap A R = Ideal.Quotient.mk (I ^ k) := Ideal.Quotient.algebraMap_eq _
    rw [hAR]
    change Ideal.Quotient.mk J (algebraMap A B a) = g (Ideal.Quotient.mk (I ^ k) a)
    simp only [g, RingHom.comp_apply]
    change Ideal.Quotient.mk J (algebraMap A B a) =
      psQuotMap (algebraMap K K') (σ := σ) k
        ((Ideal.quotEquivOfEq hR).symm (Ideal.Quotient.mk (I ^ k) a))
    rw [Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk, psQuotMap_mk]
    rfl
  let eR : (B ⧸ (I ^ k • (⊤ : Submodule A B))) ≃ₗ[R] S :=
    eA.extendScalarsOfSurjective (h := by
      change Function.Surjective (Ideal.Quotient.mk (I ^ k))
      exact Ideal.Quotient.mk_surjective)
  exact Module.Flat.of_linearEquiv eR


private theorem ringKrullDim_map_mvPowerSeries_aux {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {n : ℕ} (I : Ideal (MvPowerSeries (Fin n) K)) :
    ringKrullDim (MvPowerSeries (Fin n) K' ⧸
        I.map (MvPowerSeries.map (algebraMap K K'))) =
      ringKrullDim (MvPowerSeries (Fin n) K ⧸ I) := by
  classical
  let A := MvPowerSeries (Fin n) K
  let B := MvPowerSeries (Fin n) K'
  let f : A →+* B := MvPowerSeries.map (algebraMap K K')
  letI : Algebra A B := f.toAlgebra
  have hf_local_map : (IsLocalRing.maximalIdeal A).map f = IsLocalRing.maximalIdeal B := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X (k := K) (σ := Fin n),
      MvPowerSeries.maximalIdeal_eq_span_range_X (k := K') (σ := Fin n)]
    have hspan := map_span_range_X_pow (algebraMap K K') (σ := Fin n) 1
    simpa only [pow_one] using hspan
  have hmap_alg : algebraMap A B = f := RingHom.algebraMap_toAlgebra f
  by_cases hI : I = ⊤
  · subst hI
    have hmap : (⊤ : Ideal A).map f = ⊤ := Ideal.map_top f
    rw [hmap]
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · let A' := A ⧸ I
    let B' := B ⧸ I.map (algebraMap A B)
    haveI : Nontrivial A' := Ideal.Quotient.nontrivial_iff.mpr hI
    have hI_le : I ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hI
    have hJ_lt : I.map f ≠ ⊤ := by
      have hle : I.map f ≤ IsLocalRing.maximalIdeal B := by
        rw [← hf_local_map]; exact Ideal.map_mono hI_le
      exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hle
    have hJ_lt' : I.map (algebraMap A B) ≠ ⊤ := by rwa [hmap_alg]
    haveI : Nontrivial B' := Ideal.Quotient.nontrivial_iff.mpr hJ_lt'
    letI : IsLocalRing A' :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    letI : IsLocalRing B' :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (I.map (algebraMap A B)))
        Ideal.Quotient.mk_surjective
    -- Flatness of the quotient map.
    have hflatAB : Module.Flat A B := flat_mvPowerSeries_map_aux (K := K) (K' := K') (σ := Fin n)
    have hflat_tensor : Module.Flat A' ((A') ⊗[A] B) := Module.Flat.baseChange A A' B
    let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
    have hflatB' : Module.Flat A' B' := Module.Flat.of_linearEquiv e.toLinearEquiv
    haveI : Algebra.HasGoingDown A' B' := Algebra.HasGoingDown.of_flat (R := A') (S := B')
    have hAmax : (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk I) =
        IsLocalRing.maximalIdeal A' :=
      IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective
    have hBmax : (IsLocalRing.maximalIdeal B).map (Ideal.Quotient.mk (I.map (algebraMap A B))) =
        IsLocalRing.maximalIdeal B' :=
      IsLocalRing.map_maximalIdeal_of_surjective
        (Ideal.Quotient.mk (I.map (algebraMap A B))) Ideal.Quotient.mk_surjective
    have hcomp : (algebraMap A' B').comp (Ideal.Quotient.mk I) =
        (Ideal.Quotient.mk (I.map (algebraMap A B))).comp (algebraMap A B) := by
      apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
    have hmax : (IsLocalRing.maximalIdeal A').map (algebraMap A' B') =
        IsLocalRing.maximalIdeal B' := by
      calc (IsLocalRing.maximalIdeal A').map (algebraMap A' B')
          = ((IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk I)).map
              (algebraMap A' B') := by rw [hAmax]
        _ = (IsLocalRing.maximalIdeal A).map ((algebraMap A' B').comp
              (Ideal.Quotient.mk I)) := by rw [Ideal.map_map]
        _ = (IsLocalRing.maximalIdeal A).map
              ((Ideal.Quotient.mk (I.map (algebraMap A B))).comp (algebraMap A B)) := by
              rw [hcomp]
        _ = ((IsLocalRing.maximalIdeal A).map (algebraMap A B)).map
              (Ideal.Quotient.mk (I.map (algebraMap A B))) := by rw [Ideal.map_map]
        _ = ((IsLocalRing.maximalIdeal A).map f).map
              (Ideal.Quotient.mk (I.map (algebraMap A B))) := by rw [hmap_alg]
        _ = (IsLocalRing.maximalIdeal B).map
              (Ideal.Quotient.mk (I.map (algebraMap A B))) := by rw [hf_local_map]
        _ = IsLocalRing.maximalIdeal B' := hBmax
    have hdim := TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq (R := A') (S := B')
      hmax
    change ringKrullDim B' = ringKrullDim A' at hdim
    have hmapI : I.map f = I.map (algebraMap A B) := by rw [hmap_alg]
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hmapI)]
    exact hdim


set_option maxHeartbeats 1000000 in
private lemma exists_mem_minimalPrimes_ringKrullDim_quotient_eq {R : Type*} [CommRing R]
    (I : Ideal R) [Nontrivial (R ⧸ I)] [FiniteRingKrullDim (R ⧸ I)] :
    ∃ q ∈ I.minimalPrimes, ringKrullDim (R ⧸ q) = ringKrullDim (R ⧸ I) := by
  classical
  let C := R ⧸ I
  let l : LTSeries (PrimeSpectrum C) := LTSeries.longestOf _
  have hlen : ringKrullDim C = (l.length : WithBot ℕ∞) := by
    simpa [ringKrullDim, C, l] using
      (Order.krullDim_eq_length_of_finiteDimensionalOrder (α := PrimeSpectrum C))
  let p0 : PrimeSpectrum C := l.head
  obtain ⟨q', hq'mem, hq'le⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal C)) (J := p0.asIdeal) bot_le
  haveI : q'.IsPrime := hq'mem.isPrime
  let qspec : PrimeSpectrum C := ⟨q', inferInstance⟩
  have hle_spec : qspec ≤ l.head := hq'le
  let l' : LTSeries (Set.Ici qspec) :=
    { length := l.length
      toFun := fun i => ⟨l i, le_trans hle_spec (l.head_le i)⟩
      step := fun i => l.step i }
  have hchain : (l'.length : WithBot ℕ∞) ≤ Order.krullDim (Set.Ici qspec) :=
    Order.LTSeries.length_le_krullDim l'
  rw [← Order.coheight_eq_krullDim_Ici,
    PrimeSpectrum.coheight_eq_ringKrullDim_quotient qspec] at hchain
  have hdimCq : ringKrullDim (C ⧸ q') = ringKrullDim C := by
    refine le_antisymm (ringKrullDim_quotient_le q') ?_
    rw [hlen]
    simpa [l', qspec] using hchain
  let mk : R →+* C := Ideal.Quotient.mk I
  let qtemp : Ideal R := q'.comap mk
  have hIqtemp : I ≤ qtemp := by
    intro x hx
    change mk x ∈ q'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q'.zero_mem
  haveI : qtemp.IsPrime := inferInstance
  obtain ⟨q, hqmem, hqle⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := qtemp) hIqtemp
  have hIq : I ≤ q := hqmem.le
  have hmapq : qtemp.map mk = q' := Ideal.map_comap_of_surjective mk
    Ideal.Quotient.mk_surjective q'
  let e : (C ⧸ q') ≃+* (R ⧸ qtemp) :=
    (Ideal.quotEquivOfEq hmapq.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hIqtemp)
  have hdimRqtemp : ringKrullDim (R ⧸ qtemp) = ringKrullDim (C ⧸ q') := by
    rw [ringKrullDim_eq_of_ringEquiv e]
  have hRqtemp_le_Rq : ringKrullDim (R ⧸ qtemp) ≤ ringKrullDim (R ⧸ q) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hqle) (Ideal.Quotient.factor_surjective hqle)
  refine ⟨q, hqmem, le_antisymm ?_ ?_⟩
  · exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq)
      (Ideal.Quotient.factor_surjective hIq)
  · calc ringKrullDim (R ⧸ I) = ringKrullDim C := rfl
      _ = ringKrullDim (C ⧸ q') := hdimCq.symm
      _ = ringKrullDim (R ⧸ qtemp) := hdimRqtemp.symm
      _ ≤ ringKrullDim (R ⧸ q) := hRqtemp_le_Rq


set_option maxHeartbeats 1000000 in
private theorem exists_minimalPrime_comap_eq_aux {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {n : ℕ} (𝔭₀ : Ideal (MvPowerSeries (Fin n) K)) [𝔭₀.IsPrime] :
    ∃ 𝔮₀ ∈ (𝔭₀.map (MvPowerSeries.map (algebraMap K K'))).minimalPrimes,
      𝔮₀.comap (MvPowerSeries.map (algebraMap K K')) = 𝔭₀ ∧
      ringKrullDim (MvPowerSeries (Fin n) K' ⧸ 𝔮₀) =
        ringKrullDim (MvPowerSeries (Fin n) K ⧸ 𝔭₀) := by
  classical
  let A := MvPowerSeries (Fin n) K
  let B := MvPowerSeries (Fin n) K'
  let f : A →+* B := MvPowerSeries.map (algebraMap K K')
  letI : Algebra A B := f.toAlgebra
  have hmap_alg : algebraMap A B = f := RingHom.algebraMap_toAlgebra f
  have hflat : Module.Flat A B := flat_mvPowerSeries_map_aux (K := K) (K' := K') (σ := Fin n)
  haveI : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat (R := A) (S := B)
  have hf_local_map : (IsLocalRing.maximalIdeal A).map f = IsLocalRing.maximalIdeal B := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X (k := K) (σ := Fin n),
      MvPowerSeries.maximalIdeal_eq_span_range_X (k := K') (σ := Fin n)]
    have hspan := map_span_range_X_pow (algebraMap K K') (σ := Fin n) 1
    simpa only [pow_one] using hspan
  let I : Ideal B := 𝔭₀.map (algebraMap A B)
  have hp_le : 𝔭₀ ≤ IsLocalRing.maximalIdeal A :=
    IsLocalRing.le_maximalIdeal_of_isPrime 𝔭₀
  have hI_le : I ≤ IsLocalRing.maximalIdeal B := by
    have h1 : I ≤ (IsLocalRing.maximalIdeal A).map f := by
      change (𝔭₀.map f) ≤ (IsLocalRing.maximalIdeal A).map f
      exact Ideal.map_mono hp_le
    rw [hf_local_map] at h1
    exact h1
  have hI_lt : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hI_le
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_lt
  haveI : FiniteRingKrullDim B := inferInstance
  have hne_bot : ringKrullDim (B ⧸ I) ≠ ⊥ := by
    intro h
    have hsub : Subsingleton (B ⧸ I) := ringKrullDim_eq_bot_iff_subsingleton.mp h
    exact (not_subsingleton_iff_nontrivial.mpr inferInstance) hsub
  have hne_top : ringKrullDim (B ⧸ I) ≠ ⊤ := by
    intro htop
    have hle : ringKrullDim (B ⧸ I) ≤ ringKrullDim B := ringKrullDim_quotient_le I
    rw [htop] at hle
    exact (ringKrullDim_ne_top (R := B)) (top_le_iff.mp hle)
  haveI : FiniteRingKrullDim (B ⧸ I) :=
    finiteRingKrullDim_iff_ne_bot_and_top.mpr ⟨hne_bot, hne_top⟩
  obtain ⟨q0, hq0mem, hq0dim⟩ :=
    exists_mem_minimalPrimes_ringKrullDim_quotient_eq (R := B) (I := I)
  change q0 ∈ (𝔭₀.map (algebraMap A B)).minimalPrimes at hq0mem
  have hq0mem_f : q0 ∈ (𝔭₀.map f).minimalPrimes := by
    rw [hmap_alg] at hq0mem
    exact hq0mem
  have hq0_under : q0.under A ∈ 𝔭₀.minimalPrimes :=
    Ideal.under_mem_minimalPrimes_of_mem_minimalPrimes_map hq0mem
  have hle_under : 𝔭₀ ≤ q0.under A := by
    change 𝔭₀ ≤ q0.comap (algebraMap A B)
    exact Ideal.map_le_iff_le_comap.mp hq0mem.le
  have hge_under : q0.under A ≤ 𝔭₀ := by
    have hmin : Minimal (fun q : Ideal A => q.IsPrime ∧ 𝔭₀ ≤ q) (q0.under A) := hq0_under
    exact hmin.le_of_le ⟨inferInstance, le_rfl⟩ hle_under
  have hunder_eq : q0.under A = 𝔭₀ := le_antisymm hge_under hle_under
  have hcomap_f : q0.comap f = 𝔭₀ := by
    have h1 : q0.comap (algebraMap A B) = 𝔭₀ := hunder_eq
    simpa [hmap_alg] using h1
  have hX3a := ringKrullDim_map_mvPowerSeries_aux (K := K) (K' := K') (n := n) (I := 𝔭₀)
  have hdim : ringKrullDim (B ⧸ q0) = ringKrullDim (A ⧸ 𝔭₀) := by
    calc ringKrullDim (B ⧸ q0) = ringKrullDim (B ⧸ I) := hq0dim
      _ = ringKrullDim (B ⧸ 𝔭₀.map f) := by
        rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (by
          change 𝔭₀.map (algebraMap A B) = 𝔭₀.map f
          rw [hmap_alg]))]
      _ = ringKrullDim (A ⧸ 𝔭₀) := hX3a
  exact ⟨q0, hq0mem_f, hcomap_f, hdim⟩

set_option maxHeartbeats 1000000 in
private theorem ringKrullDim_le_comap_mvPowerSeries_aux {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K')) [𝔭.IsPrime] :
    ringKrullDim (MvPowerSeries (Fin n) K' ⧸ 𝔭) ≤
      ringKrullDim (MvPowerSeries (Fin n) K ⧸
        𝔭.comap (MvPowerSeries.map (algebraMap K K'))) := by
  classical
  let A := MvPowerSeries (Fin n) K
  let B := MvPowerSeries (Fin n) K'
  let f : A →+* B := MvPowerSeries.map (algebraMap K K')
  letI : Algebra A B := f.toAlgebra
  have hmap_alg : algebraMap A B = f := RingHom.algebraMap_toAlgebra f
  let 𝔭₀ : Ideal A := 𝔭.comap f
  haveI : 𝔭₀.IsPrime := Ideal.IsPrime.comap (K := 𝔭) (f := f)
  have hX3a := ringKrullDim_map_mvPowerSeries_aux (K := K) (K' := K') (n := n) (I := 𝔭₀)
  have hle : 𝔭₀.map f ≤ 𝔭 :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have hsurj : ringKrullDim (B ⧸ 𝔭) ≤ ringKrullDim (B ⧸ 𝔭₀.map f) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle)
  exact hsurj.trans_eq hX3a


end X3Dimension

/-- X3a (Hilbert–Samuel invariance). For a field extension `K'/K` and an ideal `I ⊆ K⟦U⟧`, the
quotients `K⟦U⟧/I` and `K'⟦U⟧/I K'⟦U⟧` have the same Krull dimension. -/
theorem ringKrullDim_map_mvPowerSeries {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {n : ℕ}
    (I : Ideal (MvPowerSeries (Fin n) K)) :
    ringKrullDim (MvPowerSeries (Fin n) K' ⧸ I.map (MvPowerSeries.map (algebraMap K K'))) =
      ringKrullDim (MvPowerSeries (Fin n) K ⧸ I) := by
  exact ringKrullDim_map_mvPowerSeries_aux (K := K) (K' := K') (n := n) I

/-- X3b. `K⟦U⟧ → K'⟦U⟧` is flat (local criterion; each truncation is free). -/
theorem flat_mvPowerSeries_map {K K' : Type*} [Field K] [Field K'] [Algebra K K'] (n : ℕ) :
    letI := (MvPowerSeries.map (σ := Fin n) (algebraMap K K')).toAlgebra
    Module.Flat (MvPowerSeries (Fin n) K) (MvPowerSeries (Fin n) K') := by
  exact flat_mvPowerSeries_map_aux (K := K) (K' := K') (σ := Fin n)

/-- X3c (going down). For a prime `𝔭₀ ⊆ K⟦U⟧`, some minimal prime of `𝔭₀ K'⟦U⟧` of maximal
dimension contracts to `𝔭₀`, and its quotient has dimension `dim K⟦U⟧/𝔭₀`. -/
theorem exists_minimalPrime_comap_eq {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {n : ℕ}
    (𝔭₀ : Ideal (MvPowerSeries (Fin n) K)) [𝔭₀.IsPrime] :
    ∃ 𝔮₀ ∈ (𝔭₀.map (MvPowerSeries.map (algebraMap K K'))).minimalPrimes,
      𝔮₀.comap (MvPowerSeries.map (algebraMap K K')) = 𝔭₀ ∧
      ringKrullDim (MvPowerSeries (Fin n) K' ⧸ 𝔮₀) = ringKrullDim (MvPowerSeries (Fin n) K ⧸ 𝔭₀) := by
  exact exists_minimalPrime_comap_eq_aux (K := K) (K' := K') (n := n) 𝔭₀

/-- X3d. Contraction does not increase the dimension of a power series quotient along a field
extension: for `𝔭 ⊆ K'⟦U⟧` prime, `dim K⟦U⟧/(𝔭 ∩ K⟦U⟧) ≥ dim K'⟦U⟧/𝔭`. -/
theorem ringKrullDim_le_comap_mvPowerSeries {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) K')) [𝔭.IsPrime] :
    ringKrullDim (MvPowerSeries (Fin n) K' ⧸ 𝔭) ≤
      ringKrullDim (MvPowerSeries (Fin n) K ⧸ 𝔭.comap (MvPowerSeries.map (algebraMap K K'))) := by
  exact ringKrullDim_le_comap_mvPowerSeries_aux (K := K) (K' := K') (n := n) 𝔭

end DenisAxSchanuel
