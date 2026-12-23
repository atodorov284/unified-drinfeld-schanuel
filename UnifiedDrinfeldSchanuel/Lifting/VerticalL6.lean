module

public import UnifiedDrinfeldSchanuel.Lifting.VerticalL5b
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.Group.Submonoid.Defs
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.Subring.Basic
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.PowerSeries.Restricted
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Vertical relations, part 3: L6 (Frobenius transport of vertical relations)

Third part of the vertical-relations development, split from `Lifting/Vertical.lean` (release
10k-line cap): the L6 Frobenius transport, the L6-c stability statement and its helpers.
Continued in `Lifting/Vertical.lean`.
-/

namespace DenisAxSchanuel

open MvPolynomial Filter
open scoped TensorProduct

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]

variable {S : FrobSystem 𝔽} {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
  {η : Fin S.m → L} {G : Fin S.D → PowerSeries M} {𝒰 : Ultrafilter ℕ}
  {Gk : Fin S.D → GaussCompletion M (S.h + 1)} {V : ℕ → Set (Fin S.m → M)}
  {W : ℕ → Set (Fin S.NN → M)}

/-! ### L6: Frobenius transport of vertical relations -/

/-- Polynomials lifted from the `(x,t)` coordinates have no `Y`-variables. -/
private theorem l6_liftXT_isBase (S : FrobSystem 𝔽)
    (a : Polynomial (MvPolynomial (Fin S.m) 𝔽)) : S.IsBase (S.liftXT a) := by
  classical
  have hvars : ∀ a : Polynomial (MvPolynomial (Fin S.m) 𝔽),
      ∀ v ∈ (S.liftXT a).vars, v ∈ Set.range S.ix ∪ {S.itz 0} := by
    intro a v hv
    unfold FrobSystem.liftXT at hv
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
        rw [Polynomial.eval₂_add] at hv
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with hpv | hqv
        · exact hp hpv
        · exact hq hqv
    | monomial n c =>
        rw [Polynomial.eval₂_monomial] at hv
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hcv | htv
        · have h1 := MvPolynomial.vars_rename S.ix c hcv
          rw [Finset.mem_image] at h1
          obtain ⟨i, _, rfl⟩ := h1
          exact Or.inl ⟨i, rfl⟩
        · have htv' := MvPolynomial.vars_pow (MvPolynomial.X (S.itz 0)) n htv
          exact Or.inr (by simpa using htv')
  intro μ hμ k
  have hnot : S.iY k ∉ μ.support := by
    intro hmem
    have hv : S.iY k ∈ (S.liftXT a).vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨μ, hμ, hmem⟩
    have hbase' := hvars a (S.iY k) hv
    rcases hbase' with ⟨i, hi⟩ | hi
    · have heq : (S.iY k : ℕ) = S.ix i := congrArg Fin.val hi.symm
      simp [FrobSystem.ix, FrobSystem.iY] at heq
      omega
    · have heq : (S.iY k : ℕ) = S.itz 0 := congrArg Fin.val hi
      simp [FrobSystem.itz, FrobSystem.iY] at heq
      omega
  exact Finsupp.notMem_support_iff.mp hnot

/- The full analytic contraction proof in `lem:contract` is blocked on the specialized
Frobenius relation-space and pivot estimates; see the L6 task question for the proposed splits. -/
/-- The triple block point `(x, δ, y)` in `R^{m+(h+1)+D}`. -/
noncomputable def l6_pt {S : FrobSystem 𝔽} {R : Type*}
    (x : Fin S.m → R) (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) : Fin S.NN → R :=
  Fin.append (Fin.append x δ) y

private lemma l6_pt_ix {S : FrobSystem 𝔽} {R : Type*} (x : Fin S.m → R)
    (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) (i : Fin S.m) :
    l6_pt x δ y (S.ix i) = x i := by
  simp [l6_pt, FrobSystem.ix, Fin.append]

private lemma l6_pt_itz {S : FrobSystem 𝔽} {R : Type*} (x : Fin S.m → R)
    (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) (j : Fin (S.h + 1)) :
    l6_pt x δ y (S.itz j) = δ j := by
  simp [l6_pt, FrobSystem.itz]

private lemma l6_pt_iY {S : FrobSystem 𝔽} {R : Type*} (x : Fin S.m → R)
    (δ : Fin (S.h + 1) → R) (y : Fin S.D → R) (k : Fin S.D) :
    l6_pt x δ y (S.iY k) = y k := by
  simp [l6_pt, FrobSystem.iY, Fin.append]

/-- L6 helper embedding: apply the restricted-radius-1 embedding `κ` to a radius-`‖θ‖`
power series when its radius-1 restriction is available; otherwise zero. -/
noncomputable def l6_gxK
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (f : PowerSeries M) : GaussCompletion M (S.h + 1) := by
  classical
  exact if hf : IsDisc 1 f then κ ⟨f, hf⟩ else 0

/-- Specialize the `x`- and `(t,z)`-blocks of `P` to elements of the Gauss completion,
keeping the `S.D` `Y`-variables as polynomial variables. -/
noncomputable def l6_specPoly (S : FrobSystem 𝔽)
    (xk : Fin S.m → GaussCompletion M (S.h + 1))
    (tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1))
    (P : MvPolynomial (Fin S.NN) 𝔽) :
    MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
  MvPolynomial.aeval (R := 𝔽) (fun i : Fin S.NN =>
    if h : (i : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) i)
    else
      MvPolynomial.X ⟨(i : ℕ) - (S.m + (S.h + 1)), by
        have hi := i.isLt
        simp only [FrobSystem.NN] at hi
        omega⟩) P

/-- The polynomial point in the Gauss completion with `x`-coordinates fixed to `x` and
`t,z` left as Gauss variables; the `Y`-coordinates are the `κ`-images of `Gx x`. -/
noncomputable def l6_gaussPoint
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (x : Fin S.m → M) :
    Fin S.NN → GaussCompletion M (S.h + 1) :=
  l6_pt (fun i => gaussC M (S.h + 1) (x i))
    (fun j => gaussVar M (S.h + 1) j)
    (fun k => l6_gxK κ (Gx x k))

private lemma l6_eval_specPoly_eq (S : FrobSystem 𝔽)
    (xk : Fin S.m → GaussCompletion M (S.h + 1))
    (tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1))
    (P : MvPolynomial (Fin S.NN) 𝔽)
    (Y : Fin S.D → GaussCompletion M (S.h + 1)) :
    MvPolynomial.eval Y (l6_specPoly S xk tzk P) =
      MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk Y) P := by
  classical
  let ψ : Fin S.NN → MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) := fun i =>
    if h : (i : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) i)
    else
      MvPolynomial.X ⟨(i : ℕ) - (S.m + (S.h + 1)), by
        have hi := i.isLt
        simp only [FrobSystem.NN] at hi
        omega⟩
  have hcomp : (MvPolynomial.eval₂Hom (RingHom.id (GaussCompletion M (S.h + 1))) Y).comp
      (MvPolynomial.aeval (R := 𝔽) ψ).toRingHom =
      (MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk Y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ, l6_specPoly]
    · intro i
      change (MvPolynomial.eval₂Hom (RingHom.id (GaussCompletion M (S.h + 1))) Y)
          (MvPolynomial.aeval (R := 𝔽) ψ (MvPolynomial.X i)) =
        MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk Y) (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change (MvPolynomial.eval₂Hom (RingHom.id (GaussCompletion M (S.h + 1))) Y)
            (ψ (S.ix j)) = l6_pt xk tzk Y (S.ix j)
          have hbase : ((S.ix j : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
            have := j.isLt
            simp [FrobSystem.ix]
            omega
          have hψ : ψ (S.ix j) = MvPolynomial.C
              (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) (S.ix j)) := by
            dsimp only [ψ]
            rw [dif_pos hbase]
          rw [hψ, MvPolynomial.eval₂Hom_C]
          simp only [RingHom.id_apply]
          change l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) (S.ix j) =
            l6_pt xk tzk Y (S.ix j)
          rw [l6_pt_ix, l6_pt_ix]
        · change (MvPolynomial.eval₂Hom (RingHom.id (GaussCompletion M (S.h + 1))) Y)
            (ψ (S.itz t)) = l6_pt xk tzk Y (S.itz t)
          have hbase : ((S.itz t : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
            have := t.isLt
            simp [FrobSystem.itz]
            omega
          have hψ : ψ (S.itz t) = MvPolynomial.C
              (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) (S.itz t)) := by
            dsimp only [ψ]
            rw [dif_pos hbase]
          rw [hψ, MvPolynomial.eval₂Hom_C]
          simp only [RingHom.id_apply]
          change l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) (S.itz t) =
            l6_pt xk tzk Y (S.itz t)
          rw [l6_pt_itz, l6_pt_itz]
      · change (MvPolynomial.eval₂Hom (RingHom.id (GaussCompletion M (S.h + 1))) Y)
          (ψ (S.iY k)) = l6_pt xk tzk Y (S.iY k)
        have hnot : ¬ ((S.iY k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
          simp [FrobSystem.iY]
        have hidx : (⟨((S.iY k : Fin S.NN) : ℕ) - (S.m + (S.h + 1)), by
            have hi := (S.iY k).isLt
            simp only [FrobSystem.NN] at hi
            omega⟩ : Fin S.D) = k := by
          apply Fin.ext
          simp [FrobSystem.iY]
        have hψ : ψ (S.iY k) = MvPolynomial.X k := by
          dsimp only [ψ]
          rw [dif_neg hnot]
          congr 1
        rw [hψ]
        simp [l6_pt_iY]
  exact DFunLike.congr_fun hcomp P

private lemma l6_aeval_powY (S : FrobSystem 𝔽) {R : Type*} [CommSemiring R] [Algebra 𝔽 R]
    (xk : Fin S.m → R)
    (tzk : Fin (S.h + 1) → R)
    (y : Fin S.D → R) (J : ℕ)
    (Q : MvPolynomial (Fin S.NN) 𝔽) :
    MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk y) (S.powY J Q) =
      MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk (fun k => y k ^ J)) Q := by
  classical
  have hcomp : (MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk y)).toRingHom.comp
      (S.powY J).toRingHom =
      (MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk (fun k => y k ^ J))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [FrobSystem.powY]
    · intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk y)
              (S.powY J (MvPolynomial.X (S.ix j))) =
            MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk (fun k => y k ^ J))
              (MvPolynomial.X (S.ix j))
          have hix : ((S.ix j : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
            have := j.isLt
            simp [FrobSystem.ix]
            omega
          have hpow : S.powY J (MvPolynomial.X (S.ix j)) =
              MvPolynomial.X (S.ix j) := by
            simp [FrobSystem.powY, hix]
          rw [hpow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, l6_pt_ix, l6_pt_ix]
        · change MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk y)
              (S.powY J (MvPolynomial.X (S.itz t))) =
            MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk (fun k => y k ^ J))
              (MvPolynomial.X (S.itz t))
          have hitz : ((S.itz t : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
            have := t.isLt
            simp [FrobSystem.itz]
            omega
          have hpow : S.powY J (MvPolynomial.X (S.itz t)) =
              MvPolynomial.X (S.itz t) := by
            simp [FrobSystem.powY, hitz]
          rw [hpow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, l6_pt_itz, l6_pt_itz]
      · change MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk y)
            (S.powY J (MvPolynomial.X (S.iY k))) =
          MvPolynomial.aeval (R := 𝔽) (l6_pt xk tzk (fun k => y k ^ J))
            (MvPolynomial.X (S.iY k))
        have hiY : ¬ ((S.iY k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
          simp [FrobSystem.iY]
        have hpow : S.powY J (MvPolynomial.X (S.iY k)) =
            (MvPolynomial.X (S.iY k)) ^ J := by
          simp [FrobSystem.powY, hiY]
        rw [hpow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          l6_pt_iY, l6_pt_iY]
  exact DFunLike.congr_fun hcomp Q

/-- The specialized span `𝒥_x` over the Gauss completion: the `K`-span of the `Z`-polynomials
obtained from `P_1,…,P_n` by fixing `x` and keeping `t,z` as Gauss variables. -/
noncomputable def l6_relSpan (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) :
    Submodule (GaussCompletion M (S.h + 1)) (MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) :=
  Submodule.span (GaussCompletion M (S.h + 1)) (Set.range fun j : Fin n =>
    l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
      (fun j => gaussVar M (S.h + 1) j) (P j))

/-- The contraction quantity `α_x`: supremum of the normalized norms
`‖Q(Gx^{[J]})‖ / max 1 ‖Q‖` over nonzero `Q` in the specialized span `𝒥_x`. -/
noncomputable def l6_alpha (S : FrobSystem 𝔽)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (x : Fin S.m → M)
    (J n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) : ℝ :=
  ⨆ Q : {Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) //
      Q ∈ l6_relSpan S x n P ∧ Q ≠ 0},
    ‖MvPolynomial.eval (fun k : Fin S.D => (l6_gxK κ (Gx x k)) ^ J) Q.1‖ /
      max 1 (gaussNormMv Q.1)

set_option maxHeartbeats 800000 in
/-- The polynomial `l6_specPoly` of a monomial splits into a constant (from the `x,t,z` block)
times the product of `Z`-powers. -/
private lemma l6_specPoly_monomial (S : FrobSystem 𝔽)
    (xk : Fin S.m → GaussCompletion M (S.h + 1))
    (tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1))
    (μ : Fin S.NN →₀ ℕ) (c : 𝔽) :
    ∃ A : GaussCompletion M (S.h + 1),
      l6_specPoly S xk tzk (MvPolynomial.monomial μ c) =
        MvPolynomial.C A * (∏ k : Fin S.D,
          MvPolynomial.X k ^ μ (S.iY k)) := by
  classical
  let ψ : Fin S.NN → MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) := fun i =>
    if h : (i : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) i)
    else
      MvPolynomial.X ⟨(i : ℕ) - (S.m + (S.h + 1)), by
        have hi := i.isLt
        simp only [FrobSystem.NN] at hi
        omega⟩
  have hspec : l6_specPoly S xk tzk (MvPolynomial.monomial μ c) =
      MvPolynomial.aeval (R := 𝔽) ψ (MvPolynomial.monomial μ c) := rfl
  rw [hspec, MvPolynomial.aeval_monomial]
  have hprod : μ.prod (fun i k => ψ i ^ k) = ∏ i : Fin S.NN, ψ i ^ μ i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) (by
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  rw [hprod]
  have hsplit : (∏ i : Fin S.NN, ψ i ^ μ i) =
      (∏ v : Fin (S.m + (S.h + 1)), ψ (Fin.castAdd S.D v) ^ μ (Fin.castAdd S.D v)) *
      (∏ k : Fin S.D, ψ (S.iY k) ^ μ (S.iY k)) := by
    rw [Fin.prod_univ_add]
    simp only [FrobSystem.iY]
  rw [hsplit]
  have hψY : ∀ k : Fin S.D, ψ (S.iY k) = MvPolynomial.X k := by
    intro k
    have hnot : ¬ ((S.iY k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp [FrobSystem.iY]
    dsimp only [ψ]
    rw [dif_neg hnot]
    congr 1
    apply Fin.ext
    simp [FrobSystem.iY]
  have hYprod : (∏ k : Fin S.D, ψ (S.iY k) ^ μ (S.iY k)) =
      ∏ k : Fin S.D, MvPolynomial.X k ^ μ (S.iY k) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hψY k]
  rw [hYprod]
  have hψX : ∀ v : Fin (S.m + (S.h + 1)),
      ψ (Fin.castAdd S.D v) = MvPolynomial.C
        (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1)))
          (Fin.castAdd S.D v)) := by
    intro v
    have hpos : ((Fin.castAdd S.D v : Fin S.NN) : ℕ) < S.m + (S.h + 1) := v.isLt
    dsimp only [ψ]
    rw [dif_pos hpos]
  have hfirst : (∏ v : Fin (S.m + (S.h + 1)),
      ψ (Fin.castAdd S.D v) ^ μ (Fin.castAdd S.D v)) =
      MvPolynomial.C (∏ v : Fin (S.m + (S.h + 1)),
        (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1)))
          (Fin.castAdd S.D v)) ^ μ (Fin.castAdd S.D v)) := by
    rw [Finset.prod_congr rfl fun v _ => by rw [hψX v]]
    simp_rw [← map_pow (MvPolynomial.C :
      GaussCompletion M (S.h + 1) →+* MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)))]
    rw [← map_prod (MvPolynomial.C :
      GaussCompletion M (S.h + 1) →+* MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)))]
  rw [hfirst]
  have hconst : algebraMap 𝔽 (MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) c =
      MvPolynomial.C (algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c) := rfl
  rw [hconst, ← mul_assoc, ← map_mul]
  exact ⟨algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c *
    ∏ v : Fin (S.m + (S.h + 1)),
      (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1)))
        (Fin.castAdd S.D v)) ^ μ (Fin.castAdd S.D v), rfl⟩

private lemma l6_specPoly_monomial_zdeg (S : FrobSystem 𝔽)
    (xk : Fin S.m → GaussCompletion M (S.h + 1))
    (tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1))
    (μ : Fin S.NN →₀ ℕ) (c : 𝔽) {H : ℕ}
    (hμ : ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    ∀ ν ∈ (l6_specPoly S xk tzk (MvPolynomial.monomial μ c)).support,
      ∑ k : Fin S.D, ν k ≤ H := by
  classical
  obtain ⟨A, hA⟩ := l6_specPoly_monomial S xk tzk μ c
  intro ν hν
  rw [hA, MvPolynomial.C_mul'] at hν
  have hsub := MvPolynomial.support_smul (a := A)
    (f := ∏ k : Fin S.D, MvPolynomial.X k ^ μ (S.iY k)) hν
  let ν0 : Fin S.D →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun k : Fin S.D => μ (S.iY k))
  have hYmono : (∏ k : Fin S.D, MvPolynomial.X k ^ μ (S.iY k)) =
      MvPolynomial.monomial ν0 (1 : GaussCompletion M (S.h + 1)) := by
    rw [MvPolynomial.monomial_eq]
    simp only [map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show ν0 k = μ (S.iY k) from rfl]
  rw [hYmono] at hsub
  have hνeq : ν = ν0 := by
    simpa using MvPolynomial.support_monomial_subset hsub
  rw [hνeq]
  exact hμ

private lemma l6_specPoly_zdeg (S : FrobSystem 𝔽)
    (xk : Fin S.m → GaussCompletion M (S.h + 1))
    (tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1))
    (P : MvPolynomial (Fin S.NN) 𝔽) {H : ℕ}
    (hP : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    ∀ ν ∈ (l6_specPoly S xk tzk P).support, ∑ k : Fin S.D, ν k ≤ H := by
  classical
  have hsum_eq : l6_specPoly S xk tzk P =
      ∑ μ ∈ P.support, l6_specPoly S xk tzk (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    exact map_sum (MvPolynomial.aeval (R := 𝔽) _) _ _
  have hsum : ∀ s : Finset (Fin S.NN →₀ ℕ),
      ∀ ν ∈ (∑ μ ∈ s, l6_specPoly S xk tzk (MvPolynomial.monomial μ (P.coeff μ))).support,
        (∀ μ ∈ s, ∑ k : Fin S.D, μ (S.iY k) ≤ H) → ∑ k : Fin S.D, ν k ≤ H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro ν hν _
        simp at hν
    | insert a s ha ih =>
        intro ν hν hs
        rw [Finset.sum_insert ha] at hν
        have hsub := MvPolynomial.support_add (p :=
          l6_specPoly S xk tzk (MvPolynomial.monomial a (P.coeff a)))
          (q := ∑ μ ∈ s, l6_specPoly S xk tzk (MvPolynomial.monomial μ (P.coeff μ))) hν
        rcases Finset.mem_union.mp hsub with hin | hins
        · exact l6_specPoly_monomial_zdeg S xk tzk a (P.coeff a)
            (hs a (Finset.mem_insert_self a s)) ν hin
        · exact ih ν hins fun μ hμ => hs μ (Finset.mem_insert_of_mem hμ)
  intro ν hν
  have hν' : ν ∈ (∑ μ ∈ P.support,
      l6_specPoly S xk tzk (MvPolynomial.monomial μ (P.coeff μ))).support := by
    rwa [← hsum_eq]
  exact hsum P.support ν hν' hP

/-- The submodule of `Z`-polynomials of `Z`-degree at most `H`. -/
private def l6_zdegSubmodule (S : FrobSystem 𝔽) (H : ℕ) :
    Submodule (GaussCompletion M (S.h + 1))
      (MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) where
  carrier := {Q | ∀ ν ∈ Q.support, ∑ k : Fin S.D, ν k ≤ H}
  add_mem' := by
    intro a b ha hb ν hν
    have hsub := MvPolynomial.support_add (p := a) (q := b) hν
    rcases Finset.mem_union.mp hsub with h | h
    · exact ha ν h
    · exact hb ν h
  zero_mem' := by
    intro ν hν
    simp at hν
  smul_mem' := by
    intro c a ha ν hν
    exact ha ν (MvPolynomial.support_smul (a := c) (f := a) hν)

private lemma l6_relSpan_le_zdeg (S : FrobSystem 𝔽) (x : Fin S.m → M) (n : ℕ)
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) {H : ℕ}
    (hP : ∀ j, ∀ μ ∈ (P j).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    l6_relSpan S x n P ≤ l6_zdegSubmodule (M := M) S H := by
  rw [l6_relSpan]
  refine Submodule.span_le.mpr ?_
  rintro Q ⟨j, rfl⟩
  exact l6_specPoly_zdeg S (fun i => gaussC M (S.h + 1) (x i))
    (fun j => gaussVar M (S.h + 1) j) (P j) (hP j)

/-- Evaluation of a `Z`-polynomial of `Z`-degree at most `H` at a point of norm at most `R`
is bounded by `gaussNormMv Q * R^H`. -/
private lemma l6_norm_eval_le_of_zdeg (S : FrobSystem 𝔽)
    (Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) {H : ℕ}
    (hQ : ∀ ν ∈ Q.support, ∑ k : Fin S.D, ν k ≤ H)
    (Y : Fin S.D → GaussCompletion M (S.h + 1)) {R : ℝ} (hR : 1 ≤ R)
    (hY : ∀ k, ‖Y k‖ ≤ R) :
    ‖MvPolynomial.eval Y Q‖ ≤ gaussNormMv Q * R ^ H := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) :=
    isUltrametricDist_gaussCompletion
  have hgn := gaussNormMv_nonneg Q
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hbound : 0 ≤ gaussNormMv Q * R ^ H := mul_nonneg hgn (pow_nonneg hR0 H)
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [MvPolynomial.eval_sum Q.support
    (fun μ => MvPolynomial.monomial μ (Q.coeff μ)) Y]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound ?_
  intro μ hμ
  rw [MvPolynomial.eval_monomial]
  have hprod_eval : μ.prod (fun n e => Y n ^ e) =
      ∏ k : Fin S.D, Y k ^ μ k := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hprod_eval]
  have hprod_bound : ‖∏ k : Fin S.D, Y k ^ μ k‖ ≤ R ^ H := by
    rw [norm_prod]
    calc ∏ k : Fin S.D, ‖Y k ^ μ k‖
        = ∏ k : Fin S.D, ‖Y k‖ ^ μ k := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [norm_pow]
      _ ≤ ∏ k : Fin S.D, R ^ μ k := by
            exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (norm_nonneg _) _)
              (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hY k) _)
      _ = R ^ (∑ k : Fin S.D, μ k) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ R ^ H := pow_le_pow_right₀ hR (hQ μ hμ)
  rw [norm_mul]
  calc ‖Q.coeff μ‖ * ‖∏ k : Fin S.D, Y k ^ μ k‖
      ≤ gaussNormMv Q * R ^ H :=
        mul_le_mul (norm_coeff_le_gaussNormMv Q μ) hprod_bound
          (norm_nonneg _) hgn

/-- Base-linear independence of the vertical relations lifts to linear independence over the
function field of `V × 𝔸^{h+1}`. -/
private lemma l5a1_indep_toK (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) [IsDomain (l5a1e_B S V)] {n : ℕ}
    {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hP : l5a1_Indep S V P) :
    LinearIndependent (FractionRing (l5a1e_B S V))
      (fun j : Fin n => l5a1e_toK S V (P j)) := by
  classical
  haveI hIprime : (vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  haveI hAdom : IsDomain (l5a1e_A S V) := Ideal.Quotient.isDomain _
  haveI hBdom : IsDomain (l5a1e_B S V) := inferInstance
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_mul : ∑ j : Fin n,
      MvPolynomial.C (c j) * l5a1e_toK S V (P j) = 0 := by
    have h := hc
    simp only [Algebra.smul_def] at h
    rw [MvPolynomial.algebraMap_eq] at h
    exact h
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (l5a1e_B S V)) Finset.univ c
  have hbE : ∀ j : Fin n, ∃ a : l5a1e_B S V,
      algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)) a =
        (b : l5a1e_B S V) • c j := by
    intro j
    exact hb j (Finset.mem_univ j)
  let num : Fin n → l5a1e_B S V := fun j => Classical.choose (hbE j)
  have hnum : ∀ j : Fin n,
      algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)) (num j) =
        (b : l5a1e_B S V) • c j :=
    fun j => Classical.choose_spec (hbE j)
  have hb_ne : (b : l5a1e_B S V) ≠ 0 :=
    (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  have hbK_ne : algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
      (b : l5a1e_B S V) ≠ 0 := by
    intro h0
    have hz : algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
        (0 : l5a1e_B S V) = 0 := map_zero _
    exact hb_ne (IsFractionRing.injective (l5a1e_B S V)
      (FractionRing (l5a1e_B S V)) (h0.trans hz.symm))
  have hrel_num : ∑ j : Fin n,
      MvPolynomial.C (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
        (num j)) * l5a1e_toK S V (P j) = 0 := by
    have h := congrArg (fun x : MvPolynomial (Fin S.D)
        (FractionRing (l5a1e_B S V)) =>
      MvPolynomial.C (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
        (b : l5a1e_B S V)) * x) hc_mul
    rw [mul_zero, Finset.mul_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnum j, Algebra.smul_def, map_mul]
    ring
  have hrel_B : ∑ j : Fin n, MvPolynomial.C (num j) * l5a1e_toB S V (P j) = 0 := by
    let φmap : MvPolynomial (Fin S.D) (l5a1e_B S V) →+*
        MvPolynomial (Fin S.D) (FractionRing (l5a1e_B S V)) :=
      MvPolynomial.map (algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V)))
    have hφinj : Function.Injective φmap :=
      MvPolynomial.map_injective (algebraMap (l5a1e_B S V)
        (FractionRing (l5a1e_B S V))) (IsFractionRing.injective (l5a1e_B S V)
          (FractionRing (l5a1e_B S V)))
    apply hφinj
    have hsum_map : ∀ s : Finset (Fin n),
        φmap (∑ j ∈ s, MvPolynomial.C (num j) * l5a1e_toB S V (P j)) =
          ∑ j ∈ s, MvPolynomial.C (algebraMap (l5a1e_B S V)
            (FractionRing (l5a1e_B S V)) (num j)) *
            φmap (l5a1e_toB S V (P j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact φmap.map_zero'
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd : φmap (MvPolynomial.C (num a) * l5a1e_toB S V (P a) +
              ∑ j ∈ s, MvPolynomial.C (num j) * l5a1e_toB S V (P j)) =
              φmap (MvPolynomial.C (num a) * l5a1e_toB S V (P a)) +
              φmap (∑ j ∈ s, MvPolynomial.C (num j) * l5a1e_toB S V (P j)) :=
            φmap.map_add' _ _
          have hmul : φmap (MvPolynomial.C (num a) * l5a1e_toB S V (P a)) =
              φmap (MvPolynomial.C (num a)) * φmap (l5a1e_toB S V (P a)) :=
            φmap.map_mul' _ _
          rw [hadd, hmul, MvPolynomial.map_C, ih]
    have hmap_zero : φmap (0 : MvPolynomial (Fin S.D) (l5a1e_B S V)) = 0 :=
      φmap.map_zero'
    change φmap (∑ j : Fin n, MvPolynomial.C (num j) * l5a1e_toB S V (P j)) =
      φmap 0
    rw [hsum_map Finset.univ, hmap_zero, ← hrel_num]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← l5a1e_toK_eq_map_toB]
  let cbase : Fin n → MvPolynomial (Fin S.NN) 𝔽 := fun j =>
    l5a1e_liftNN S V (num j)
  have hcbase : ∀ j : Fin n, S.IsBase (cbase j) := fun j =>
    l5a1e_isBase_rename_base S (l5a1e_baseLift S V (num j))
  have htoBsum : l5a1e_toB S V (∑ j : Fin n, cbase j * P j) = 0 := by
    rw [map_sum]
    have hterm : ∀ j : Fin n, l5a1e_toB S V (cbase j * P j) =
        MvPolynomial.C (num j) * l5a1e_toB S V (P j) := by
      intro j
      dsimp only [cbase]
      rw [map_mul, l5a1e_toB_liftNN]
    simp_rw [hterm]
    exact hrel_B
  have hsum_eval : ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
      MvPolynomial.aeval (R := 𝔽) w (∑ j : Fin n, cbase j * P j) = 0 := by
    intro w hw
    have h := l5a1e_evalZ_toB S V w hw (∑ j : Fin n, cbase j * P j)
    rw [htoBsum, map_zero] at h
    exact h.symm
  have hall := hP cbase hcbase hsum_eval
  have hnum_zero : ∀ j : Fin n, num j = 0 := by
    intro j
    by_contra hne
    have hpne : l5a1e_baseMap S V (l5a1e_baseLift S V (num j)) ≠ 0 := by
      rw [l5a1e_baseMap_baseLift]
      exact hne
    obtain ⟨w, hw, hneval⟩ := l5a1e_exists_point_of_baseMap_ne_zero S hV
      (l5a1e_baseLift S V (num j)) hpne
    have h0 := hall j w hw
    exact hneval (by simpa [cbase, l5a1e_liftNN] using h0)
  intro j
  have heq := hnum j
  have hz : algebraMap (l5a1e_B S V) (FractionRing (l5a1e_B S V))
      (num j) = 0 := by rw [hnum_zero j, map_zero]
  have hsm : (b : l5a1e_B S V) • c j = 0 := by
    rw [hz] at heq
    exact heq.symm
  rw [Algebra.smul_def] at hsm
  exact (mul_eq_zero.mp hsm).resolve_left hbK_ne
lemma l6_alpha_bddAbove (S : FrobSystem 𝔽)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+*
      GaussCompletion M (S.h + 1))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (x : Fin S.m → M)
    (J H n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽)
    (hPdeg : ∀ j, ∀ μ ∈ (P j).support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    BddAbove (Set.range fun Q : {Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) //
        Q ∈ l6_relSpan S x n P ∧ Q ≠ 0} =>
      ‖MvPolynomial.eval (fun k : Fin S.D => (l6_gxK κ (Gx x k)) ^ J) Q.1‖ /
        max 1 (gaussNormMv Q.1)) := by
  classical
  let Y : Fin S.D → GaussCompletion M (S.h + 1) :=
    fun k => (l6_gxK κ (Gx x k)) ^ J
  let R : ℝ := 1 + ∑ k : Fin S.D, ‖Y k‖
  have hR1 : 1 ≤ R := by
    dsimp only [R]
    have hsum : 0 ≤ ∑ k : Fin S.D, ‖Y k‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    linarith
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hYnorm : ∀ k, ‖Y k‖ ≤ R := by
    intro k
    have hmem := Finset.single_le_sum (f := fun k : Fin S.D => ‖Y k‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ k)
    dsimp only [R]
    linarith
  refine ⟨R ^ H, ?_⟩
  rintro _ ⟨Q, rfl⟩
  have hmem : Q.1 ∈ l6_zdegSubmodule (M := M) S H :=
    l6_relSpan_le_zdeg S x n P hPdeg Q.2.1
  have hQdeg : ∀ ν ∈ Q.1.support, ∑ k : Fin S.D, ν k ≤ H := hmem
  have heval := l6_norm_eval_le_of_zdeg S Q.1 hQdeg Y hR1 hYnorm
  have hdenpos : 0 < max 1 (gaussNormMv Q.1) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [div_le_iff₀ hdenpos]
  calc ‖MvPolynomial.eval Y Q.1‖
      ≤ gaussNormMv Q.1 * R ^ H := heval
    _ ≤ max 1 (gaussNormMv Q.1) * R ^ H :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR0 H)
    _ = R ^ H * max 1 (gaussNormMv Q.1) := by ring

/-- L6 helper A: pure real dichotomy for the contraction `α ≤ C α^Q`. -/
theorem l6_dichotomy {C α : ℝ} {Q : ℕ} (hC : 1 ≤ C) (hQ : 2 ≤ Q)
    (hα : 0 ≤ α) (h : α ≤ C * α ^ Q) :
    α = 0 ∨ C ^ (-((1 : ℝ) / ((Q : ℝ) - 1))) ≤ α := by
  by_cases hα0 : α = 0
  · exact Or.inl hα0
  · right
    have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hQge : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hQ1pos : 0 < (Q : ℝ) - 1 := by linarith
    have hQeq : Q = (Q - 1) + 1 := by omega
    have hpoweq : α ^ Q = α ^ (Q - 1) * α := by
      conv_lhs => rw [hQeq]
      rw [pow_succ]
    have hrect : α ≤ C * α ^ (Q - 1) * α := by
      calc α ≤ C * α ^ Q := h
        _ = C * (α ^ (Q - 1) * α) := by rw [hpoweq]
        _ = C * α ^ (Q - 1) * α := by ring
    have h1 : 1 ≤ C * α ^ (Q - 1) := by
      have hm : α * 1 ≤ α * (C * α ^ (Q - 1)) := by
        calc α * 1 = α := mul_one α
          _ ≤ C * α ^ (Q - 1) * α := hrect
          _ = α * (C * α ^ (Q - 1)) := by ring
      exact (mul_le_mul_iff_right₀ hαpos).mp hm
    have hpow_ge : C⁻¹ ≤ α ^ (Q - 1 : ℕ) := by
      have hpowpos : 0 < α ^ (Q - 1 : ℕ) := pow_pos hαpos _
      have h1' : 1 ≤ C * α ^ (Q - 1 : ℕ) := h1
      calc C⁻¹ = 1 / C := by rw [one_div]
        _ ≤ α ^ (Q - 1 : ℕ) := by
          rw [div_le_iff₀ hCpos]
          linarith [show (1 : ℝ) ≤ α ^ (Q - 1 : ℕ) * C by
            simpa [mul_comm] using h1']
    have hcast : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := by
      have hQcast := congrArg (fun n : ℕ => (n : ℝ)) hQeq
      norm_num at hQcast
      linarith
    have hpow_ge' : C⁻¹ ≤ α ^ ((Q : ℝ) - 1) := by
      rw [← hcast]
      simpa [Real.rpow_natCast] using hpow_ge
    have hstep := Real.rpow_le_rpow (inv_nonneg.mpr hCpos.le) hpow_ge'
      (inv_nonneg.mpr hQ1pos.le)
    have hright : (α ^ ((Q : ℝ) - 1)) ^ (((Q : ℝ) - 1)⁻¹) = α := by
      rw [← Real.rpow_mul hαpos.le, mul_inv_cancel₀ (ne_of_gt hQ1pos), Real.rpow_one]
    have hleft : (C⁻¹) ^ (((Q : ℝ) - 1)⁻¹) = C ^ (-((1 : ℝ) / ((Q : ℝ) - 1))) := by
      rw [Real.inv_rpow hCpos.le, ← Real.rpow_neg hCpos.le]
      congr 1
      rw [one_div]
    rwa [hleft, hright] at hstep

/-- Evaluate a base polynomial in `(x,t,z)` at the point `(gaussC x, gaussVar)` of `𝒦`. -/
noncomputable def l6_baseToK (S : FrobSystem 𝔽) (x : Fin S.m → M)
    (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) : GaussCompletion M (S.h + 1) :=
  MvPolynomial.aeval (R := 𝔽)
    (fun i : Fin (S.m + (S.h + 1)) =>
      Fin.addCases
        (fun j : Fin S.m => gaussC M (S.h + 1) (x j))
        (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) i) p

/-- The pivot minor of the `Z`-coefficient matrix of the specialized vertical relations at `x`. -/
noncomputable def l6_pivotDet (S : FrobSystem 𝔽) (x : Fin S.m → M)
    {n : ℕ} (P : Fin n → MvPolynomial (Fin S.NN) 𝔽)
    (cols : Fin n → (Fin S.D →₀ ℕ)) : GaussCompletion M (S.h + 1) :=
  Matrix.det (fun a b : Fin n =>
    (l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
      (fun j => gaussVar M (S.h + 1) j) (P a)).coeff (cols b))

/-- The base coefficient polynomial of `P` at the `Z`-monomial `μ`, viewing `P` as a polynomial
in the `Z`-variables over `𝔽[x,t,z]`. -/
noncomputable def l6_toBaseY (S : FrobSystem 𝔽) :
    MvPolynomial (Fin S.NN) 𝔽 →+*
      MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)).comp
      (MvPolynomial.C : 𝔽 →+* MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽))
    (fun i : Fin S.NN =>
      if h : (i : ℕ) < S.m + (S.h + 1) then
        (MvPolynomial.C (MvPolynomial.X ⟨i, h⟩) :
          MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽))
      else
        (MvPolynomial.X ⟨(i : ℕ) - (S.m + (S.h + 1)), by
          have hi := i.isLt
          simp only [FrobSystem.NN] at hi
          omega⟩ : MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)))

private noncomputable def l6_baseCoeff (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin S.NN) 𝔽) (μ : Fin S.D →₀ ℕ) :
    MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 :=
  (l6_toBaseY S P).coeff μ

private lemma l6_toBaseY_X_base (S : FrobSystem 𝔽)
    (b : Fin (S.m + (S.h + 1))) :
    l6_toBaseY S (MvPolynomial.X (Fin.castAdd S.D b)) =
      (MvPolynomial.C (MvPolynomial.X b) :
        MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)) := by
  simp only [l6_toBaseY, MvPolynomial.eval₂Hom_X', Fin.val_castAdd]
  rw [dif_pos b.isLt]

private lemma l6_toBaseY_X_Y (S : FrobSystem 𝔽) (k : Fin S.D) :
    l6_toBaseY S (MvPolynomial.X (S.iY k)) =
      (MvPolynomial.X k :
        MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)) := by
  simp only [l6_toBaseY, MvPolynomial.eval₂Hom_X', FrobSystem.iY]
  have hnot : ¬ ((Fin.natAdd (S.m + (S.h + 1)) k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
    simp
  rw [dif_neg hnot]
  congr 1
  exact Fin.ext (by simp)

private lemma l6_toBaseY_monomial_coeff (S : FrobSystem 𝔽)
    (ν : Fin S.NN →₀ ℕ) (c : 𝔽) (μ : Fin S.D →₀ ℕ) :
    (l6_toBaseY S (MvPolynomial.monomial ν c)).coeff μ =
      if (∀ k : Fin S.D, ν (S.iY k) = μ k) then
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm
            (fun b : Fin (S.m + (S.h + 1)) => ν (Fin.castAdd S.D b))) c :
          MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
      else 0 := by
  classical
  let varMap : Fin S.NN → MvPolynomial (Fin S.D)
      (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) := fun i =>
    if h : (i : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (MvPolynomial.X ⟨i, h⟩)
    else
      MvPolynomial.X ⟨(i : ℕ) - (S.m + (S.h + 1)), by
        have hi := i.isLt
        simp only [FrobSystem.NN] at hi
        omega⟩
  let α : Fin (S.m + (S.h + 1)) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun b : Fin (S.m + (S.h + 1)) => ν (Fin.castAdd S.D b))
  let νY : Fin S.D →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun k : Fin S.D => ν (S.iY k))
  have hmono : l6_toBaseY S (MvPolynomial.monomial ν c) =
      MvPolynomial.C (MvPolynomial.C c) * ν.prod (fun i e => varMap i ^ e) := by
    dsimp only [l6_toBaseY]
    rw [MvPolynomial.eval₂Hom_monomial]
    rfl
  rw [hmono]
  have hprod : ν.prod (fun i e => varMap i ^ e) =
      ∏ i : Fin S.NN, varMap i ^ ν i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) (by
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  rw [hprod]
  have hsplit : (∏ i : Fin S.NN, varMap i ^ ν i) =
      (∏ b : Fin (S.m + (S.h + 1)),
        varMap (Fin.castAdd S.D b) ^ ν (Fin.castAdd S.D b)) *
      (∏ k : Fin S.D, varMap (S.iY k) ^ ν (S.iY k)) := by
    rw [Fin.prod_univ_add]
    simp only [FrobSystem.iY]
  rw [hsplit]
  have hvarY : ∀ k : Fin S.D, varMap (S.iY k) = MvPolynomial.X k := by
    intro k
    have hnot : ¬ ((S.iY k : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp [FrobSystem.iY]
    dsimp only [varMap]
    rw [dif_neg hnot]
    congr 1
    apply Fin.ext
    simp [FrobSystem.iY]
  have hvarBase : ∀ b : Fin (S.m + (S.h + 1)),
      varMap (Fin.castAdd S.D b) = MvPolynomial.C (MvPolynomial.X b) := by
    intro b
    have hpos : ((Fin.castAdd S.D b : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simpa using b.isLt
    dsimp only [varMap]
    rw [dif_pos hpos]
    congr 2
  have hYprod : (∏ k : Fin S.D, varMap (S.iY k) ^ ν (S.iY k)) =
      MvPolynomial.monomial νY (1 : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) := by
    rw [MvPolynomial.monomial_eq]
    simp only [map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hvarY k]
    rfl
  have hXprod : (∏ b : Fin (S.m + (S.h + 1)),
      varMap (Fin.castAdd S.D b) ^ ν (Fin.castAdd S.D b)) =
      MvPolynomial.C (MvPolynomial.monomial α (1 : 𝔽)) := by
    rw [MvPolynomial.monomial_eq]
    simp only [map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Finset.prod_congr rfl (fun b _ => by rw [hvarBase b])]
    simp_rw [← map_pow]
    rw [← map_prod (MvPolynomial.C :
      MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
        MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽))]
    congr 2
  rw [hXprod, hYprod]
  have hcombine :
      (MvPolynomial.C (MvPolynomial.C c) :
          MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)) *
        (MvPolynomial.C (MvPolynomial.monomial α (1 : 𝔽)) :
          MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)) =
        (MvPolynomial.C (MvPolynomial.monomial α c) :
          MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)) := by
    rw [← map_mul (MvPolynomial.C :
      MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
        MvPolynomial (Fin S.D) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽))]
    congr 1
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [← mul_assoc, hcombine]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases h : νY = μ
  · rw [if_pos h]
    have hpt : ∀ k : Fin S.D, ν (S.iY k) = μ k := by
      intro k
      have := congrArg (fun f : Fin S.D →₀ ℕ => f k) h
      simpa [νY] using this
    rw [if_pos hpt, mul_one]
  · rw [if_neg h]
    have hpt : ¬ (∀ k : Fin S.D, ν (S.iY k) = μ k) := by
      intro hpt
      apply h
      ext k
      simpa [νY] using hpt k
    rw [if_neg hpt, mul_zero]

private lemma l6_baseCoeff_totalDegree_le (S : FrobSystem 𝔽)
    (P : MvPolynomial (Fin S.NN) 𝔽) (μ : Fin S.D →₀ ℕ) :
    (l6_baseCoeff S P μ).totalDegree ≤ P.totalDegree := by
  classical
  have hsum : l6_toBaseY S P = ∑ ν ∈ P.support,
      l6_toBaseY S (MvPolynomial.monomial ν (P.coeff ν)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    exact map_sum (l6_toBaseY S) _ _
  have hcoeff : l6_baseCoeff S P μ = ∑ ν ∈ P.support,
      (l6_toBaseY S (MvPolynomial.monomial ν (P.coeff ν))).coeff μ := by
    dsimp only [l6_baseCoeff]
    rw [hsum, MvPolynomial.coeff_sum]
  rw [hcoeff]
  refine totalDegree_finsetSum_le fun ν hν => ?_
  rw [l6_toBaseY_monomial_coeff]
  split_ifs with h
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ (fun x => id) (fun _ => rfl)]
    change (∑ b : Fin (S.m + (S.h + 1)), ν (Fin.castAdd S.D b)) ≤ P.totalDegree
    calc (∑ b : Fin (S.m + (S.h + 1)), ν (Fin.castAdd S.D b))
        ≤ ∑ i : Fin S.NN, ν i := by
          have hsplit : (∑ i : Fin S.NN, ν i) =
              (∑ b : Fin (S.m + (S.h + 1)), ν (Fin.castAdd S.D b)) +
              (∑ k : Fin S.D, ν (Fin.natAdd (S.m + (S.h + 1)) k)) :=
            Fin.sum_univ_add (f := fun i : Fin S.NN => ν i)
          rw [hsplit]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => Nat.zero_le _)
      _ = ν.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ (fun x e => e) (fun _ => rfl)]
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hν
  · exact Nat.zero_le _

/-- Evaluation of the base coefficient polynomial at `(gaussC x, gaussVar)` gives the
corresponding coefficient of `l6_specPoly`. -/
private lemma l6_baseCoeff_spec (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (P : MvPolynomial (Fin S.NN) 𝔽) (μ : Fin S.D →₀ ℕ) :
    (l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
        (fun j => gaussVar M (S.h + 1) j) P).coeff μ =
      l6_baseToK S x (l6_baseCoeff S P μ) := by
  classical
  let baseEval : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →ₐ[𝔽] GaussCompletion M (S.h + 1) :=
    MvPolynomial.aeval (R := 𝔽)
      (fun i : Fin (S.m + (S.h + 1)) =>
        Fin.addCases (fun j : Fin S.m => gaussC M (S.h + 1) (x j))
          (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) i)
  have hmap : l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
      (fun j => gaussVar M (S.h + 1) j) P =
      MvPolynomial.map baseEval.toRingHom (l6_toBaseY S P) := by
    let ψ : Fin S.NN → MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) := fun i =>
      if h : (i : ℕ) < S.m + (S.h + 1) then
        MvPolynomial.C (l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) i)
      else
        MvPolynomial.X ⟨(i : ℕ) - (S.m + (S.h + 1)), by
          have hi := i.isLt
          simp only [FrobSystem.NN] at hi
          omega⟩
    have hspec : l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
        (fun j => gaussVar M (S.h + 1) j) P =
        MvPolynomial.aeval (R := 𝔽) ψ P := rfl
    rw [hspec]
    have hcomp : (MvPolynomial.aeval (R := 𝔽) ψ).toRingHom =
        (MvPolynomial.map baseEval.toRingHom).comp (l6_toBaseY S) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change MvPolynomial.aeval (R := 𝔽) ψ (MvPolynomial.C c) =
          MvPolynomial.map baseEval.toRingHom (l6_toBaseY S (MvPolynomial.C c))
        simp only [MvPolynomial.aeval_C, l6_toBaseY, MvPolynomial.eval₂Hom_C,
          RingHom.comp_apply, MvPolynomial.map_C]
        rw [IsScalarTower.algebraMap_apply 𝔽 (GaussCompletion M (S.h + 1))
          (MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))), MvPolynomial.algebraMap_eq]
        congr 1
        change algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
          baseEval (MvPolynomial.C c)
        rw [MvPolynomial.aeval_C]
      · intro i
        refine Fin.addCases (fun b => ?_) (fun k => ?_) i
        · change MvPolynomial.aeval (R := 𝔽) ψ (MvPolynomial.X (Fin.castAdd S.D b)) =
            MvPolynomial.map baseEval.toRingHom
              (l6_toBaseY S (MvPolynomial.X (Fin.castAdd S.D b)))
          rw [MvPolynomial.aeval_X, l6_toBaseY_X_base, MvPolynomial.map_C]
          have hψ : ψ (Fin.castAdd S.D b) = MvPolynomial.C
              (l6_pt (fun i => gaussC M (S.h + 1) (x i))
                (fun j => gaussVar M (S.h + 1) j)
                (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1)))
                (Fin.castAdd S.D b)) := by
            have hb : ((Fin.castAdd S.D b : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
              simpa using b.isLt
            dsimp only [ψ]
            rw [dif_pos hb]
          rw [hψ]
          congr 1
          have hbe : baseEval.toRingHom (MvPolynomial.X b) =
              Fin.addCases (fun j : Fin S.m => gaussC M (S.h + 1) (x j))
                (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) b := by
            change baseEval (MvPolynomial.X b) = _
            dsimp only [baseEval]
            rw [MvPolynomial.aeval_X]
          rw [hbe]
          refine Fin.addCases (fun j => ?_) (fun t => ?_) b
          · rw [Fin.addCases_left]
            change l6_pt (fun i => gaussC M (S.h + 1) (x i))
              (fun j => gaussVar M (S.h + 1) j)
              (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1)))
              (Fin.castAdd S.D (Fin.castAdd (S.h + 1) j)) =
              gaussC M (S.h + 1) (x j)
            rw [show Fin.castAdd S.D (Fin.castAdd (S.h + 1) j) = S.ix j from rfl,
              l6_pt_ix]
          · rw [Fin.addCases_right]
            change l6_pt (fun i => gaussC M (S.h + 1) (x i))
              (fun j => gaussVar M (S.h + 1) j)
              (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1)))
              (Fin.castAdd S.D (Fin.natAdd S.m t)) =
              gaussVar M (S.h + 1) t
            rw [show Fin.castAdd S.D (Fin.natAdd S.m t) = S.itz t from rfl,
              l6_pt_itz]
        · change MvPolynomial.aeval (R := 𝔽) ψ (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) k)) =
            MvPolynomial.map baseEval.toRingHom
              (l6_toBaseY S (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) k)))
          rw [show Fin.natAdd (S.m + (S.h + 1)) k = S.iY k from rfl,
            l6_toBaseY_X_Y, MvPolynomial.map_X, MvPolynomial.aeval_X]
          have hnot : ¬ (((S.iY k : Fin S.NN) : ℕ)) < S.m + (S.h + 1) := by
            simp [FrobSystem.iY]
          dsimp only [ψ]
          rw [dif_neg hnot]
          congr 1
          apply Fin.ext
          simp [FrobSystem.iY]
    have := DFunLike.congr_fun hcomp P
    simpa using this
  rw [hmap]
  have hcoeff_map : (MvPolynomial.map baseEval.toRingHom (l6_toBaseY S P)).coeff μ =
      baseEval.toRingHom ((l6_toBaseY S P).coeff μ) := by
    exact MvPolynomial.coeff_map (f := baseEval.toRingHom) (l6_toBaseY S P) μ
  rw [hcoeff_map]
  rfl

/-- Compatibility of base coefficients with the quotient map to the coordinate ring of `V`. -/
private lemma l6_baseCoeff_toB (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (P : MvPolynomial (Fin S.NN) 𝔽) (μ : Fin S.D →₀ ℕ) :
    (l5a1e_toB S V P).coeff μ = l5a1e_baseMap S V (l6_baseCoeff S P μ) := by
  classical
  let baseMap : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+* l5a1e_B S V :=
    (l5a1e_baseMap S V).toRingHom
  have hmap : l5a1e_toB S V P =
      MvPolynomial.map baseMap (l6_toBaseY S P) := by
    have hcomp : (l5a1e_toB S V).toRingHom =
        (MvPolynomial.map baseMap).comp (l6_toBaseY S) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change l5a1e_toB S V (MvPolynomial.C c) =
          MvPolynomial.map baseMap (l6_toBaseY S (MvPolynomial.C c))
        simp only [l5a1e_toB, MvPolynomial.aeval_C, l6_toBaseY, MvPolynomial.eval₂Hom_C,
          RingHom.comp_apply, MvPolynomial.map_C]
        rw [IsScalarTower.algebraMap_apply 𝔽 (l5a1e_B S V)
          (MvPolynomial (Fin S.D) (l5a1e_B S V)), MvPolynomial.algebraMap_eq]
        congr 1
        change algebraMap 𝔽 (l5a1e_B S V) c =
          baseMap (algebraMap 𝔽 (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) c)
        exact ((l5a1e_baseMap S V).commutes c).symm
      · intro i
        refine Fin.addCases (fun b => ?_) (fun k => ?_) i
        · change l5a1e_toB S V (MvPolynomial.X (Fin.castAdd S.D b)) =
            MvPolynomial.map baseMap (l6_toBaseY S (MvPolynomial.X (Fin.castAdd S.D b)))
          rw [l5a1e_toB_X_base, l6_toBaseY_X_base, MvPolynomial.map_C]
          rfl
        · change l5a1e_toB S V (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) k)) =
            MvPolynomial.map baseMap
              (l6_toBaseY S (MvPolynomial.X (Fin.natAdd (S.m + (S.h + 1)) k)))
          rw [show Fin.natAdd (S.m + (S.h + 1)) k = S.iY k from rfl,
            l5a1e_toB_X_Y, l6_toBaseY_X_Y, MvPolynomial.map_X]
    exact DFunLike.congr_fun hcomp P
  rw [hmap, MvPolynomial.coeff_map]
  rfl

private lemma l6_pivot_minor_step (S : FrobSystem 𝔽) (V : Set (Fin S.m → M))
    (W : Set (Fin S.NN → M)) (hV : Var.IsIrredOver 𝔽 M V)
    {μ J H n : ℕ} {P : Fin n → MvPolynomial (Fin S.NN) 𝔽}
    (hdata : IsVerticalData S V W μ J H n P)
    {D : ℕ} (hD : ∀ j, (P j).totalDegree ≤ D) :
    ∃ (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
      (cols : Fin n → (Fin S.D →₀ ℕ)),
      φ.totalDegree ≤ n * D ∧
      (∀ x : Fin S.m → M, l6_pivotDet S x P cols = l6_baseToK S x φ) ∧
      ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ∧
        MvPolynomial.aeval (R := 𝔽) w
          (MvPolynomial.rename (Fin.castAdd S.D) φ) ≠ 0 := by
  classical
  haveI hIprime : (vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  haveI hAdom : IsDomain (l5a1e_A S V) := Ideal.Quotient.isDomain _
  haveI hBdom : IsDomain (l5a1e_B S V) := inferInstance
  have hli := l5a1_indep_toK S hV hdata.indep
  let K0 := FractionRing (l5a1e_B S V)
  let Ssupp : Finset (Fin S.D →₀ ℕ) :=
    Finset.univ.biUnion fun j : Fin n => (l5a1e_toK S V (P j)).support
  let colsT := {μ : Fin S.D →₀ ℕ // μ ∈ Ssupp}
  let colEquiv : colsT ≃ Fin (Fintype.card colsT) := Fintype.equivFin colsT
  let A : Matrix (Fin n) (Fin (Fintype.card colsT)) K0 := Matrix.of fun j b =>
    (l5a1e_toK S V (P j)).coeff (colEquiv.symm b).1
  have hliA : LinearIndependent K0 (fun j => A.row j) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    ext μ
    by_cases hμ : μ ∈ Ssupp
    · let idx : colsT := ⟨μ, hμ⟩
      let b : Fin (Fintype.card colsT) := colEquiv idx
      have hval : (∑ j : Fin n, c j • A.row j) b = 0 := by
        rw [hc]; rfl
      have hsum : (∑ j : Fin n, c j • A.row j) b =
          ∑ j : Fin n, c j * (l5a1e_toK S V (P j)).coeff μ := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        change (l5a1e_toK S V (P j)).coeff (colEquiv.symm b).1 =
          (l5a1e_toK S V (P j)).coeff μ
        rw [show (colEquiv.symm b).1 = μ from by simp [b, idx]]
      rw [MvPolynomial.coeff_sum]
      calc (∑ j : Fin n, (c j • l5a1e_toK S V (P j)).coeff μ)
          = ∑ j : Fin n, c j * (l5a1e_toK S V (P j)).coeff μ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [MvPolynomial.coeff_smul, smul_eq_mul]
        _ = 0 := by rw [← hsum]; exact hval
    · have hzero : ∀ j : Fin n, (l5a1e_toK S V (P j)).coeff μ = 0 := by
        intro j
        apply MvPolynomial.notMem_support_iff.mp
        intro hmem
        exact hμ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.coeff_smul, hzero j, smul_zero]
  have hrank : A.rank = n := by
    rw [LinearIndependent.rank_matrix hliA]
    simp
  obtain ⟨R0, C0, hdet0, hspan⟩ := Var.exists_nonzero_maximal_minor A
  let castToRank : Fin n → Fin A.rank := Fin.cast hrank.symm
  let Rfin : Fin n → Fin n := fun i => R0 (castToRank i)
  have hRinj : Function.Injective Rfin := by
    intro i j hij
    exact Fin.cast_injective hrank.symm (R0.injective hij)
  have hRsurj : Function.Surjective Rfin := Finite.surjective_of_injective hRinj
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective Rfin ⟨hRinj, hRsurj⟩
  let colsK : Fin n → Fin (Fintype.card colsT) := fun b => C0 (castToRank b)
  let Bfull : Matrix (Fin n) (Fin n) K0 := Matrix.of fun i b => A i (colsK b)
  let Bsub : Matrix (Fin A.rank) (Fin A.rank) K0 := A.submatrix R0 C0
  have hdetBfull : Bfull.det ≠ 0 := by
    have hdetBsub : Bsub.det ≠ 0 := by simpa [Bsub] using hdet0
    let e : Fin n ≃ Fin A.rank := finCongr hrank.symm
    have heq : Bsub.submatrix e e = Bfull.submatrix σ id := by
      ext i b
      rfl
    have h1 : (Bsub.submatrix e e).det = Bsub.det :=
      Matrix.det_submatrix_equiv_self e Bsub
    have h2 : (Bfull.submatrix σ id).det = ((Equiv.Perm.sign σ : ℤ) : K0) * Bfull.det :=
      Matrix.det_permute σ Bfull
    have hdeteq : Bsub.det = ((Equiv.Perm.sign σ : ℤ) : K0) * Bfull.det := by
      rw [← h1, heq, h2]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : K0) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · have h1 : (Equiv.Perm.sign σ : ℤ) = 1 := by rw [h]; rfl
        rw [h1]; simp
      · have h1 : (Equiv.Perm.sign σ : ℤ) = -1 := by rw [h]; rfl
        rw [h1]; simp
    intro h0
    apply hdetBsub
    rw [hdeteq, h0, mul_zero]
  let cols : Fin n → (Fin S.D →₀ ℕ) := fun b => (colEquiv.symm (colsK b)).1
  have hdetK : (Matrix.of fun i b : Fin n =>
      (l5a1e_toK S V (P i)).coeff (cols b)).det ≠ 0 := by
    simpa [Bfull, A, colsK, cols] using hdetBfull
  -- lift the determinant to the coordinate ring and base polynomial
  let MbaseB : Matrix (Fin n) (Fin n) (l5a1e_B S V) :=
    Matrix.of fun i b => (l5a1e_toB S V (P i)).coeff (cols b)
  let fK0 : l5a1e_B S V →+* K0 := algebraMap (l5a1e_B S V) K0
  have hmapmat : fK0.mapMatrix MbaseB = Matrix.of fun i b : Fin n =>
      (l5a1e_toK S V (P i)).coeff (cols b) := by
    ext i b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MbaseB, fK0]
    rw [l5a1e_toK_eq_map_toB]
    rw [MvPolynomial.coeff_map]
  have hdetB0 : MbaseB.det ≠ 0 := by
    have hfdet : fK0 MbaseB.det = (Matrix.of fun i b : Fin n =>
        (l5a1e_toK S V (P i)).coeff (cols b)).det := by
      have hf := RingHom.map_det fK0 MbaseB
      rw [hmapmat] at hf
      simpa using hf
    have hne : fK0 MbaseB.det ≠ 0 := by rw [hfdet]; exact hdetK
    intro h0; exact hne (by rw [h0, map_zero])
  let φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 :=
    Matrix.det (Matrix.of fun i b : Fin n => l6_baseCoeff S (P i) (cols b))
  have hbaseMapφ : l5a1e_baseMap S V φ = MbaseB.det := by
    let baseMat : Matrix (Fin n) (Fin n)
        (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :=
      Matrix.of fun i b => l6_baseCoeff S (P i) (cols b)
    have hmapb : baseMat.map (l5a1e_baseMap S V).toRingHom = MbaseB := by
      ext i b
      simp only [Matrix.map_apply, Matrix.of_apply, baseMat, MbaseB]
      rw [l6_baseCoeff_toB]
      rfl
    have hmd : (l5a1e_baseMap S V).toRingHom baseMat.det =
        (baseMat.map (l5a1e_baseMap S V).toRingHom).det :=
      RingHom.map_det (S := l5a1e_B S V) (l5a1e_baseMap S V).toRingHom baseMat
    rw [hmapb] at hmd
    exact hmd
  have hpne : l5a1e_baseMap S V φ ≠ 0 := by
    rw [hbaseMapφ]; exact hdetB0
  obtain ⟨w, hwV, hwne⟩ := l5a1e_exists_point_of_baseMap_ne_zero S hV φ hpne
  refine ⟨φ, cols, ?_, ?_, ⟨w, hwV, hwne⟩⟩
  · exact totalDegree_det_le_vert _ (fun i j =>
      (l6_baseCoeff_totalDegree_le S (P i) (cols j)).trans (hD i))
  · intro x
    let baseEval : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →ₐ[𝔽]
        GaussCompletion M (S.h + 1) :=
      MvPolynomial.aeval (R := 𝔽)
        (fun i : Fin (S.m + (S.h + 1)) =>
          Fin.addCases (fun j : Fin S.m => gaussC M (S.h + 1) (x j))
            (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) i)
    let Nbase : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :=
      Matrix.of fun i b => l6_baseCoeff S (P i) (cols b)
    let NK : Matrix (Fin n) (Fin n) (GaussCompletion M (S.h + 1)) :=
      Matrix.of fun i b =>
        (l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j) (P i)).coeff (cols b)
    have hmapN : baseEval.toRingHom.mapMatrix Nbase = NK := by
      ext i b
      simp only [RingHom.mapMatrix_apply, Matrix.of_apply, Nbase, NK]
      change baseEval.toRingHom (l6_baseCoeff S (P i) (cols b)) =
        (l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j) (P i)).coeff (cols b)
      rw [show baseEval.toRingHom (l6_baseCoeff S (P i) (cols b)) =
          l6_baseToK S x (l6_baseCoeff S (P i) (cols b)) from rfl]
      exact (l6_baseCoeff_spec S x (P i) (cols b)).symm
    have hmapdet : baseEval.toRingHom Nbase.det = NK.det :=
      (RingHom.map_det baseEval.toRingHom Nbase).trans (congrArg Matrix.det hmapN)
    have hφeq : baseEval.toRingHom φ = baseEval φ := rfl
    rw [hφeq] at hmapdet
    change l6_pivotDet S x P cols = l6_baseToK S x φ
    have hNK : l6_pivotDet S x P cols = NK.det := by
      dsimp only [l6_pivotDet, NK]
      rfl
    calc l6_pivotDet S x P cols
        = NK.det := hNK
      _ = baseEval φ := hmapdet.symm
      _ = l6_baseToK S x φ := rfl

/-- L6-b helper (i): pivot minor of the `Z`-coefficient matrix. From `IsVerticalData.indep`
there are `n ℓ × n ℓ` monomial columns and a base polynomial `φ_ℓ` of polynomially bounded
degree, nonzero on `V ℓ`, whose evaluation is the determinant of the specialized coefficient
matrix at every `x`. -/
theorem l6_pivot_minor
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ)) :
    ∃ (φ : ℕ → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
      (cols : ∀ ℓ, Fin (n ℓ) → (Fin S.D →₀ ℕ)),
      (∃ C : ℕ, ∀ᶠ ℓ in (𝒰 : Filter ℕ), (φ ℓ).totalDegree ≤ ℓ ^ C) ∧
      (∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x : Fin S.m → M,
        l6_pivotDet S x (P ℓ) (cols ℓ) = l6_baseToK S x (φ ℓ)) ∧
      (∀ᶠ ℓ in (𝒰 : Filter ℕ),
        ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ℓ ∧
          MvPolynomial.aeval (R := 𝔽) w
            (MvPolynomial.rename (Fin.castAdd S.D) (φ ℓ)) ≠ 0) := by
  classical
  obtain ⟨CD, hCD⟩ := hP
  obtain ⟨Cn, hCn⟩ := hn
  have hkey : ∀ ℓ : ℕ, ∃ (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
      (cols : Fin (n ℓ) → (Fin S.D →₀ ℕ)),
      (Var.IsIrredOver 𝔽 M (V ℓ) ∧
          IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ) →
        φ.totalDegree ≤ n ℓ * (Finset.univ.sup fun j => (P ℓ j).totalDegree) ∧
        (∀ x : Fin S.m → M, l6_pivotDet S x (P ℓ) cols = l6_baseToK S x φ) ∧
        ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ℓ ∧
          MvPolynomial.aeval (R := 𝔽) w
            (MvPolynomial.rename (Fin.castAdd S.D) φ) ≠ 0) := by
    intro ℓ
    by_cases h : Var.IsIrredOver 𝔽 M (V ℓ) ∧
        IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ)
    · obtain ⟨φ, cols, hdeg, hdet, hwit⟩ :=
        l6_pivot_minor_step S (V ℓ) (W ℓ) h.1 h.2
          (D := Finset.univ.sup fun j => (P ℓ j).totalDegree)
          (fun j => Finset.le_sup (s := Finset.univ) (f := fun k => (P ℓ k).totalDegree) (Finset.mem_univ j))
      exact ⟨φ, cols, fun _ => ⟨hdeg, hdet, hwit⟩⟩
    · exact ⟨0, fun _ => 0, fun hc => absurd hc h⟩
  choose φ cols hprop using hkey
  refine ⟨φ, cols, ?_, ?_, ?_⟩
  · refine ⟨Cn + CD, ?_⟩
    filter_upwards [H'.V_loci.irred, hvert, hCn, hCD] with ℓ hVℓ hvertℓ hnℓ hDℓ
    have hp := hprop ℓ ⟨hVℓ, hvertℓ⟩
    calc (φ ℓ).totalDegree
        ≤ n ℓ * (Finset.univ.sup fun j => (P ℓ j).totalDegree) := hp.1
      _ ≤ ℓ ^ Cn * ℓ ^ CD := Nat.mul_le_mul hnℓ hDℓ
      _ = ℓ ^ (Cn + CD) := by rw [pow_add]
  · filter_upwards [H'.V_loci.irred, hvert] with ℓ hVℓ hvertℓ
    exact (hprop ℓ ⟨hVℓ, hvertℓ⟩).2.1
  · filter_upwards [H'.V_loci.irred, hvert] with ℓ hVℓ hvertℓ
    exact (hprop ℓ ⟨hVℓ, hvertℓ⟩).2.2

/-- The matrix `A(x,t)` of the Frobenius system evaluated at `x`, as an element of the
Gauss completion in `(t,z)`. -/
noncomputable def l6_Ab (S : FrobSystem 𝔽) (x : Fin S.m → M) :
    Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)) :=
  Matrix.of fun i k =>
    gaussPoly M (S.h + 1)
      (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
        (MvPolynomial.X (0 : Fin (S.h + 1))) (S.A i k))

/-- The vector `b(x,t)` of the Frobenius system evaluated at `x`, as an element of the
Gauss completion in `(t,z)`. -/
noncomputable def l6_bvec (S : FrobSystem 𝔽) (x : Fin S.m → M) :
    Fin S.D → GaussCompletion M (S.h + 1) :=
  fun i => gaussPoly M (S.h + 1)
    (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
      (MvPolynomial.X (0 : Fin (S.h + 1))) (S.b i))

/-- The affine substitution `Z_i ↦ ∑_k M_{i k} Z_k + c_i` on `Z`-polynomials over `𝒦`. -/
noncomputable def l6_affineSubst (S : FrobSystem 𝔽)
    (Mmat : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)))
    (c : Fin S.D → GaussCompletion M (S.h + 1))
    (Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) :
    MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
  MvPolynomial.aeval (R := GaussCompletion M (S.h + 1))
    (fun i : Fin S.D =>
      (∑ k : Fin S.D, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) +
        MvPolynomial.C (c i)) Q

/-- Split a base polynomial in `(x,t,z)` into a polynomial in the `(t,z)` variables whose
coefficients are polynomials in the `x` variables. -/
noncomputable def l6_splitXT (S : FrobSystem 𝔽) :
    MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : MvPolynomial (Fin S.m) 𝔽 →+*
      MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)).comp
      (MvPolynomial.C : 𝔽 →+* MvPolynomial (Fin S.m) 𝔽))
    (fun i : Fin (S.m + (S.h + 1)) =>
      if h : (i : ℕ) < S.m then
        (MvPolynomial.C (MvPolynomial.X ⟨i, h⟩) :
          MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽))
      else
        (MvPolynomial.X ⟨(i : ℕ) - S.m, by
          have hi := i.isLt
          omega⟩ : MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)))

/-- The `x`-coefficient polynomial of `φ` at the `(t,z)`-monomial `α`. -/
private noncomputable def l6_xCoeff (S : FrobSystem 𝔽)
    (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (α : Fin (S.h + 1) →₀ ℕ) : MvPolynomial (Fin S.m) 𝔽 :=
  (l6_splitXT S φ).coeff α

private lemma l6_splitXT_C (S : FrobSystem 𝔽) (c : 𝔽) :
    l6_splitXT S (MvPolynomial.C c) =
      (MvPolynomial.C (MvPolynomial.C c) :
        MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)) := by
  simp only [l6_splitXT, MvPolynomial.eval₂Hom_C]
  rfl

private lemma l6_splitXT_X_x (S : FrobSystem 𝔽) (i : Fin S.m) :
    l6_splitXT S (MvPolynomial.X (Fin.castAdd (S.h + 1) i)) =
      (MvPolynomial.C (MvPolynomial.X i) :
        MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)) := by
  simp only [l6_splitXT, MvPolynomial.eval₂Hom_X']
  have hlt : ((Fin.castAdd (S.h + 1) i : Fin (S.m + (S.h + 1))) : ℕ) < S.m := by
    simpa using i.isLt
  rw [dif_pos hlt]
  congr 2

private lemma l6_splitXT_X_tz (S : FrobSystem 𝔽) (t : Fin (S.h + 1)) :
    l6_splitXT S (MvPolynomial.X (Fin.natAdd S.m t)) =
      (MvPolynomial.X t :
        MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)) := by
  simp only [l6_splitXT, MvPolynomial.eval₂Hom_X']
  have hnot : ¬ ((Fin.natAdd S.m t : Fin (S.m + (S.h + 1))) : ℕ) < S.m := by simp
  rw [dif_neg hnot]
  congr 1
  apply Fin.ext
  simp

private lemma l6_splitXT_monomial_coeff (S : FrobSystem 𝔽)
    (ν : Fin (S.m + (S.h + 1)) →₀ ℕ) (c : 𝔽) (α : Fin (S.h + 1) →₀ ℕ) :
    (l6_splitXT S (MvPolynomial.monomial ν c)).coeff α =
      if (∀ t : Fin (S.h + 1), ν (Fin.natAdd S.m t) = α t) then
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm
            (fun i : Fin S.m => ν (Fin.castAdd (S.h + 1) i))) c :
          MvPolynomial (Fin S.m) 𝔽)
      else 0 := by
  classical
  let varMap : Fin (S.m + (S.h + 1)) → MvPolynomial (Fin (S.h + 1))
      (MvPolynomial (Fin S.m) 𝔽) := fun i =>
    if h : (i : ℕ) < S.m then
      MvPolynomial.C (MvPolynomial.X ⟨i, h⟩)
    else
      MvPolynomial.X ⟨(i : ℕ) - S.m, by
        have hi := i.isLt
        omega⟩
  let β : Fin S.m →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i : Fin S.m => ν (Fin.castAdd (S.h + 1) i))
  let νz : Fin (S.h + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun t : Fin (S.h + 1) => ν (Fin.natAdd S.m t))
  have hmono : l6_splitXT S (MvPolynomial.monomial ν c) =
      MvPolynomial.C (MvPolynomial.C c) * ν.prod (fun i e => varMap i ^ e) := by
    dsimp only [l6_splitXT]
    rw [MvPolynomial.eval₂Hom_monomial]
    rfl
  rw [hmono]
  have hprod : ν.prod (fun i e => varMap i ^ e) =
      ∏ i : Fin (S.m + (S.h + 1)), varMap i ^ ν i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) (by
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  rw [hprod]
  have hsplit : (∏ i : Fin (S.m + (S.h + 1)), varMap i ^ ν i) =
      (∏ i : Fin S.m, varMap (Fin.castAdd (S.h + 1) i) ^ ν (Fin.castAdd (S.h + 1) i)) *
      (∏ t : Fin (S.h + 1), varMap (Fin.natAdd S.m t) ^ ν (Fin.natAdd S.m t)) := by
    rw [Fin.prod_univ_add]
  rw [hsplit]
  have hvarX : ∀ i : Fin S.m, varMap (Fin.castAdd (S.h + 1) i) =
      MvPolynomial.C (MvPolynomial.X i) := by
    intro i
    have hpos : ((Fin.castAdd (S.h + 1) i : Fin (S.m + (S.h + 1))) : ℕ) < S.m := by
      simpa using i.isLt
    dsimp only [varMap]
    rw [dif_pos hpos]
    congr 2
  have hvarZ : ∀ t : Fin (S.h + 1), varMap (Fin.natAdd S.m t) =
      MvPolynomial.X t := by
    intro t
    have hnot : ¬ ((Fin.natAdd S.m t : Fin (S.m + (S.h + 1))) : ℕ) < S.m := by simp
    dsimp only [varMap]
    rw [dif_neg hnot]
    congr 1
    apply Fin.ext
    simp
  have hZprod : (∏ t : Fin (S.h + 1), varMap (Fin.natAdd S.m t) ^ ν (Fin.natAdd S.m t)) =
      MvPolynomial.monomial νz (1 : MvPolynomial (Fin S.m) 𝔽) := by
    rw [MvPolynomial.monomial_eq]
    simp only [map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hvarZ t]
    rfl
  have hXprod : (∏ i : Fin S.m,
      varMap (Fin.castAdd (S.h + 1) i) ^ ν (Fin.castAdd (S.h + 1) i)) =
      MvPolynomial.C (MvPolynomial.monomial β (1 : 𝔽)) := by
    rw [MvPolynomial.monomial_eq]
    simp only [map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Finset.prod_congr rfl (fun i _ => by rw [hvarX i])]
    simp_rw [← map_pow]
    rw [← map_prod (MvPolynomial.C :
      MvPolynomial (Fin S.m) 𝔽 →+*
        MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽))]
    congr 2
  rw [hXprod, hZprod]
  have hcombine :
      (MvPolynomial.C (MvPolynomial.C c) :
          MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)) *
        (MvPolynomial.C (MvPolynomial.monomial β (1 : 𝔽)) :
          MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)) =
        (MvPolynomial.C (MvPolynomial.monomial β c) :
          MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽)) := by
    rw [← map_mul (MvPolynomial.C :
      MvPolynomial (Fin S.m) 𝔽 →+*
        MvPolynomial (Fin (S.h + 1)) (MvPolynomial (Fin S.m) 𝔽))]
    congr 1
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [← mul_assoc, hcombine]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases h : νz = α
  · rw [if_pos h]
    have hpt : ∀ t : Fin (S.h + 1), ν (Fin.natAdd S.m t) = α t := by
      intro t
      have := congrArg (fun f : Fin (S.h + 1) →₀ ℕ => f t) h
      simpa [νz] using this
    rw [if_pos hpt, mul_one]
  · rw [if_neg h]
    have hpt : ¬ (∀ t : Fin (S.h + 1), ν (Fin.natAdd S.m t) = α t) := by
      intro hpt
      apply h
      ext t
      have := hpt t
      simpa [νz] using this
    rw [if_neg hpt, mul_zero]

/-- Coefficient degree bound for the `x`-coefficients of a split base polynomial. -/
private lemma l6_xCoeff_totalDegree_le (S : FrobSystem 𝔽)
    (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) (α : Fin (S.h + 1) →₀ ℕ) :
    (l6_xCoeff S φ α).totalDegree ≤ φ.totalDegree := by
  classical
  have hsum : l6_splitXT S φ = ∑ ν ∈ φ.support,
      l6_splitXT S (MvPolynomial.monomial ν (φ.coeff ν)) := by
    conv_lhs => rw [MvPolynomial.as_sum φ]
    exact map_sum (l6_splitXT S) _ _
  have hcoeff : l6_xCoeff S φ α = ∑ ν ∈ φ.support,
      (l6_splitXT S (MvPolynomial.monomial ν (φ.coeff ν))).coeff α := by
    dsimp only [l6_xCoeff]
    rw [hsum, MvPolynomial.coeff_sum]
  rw [hcoeff]
  refine totalDegree_finsetSum_le fun ν hν => ?_
  rw [l6_splitXT_monomial_coeff]
  split_ifs with h
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ (fun x => id) (fun _ => rfl)]
    change (∑ i : Fin S.m, ν (Fin.castAdd (S.h + 1) i)) ≤ φ.totalDegree
    calc (∑ i : Fin S.m, ν (Fin.castAdd (S.h + 1) i))
        ≤ ∑ b : Fin (S.m + (S.h + 1)), ν b := by
          have hsplit : (∑ b : Fin (S.m + (S.h + 1)), ν b) =
              (∑ i : Fin S.m, ν (Fin.castAdd (S.h + 1) i)) +
              (∑ t : Fin (S.h + 1), ν (Fin.natAdd S.m t)) :=
            Fin.sum_univ_add (f := fun b : Fin (S.m + (S.h + 1)) => ν b)
          rw [hsplit]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => Nat.zero_le _)
      _ = ν.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ (fun x e => e) (fun _ => rfl)]
      _ ≤ φ.totalDegree := MvPolynomial.le_totalDegree hν
  · exact Nat.zero_le _

private lemma l6_baseToK_eq_gaussPoly_split (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    l6_baseToK S x φ =
      gaussPoly M (S.h + 1)
        (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom (l6_splitXT S φ)) := by
  classical
  let pt : Fin (S.m + (S.h + 1)) → GaussCompletion M (S.h + 1) :=
    fun i => Fin.addCases (fun j : Fin S.m => gaussC M (S.h + 1) (x j))
      (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) i
  let Lmap : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      GaussCompletion M (S.h + 1) :=
    (MvPolynomial.aeval (R := 𝔽) pt).toRingHom
  let Rmap : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+*
      GaussCompletion M (S.h + 1) :=
    (gaussPoly M (S.h + 1)).comp
      ((MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom).comp
        (l6_splitXT S))
  have hLR : Lmap = Rmap := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : Lmap (MvPolynomial.C c) = algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c := by
        dsimp only [Lmap]
        change MvPolynomial.aeval (R := 𝔽) pt (MvPolynomial.C c) = _
        rw [MvPolynomial.aeval_C]
      have h2 : Rmap (MvPolynomial.C c) = algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c := by
        dsimp only [Rmap]
        change gaussPoly M (S.h + 1)
          (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
            (l6_splitXT S (MvPolynomial.C c))) = _
        rw [l6_splitXT_C, MvPolynomial.map_C]
        change gaussPoly M (S.h + 1)
          (MvPolynomial.C ((MvPolynomial.aeval (R := 𝔽) x).toRingHom
            (MvPolynomial.C c))) = _
        have hx : (MvPolynomial.aeval (R := 𝔽) x).toRingHom (MvPolynomial.C c) =
            algebraMap 𝔽 M c := by
          change MvPolynomial.aeval (R := 𝔽) x (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C]
        rw [hx]
        rfl
      exact h1.trans h2.symm
    · intro i
      refine Fin.addCases (fun j => ?_) (fun t => ?_) i
      · have h1 : Lmap (MvPolynomial.X (Fin.castAdd (S.h + 1) j)) =
            gaussC M (S.h + 1) (x j) := by
          dsimp only [Lmap]
          change MvPolynomial.aeval (R := 𝔽) pt
            (MvPolynomial.X (Fin.castAdd (S.h + 1) j)) = _
          rw [MvPolynomial.aeval_X]
          simp only [pt, Fin.addCases_left]
        have h2 : Rmap (MvPolynomial.X (Fin.castAdd (S.h + 1) j)) =
            gaussC M (S.h + 1) (x j) := by
          dsimp only [Rmap]
          change gaussPoly M (S.h + 1)
            (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
              (l6_splitXT S (MvPolynomial.X (Fin.castAdd (S.h + 1) j)))) = _
          rw [l6_splitXT_X_x, MvPolynomial.map_C]
          change gaussPoly M (S.h + 1)
            (MvPolynomial.C ((MvPolynomial.aeval (R := 𝔽) x).toRingHom
              (MvPolynomial.X j))) = _
          have hx : (MvPolynomial.aeval (R := 𝔽) x).toRingHom (MvPolynomial.X j) =
              x j := by
            change MvPolynomial.aeval (R := 𝔽) x (MvPolynomial.X j) = _
            rw [MvPolynomial.aeval_X]
          rw [hx]
          rfl
        exact h1.trans h2.symm
      · have h1 : Lmap (MvPolynomial.X (Fin.natAdd S.m t)) =
            gaussVar M (S.h + 1) t := by
          dsimp only [Lmap]
          change MvPolynomial.aeval (R := 𝔽) pt
            (MvPolynomial.X (Fin.natAdd S.m t)) = _
          rw [MvPolynomial.aeval_X]
          simp only [pt, Fin.addCases_right]
        have h2 : Rmap (MvPolynomial.X (Fin.natAdd S.m t)) =
            gaussVar M (S.h + 1) t := by
          dsimp only [Rmap]
          change gaussPoly M (S.h + 1)
            (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
              (l6_splitXT S (MvPolynomial.X (Fin.natAdd S.m t)))) = _
          rw [l6_splitXT_X_tz, MvPolynomial.map_X]
          rfl
        exact h1.trans h2.symm
  exact DFunLike.congr_fun hLR φ

private lemma l6_aeval_rename_castAdd_split (S : FrobSystem 𝔽) (w : Fin S.NN → M)
    (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    MvPolynomial.aeval (R := 𝔽) w (MvPolynomial.rename (Fin.castAdd S.D) φ) =
      MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))
        (MvPolynomial.map
          (MvPolynomial.aeval (R := 𝔽) (fun i : Fin S.m => w (S.ix i))).toRingHom
          (l6_splitXT S φ)) := by
  classical
  let xw : Fin S.m → M := fun i => w (S.ix i)
  let Lmap : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+* M :=
    ((MvPolynomial.aeval (R := 𝔽) w).toRingHom).comp
      (MvPolynomial.rename (Fin.castAdd S.D)).toRingHom
  let Rmap : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+* M :=
    (MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))).comp
      ((MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) xw).toRingHom).comp
        (l6_splitXT S))
  have hLR : Lmap = Rmap := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : Lmap (MvPolynomial.C c) = algebraMap 𝔽 M c := by
        dsimp only [Lmap]
        change MvPolynomial.aeval (R := 𝔽) w
          (MvPolynomial.rename (Fin.castAdd S.D) (MvPolynomial.C c)) = _
        rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]
      have h2 : Rmap (MvPolynomial.C c) = algebraMap 𝔽 M c := by
        dsimp only [Rmap]
        change MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))
          (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) xw).toRingHom
            (l6_splitXT S (MvPolynomial.C c))) = _
        rw [l6_splitXT_C, MvPolynomial.map_C]
        change MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))
          (MvPolynomial.C ((MvPolynomial.aeval (R := 𝔽) xw).toRingHom
            (MvPolynomial.C c))) = _
        have hx : (MvPolynomial.aeval (R := 𝔽) xw).toRingHom (MvPolynomial.C c) =
            algebraMap 𝔽 M c := by
          change MvPolynomial.aeval (R := 𝔽) xw (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C]
        rw [hx, MvPolynomial.eval_C]
      exact h1.trans h2.symm
    · intro i
      refine Fin.addCases (fun j => ?_) (fun t => ?_) i
      · have h1 : Lmap (MvPolynomial.X (Fin.castAdd (S.h + 1) j)) = w (S.ix j) := by
          dsimp only [Lmap]
          change MvPolynomial.aeval (R := 𝔽) w
            (MvPolynomial.rename (Fin.castAdd S.D)
              (MvPolynomial.X (Fin.castAdd (S.h + 1) j))) = _
          rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
          rfl
        have h2 : Rmap (MvPolynomial.X (Fin.castAdd (S.h + 1) j)) = w (S.ix j) := by
          dsimp only [Rmap]
          change MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))
            (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) xw).toRingHom
              (l6_splitXT S (MvPolynomial.X (Fin.castAdd (S.h + 1) j)))) = _
          rw [l6_splitXT_X_x, MvPolynomial.map_C]
          change MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))
            (MvPolynomial.C ((MvPolynomial.aeval (R := 𝔽) xw).toRingHom
              (MvPolynomial.X j))) = _
          have hx : (MvPolynomial.aeval (R := 𝔽) xw).toRingHom (MvPolynomial.X j) =
              xw j := by
            change MvPolynomial.aeval (R := 𝔽) xw (MvPolynomial.X j) = _
            rw [MvPolynomial.aeval_X]
          rw [hx, MvPolynomial.eval_C]
        exact h1.trans h2.symm
      · have h1 : Lmap (MvPolynomial.X (Fin.natAdd S.m t)) = w (S.itz t) := by
          dsimp only [Lmap]
          change MvPolynomial.aeval (R := 𝔽) w
            (MvPolynomial.rename (Fin.castAdd S.D)
              (MvPolynomial.X (Fin.natAdd S.m t))) = _
          rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
          rfl
        have h2 : Rmap (MvPolynomial.X (Fin.natAdd S.m t)) = w (S.itz t) := by
          dsimp only [Rmap]
          change MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))
            (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) xw).toRingHom
              (l6_splitXT S (MvPolynomial.X (Fin.natAdd S.m t)))) = _
          rw [l6_splitXT_X_tz, MvPolynomial.map_X]
          rw [MvPolynomial.eval_X]
        exact h1.trans h2.symm
  exact DFunLike.congr_fun hLR φ

private lemma l6_norm_xCoeff_le_baseToK (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (α : Fin (S.h + 1) →₀ ℕ) :
    ‖MvPolynomial.aeval (R := 𝔽) x (l6_xCoeff S φ α)‖ ≤ ‖l6_baseToK S x φ‖ := by
  rw [l6_baseToK_eq_gaussPoly_split, norm_gaussPoly]
  have hcoeff : (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom
      (l6_splitXT S φ)).coeff α =
      MvPolynomial.aeval (R := 𝔽) x (l6_xCoeff S φ α) := by
    rw [MvPolynomial.coeff_map]
    rfl
  rw [← hcoeff]
  exact norm_coeff_le_gaussNormMv _ α

/-- L6-b auxiliary: a base polynomial nonvanishing on `V ℓ` has a non-negligible Gauss norm
at `(η,t,z)` (the `approx(c)` lower bound, applied to a nonzero coefficient as polynomial in
`(t,z)`). -/
private theorem l6_pivot_eta_lower_bound
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W)
    (φ : ℕ → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (hφdeg : ∃ C : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), (φ ℓ).totalDegree ≤ ℓ ^ C)
    (hφV : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ℓ ∧
        MvPolynomial.aeval (R := 𝔽) w
          (MvPolynomial.rename (Fin.castAdd S.D) (φ ℓ)) ≠ 0) :
    ∃ C : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) ≤
        ‖l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖ := by
  classical
  obtain ⟨CD, hCD⟩ := hφdeg
  obtain ⟨C', hlarge⟩ := H'.V_loci.large CD
  refine ⟨C', ?_⟩
  filter_upwards [hCD, hφV, hlarge] with ℓ hdegℓ hφVℓ hlargeℓ
  obtain ⟨w, hwV, hφw⟩ := hφVℓ
  let xw : Fin S.m → M := fun i => w (S.ix i)
  have hxwV : xw ∈ V ℓ := hwV
  have hex : ∃ α : Fin (S.h + 1) →₀ ℕ,
      MvPolynomial.aeval (R := 𝔽) xw (l6_xCoeff S (φ ℓ) α) ≠ 0 := by
    by_contra h
    push Not at h
    have hmapzero : MvPolynomial.map
        (MvPolynomial.aeval (R := 𝔽) xw).toRingHom (l6_splitXT S (φ ℓ)) = 0 := by
      ext α
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
      change MvPolynomial.aeval (R := 𝔽) xw ((l6_splitXT S (φ ℓ)).coeff α) = 0
      exact h α
    have heval0 : MvPolynomial.eval (fun t : Fin (S.h + 1) => w (S.itz t))
        (MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) xw).toRingHom
          (l6_splitXT S (φ ℓ))) = 0 := by
      rw [hmapzero, map_zero]
    have heq := l6_aeval_rename_castAdd_split S w (φ ℓ)
    rw [heq] at hφw
    exact hφw heval0
  obtain ⟨α, hαw⟩ := hex
  have hnotI : l6_xCoeff S (φ ℓ) α ∉ vanishingIdeal 𝔽 (V ℓ) := by
    intro hmem
    have hzero := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) xw hxwV
    exact hαw hzero
  have hlow := hlargeℓ (l6_xCoeff S (φ ℓ) α)
    ((l6_xCoeff_totalDegree_le S (φ ℓ) α).trans hdegℓ) hnotI
  exact hlow.trans (l6_norm_xCoeff_le_baseToK S (fun i => amb.ι (η i)) (φ ℓ) α)

/-- L6-b helper (ii): moderate lower bound for the pivot minor on the small fibre ball.
Hypothesis: the value of `φ ℓ` at `(η,t,z)` is not negligible. Conclusion: on the ball
`‖x - η‖ ≤ ‖θ‖^{-ℓ^C}` the same lower bound `‖θ‖^{-ℓ^C} ≤ ‖φ ℓ(x,t,z)‖` holds, for some
`C` and eventually in `𝒰`. -/
theorem l6_pivot_inverse_moderate
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (φ : ℕ → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (hφdeg : ∃ C : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), (φ ℓ).totalDegree ≤ ℓ ^ C)
    (hφeta : ∃ C : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) ≤
        ‖l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖)
    (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ C : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C))) →
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) ≤ ‖l6_baseToK S x (φ ℓ)‖ := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) :=
    isUltrametricDist_gaussCompletion
  obtain ⟨CD, hCD⟩ := hφdeg
  obtain ⟨Cη, hCη⟩ := hφeta
  let C : ℕ := max (CD + 1) Cη + 2
  refine ⟨C, ?_⟩
  obtain ⟨p', hp'⟩ := hP
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt Gf.one_lt_norm_theta
  have hbpos : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one Gf.one_lt_norm_theta
  have hF_M : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have h1' : algebraMap 𝔽 M c = amb.ι (algebraMap 𝔽 L c) := (amb.ι.commutes c).symm
      rw [h1', amb.isometry, Gf.norm_const c hc]
  have hF_K : ∀ c : 𝔽, ‖algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c‖ ≤ 1 := by
    intro c
    have h1' : algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
        gaussC M (S.h + 1) (algebraMap 𝔽 M c) := rfl
    rw [h1', norm_gaussC]
    exact hF_M c
  let ηx : Fin S.m → M := fun i => amb.ι (η i)
  let Rη : ℝ := ∑ i : Fin S.m, ‖amb.ι (η i)‖
  have hRη0 : 0 ≤ Rη := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  let Rb : ℝ := 1 + Rη + ρ₀
  have hRb1 : 1 ≤ Rb := by
    dsimp only [Rb]
    linarith [hRη0, hρ₀.le]
  have hRb0 : 0 ≤ Rb := le_trans zero_le_one hRb1
  have hη_le_Rb : ∀ j : Fin S.m, ‖amb.ι (η j)‖ ≤ Rb := by
    intro j
    have hmem := Finset.single_le_sum (f := fun i : Fin S.m => ‖amb.ι (η i)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp only [Rb]
    linarith [hRη0]
  have hρR : ρ₀ ≤ Rb := by
    dsimp only [Rb]
    linarith [hRη0]
  obtain ⟨Mp, hM⟩ : ∃ Mp : ℕ, Rb ≤ ‖Gf.θ‖ ^ Mp := by
    have htend : Filter.Tendsto (fun k : ℕ => ‖Gf.θ‖ ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt Gf.one_lt_norm_theta
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp
      (htend.eventually_ge_atTop Rb)
    exact ⟨k0, hk0 k0 le_rfl⟩
  have hge : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), max Mp 2 ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  filter_upwards [hCD, hCη, hge] with ℓ hdegℓ hηℓ hℓge
  have hℓM : Mp ≤ ℓ := le_trans (le_max_left _ _) hℓge
  have hℓ2 : 2 ≤ ℓ := le_trans (le_max_right _ _) hℓge
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have hℓ0 : 0 ≤ (ℓ : ℝ) := by linarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  intro x hxV hmark hball htiny
  have hxcoord : ∀ j : Fin S.m, ‖x j‖ ≤ Rb := by
    intro j
    have htri : ‖x j‖ ≤ max ‖x j - amb.ι (η j)‖ ‖amb.ι (η j)‖ := by
      have h := IsUltrametricDist.norm_add_le_max (x j - amb.ι (η j)) (amb.ι (η j))
      have hsum : (x j - amb.ι (η j)) + amb.ι (η j) = x j := by abel
      rwa [hsum] at h
    exact htri.trans (max_le ((hball j).trans hρR) (hη_le_Rb j))
  let xk : Fin (S.m + (S.h + 1)) → GaussCompletion M (S.h + 1) := fun i =>
    Fin.addCases
      (fun j : Fin S.m => gaussC M (S.h + 1) (x j))
      (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) i
  let yk : Fin (S.m + (S.h + 1)) → GaussCompletion M (S.h + 1) := fun i =>
    Fin.addCases
      (fun j : Fin S.m => gaussC M (S.h + 1) (amb.ι (η j)))
      (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) i
  have hx : ∀ i, ‖xk i‖ ≤ Rb := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun t => ?_) i
    · simpa only [xk, Fin.addCases_left, norm_gaussC] using hxcoord j
    · simpa only [xk, Fin.addCases_right, gaussVar, norm_gaussPoly, gaussNormMv_X] using hRb1
  have hy : ∀ i, ‖yk i‖ ≤ Rb := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun t => ?_) i
    · simpa only [yk, Fin.addCases_left, norm_gaussC] using hη_le_Rb j
    · simpa only [yk, Fin.addCases_right, gaussVar, norm_gaussPoly, gaussNormMv_X] using hRb1
  have hδnonneg : 0 ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) :=
    Real.rpow_nonneg hbpos.le _
  have hxy : ∀ i, ‖xk i - yk i‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun t => ?_) i
    · have hsub : xk (Fin.castAdd (S.h + 1) j) - yk (Fin.castAdd (S.h + 1) j) =
          gaussC M (S.h + 1) (x j - amb.ι (η j)) := by
        calc xk (Fin.castAdd (S.h + 1) j) - yk (Fin.castAdd (S.h + 1) j)
            = gaussC M (S.h + 1) (x j) - gaussC M (S.h + 1) (amb.ι (η j)) := by
                simp only [xk, yk, Fin.addCases_left]
          _ = gaussC M (S.h + 1) (x j - amb.ι (η j)) := by
                exact (map_sub (gaussC M (S.h + 1)) (x j) (amb.ι (η j))).symm
      rw [hsub, norm_gaussC]
      exact htiny j
    · have hsub : xk (Fin.natAdd S.m t) - yk (Fin.natAdd S.m t) = 0 := by
        simp only [xk, yk, Fin.addCases_right, sub_self]
      rw [hsub, norm_zero]
      exact hδnonneg
  have hdiffSub := norm_aeval_sub_aeval_le (R := GaussCompletion M (S.h + 1))
    hF_K (φ ℓ) xk yk hRb1 hδnonneg hx hy hxy hdegℓ
  have hdiff : ‖l6_baseToK S x (φ ℓ) -
      l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖ ≤
      Rb ^ (ℓ ^ CD) * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) := by
    simpa [l6_baseToK, xk, yk] using hdiffSub
  have hpowA : Rb ^ (ℓ ^ CD) ≤ ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ (CD + 1)) := by
    have h1' : Rb ^ (ℓ ^ CD) ≤ (‖Gf.θ‖ ^ Mp) ^ (ℓ ^ CD) :=
      pow_le_pow_left₀ hRb0 hM _
    have h2' : (‖Gf.θ‖ ^ Mp) ^ (ℓ ^ CD) = ‖Gf.θ‖ ^ (Mp * ℓ ^ CD) := by
      rw [pow_mul]
    have h3' : ‖Gf.θ‖ ^ (Mp * ℓ ^ CD) ≤ ‖Gf.θ‖ ^ (ℓ * ℓ ^ CD) := by
      apply pow_le_pow_right₀ hb1
      exact Nat.mul_le_mul_right _ hℓM
    have h4' : ℓ * ℓ ^ CD = ℓ ^ (CD + 1) := by rw [pow_succ']
    have h5' : ‖Gf.θ‖ ^ (ℓ ^ (CD + 1)) =
        ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ (CD + 1)) := by
      rw [← Real.rpow_natCast (‖Gf.θ‖) (ℓ ^ (CD + 1)), Nat.cast_pow]
    calc Rb ^ (ℓ ^ CD) ≤ (‖Gf.θ‖ ^ Mp) ^ (ℓ ^ CD) := h1'
      _ = ‖Gf.θ‖ ^ (Mp * ℓ ^ CD) := h2'
      _ ≤ ‖Gf.θ‖ ^ (ℓ * ℓ ^ CD) := h3'
      _ = ‖Gf.θ‖ ^ (ℓ ^ (CD + 1)) := by rw [h4']
      _ = ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ (CD + 1)) := h5'
  have hpowdiff : (ℓ : ℝ) ^ (CD + 1) + (ℓ : ℝ) ^ Cη < (ℓ : ℝ) ^ C := by
    let a : ℕ := max (CD + 1) Cη
    have hA : (ℓ : ℝ) ^ (CD + 1) ≤ (ℓ : ℝ) ^ a :=
      pow_le_pow_right₀ hℓ1 (le_max_left _ _)
    have hB : (ℓ : ℝ) ^ Cη ≤ (ℓ : ℝ) ^ a :=
      pow_le_pow_right₀ hℓ1 (le_max_right _ _)
    have hsum_le : (ℓ : ℝ) ^ (CD + 1) + (ℓ : ℝ) ^ Cη ≤ 2 * (ℓ : ℝ) ^ a := by
      linarith
    have hsq : (2 : ℝ) < (ℓ : ℝ) ^ 2 := by nlinarith
    have hpa : 0 < (ℓ : ℝ) ^ a := pow_pos hℓpos a
    have hlt2 : 2 * (ℓ : ℝ) ^ a < (ℓ : ℝ) ^ a * (ℓ : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_right hsq hpa
      linarith
    have heq : (ℓ : ℝ) ^ a * (ℓ : ℝ) ^ 2 = (ℓ : ℝ) ^ (a + 2) := by
      rw [← pow_add]
    have hCeq : C = a + 2 := rfl
    exact hsum_le.trans_lt (hlt2.trans_eq heq)
  have hprod_lt : ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ (CD + 1)) *
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) < ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cη)) := by
    rw [← Real.rpow_add hbpos]
    apply Real.rpow_lt_rpow_of_exponent_lt Gf.one_lt_norm_theta
    linarith [hpowdiff]
  have hdiff_le_prod : ‖l6_baseToK S x (φ ℓ) -
      l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖ ≤
      ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ (CD + 1)) * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) :=
    hdiff.trans (mul_le_mul_of_nonneg_right hpowA (Real.rpow_nonneg hbpos.le _))
  have hdiff_lt_eta : ‖l6_baseToK S x (φ ℓ) -
      l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖ <
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cη)) := hdiff_le_prod.trans_lt hprod_lt
  have hphi_eta_ge : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cη)) ≤
      ‖l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖ := hηℓ
  have hdiff_lt_phi : ‖l6_baseToK S x (φ ℓ) -
      l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖ <
      ‖l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)‖ :=
    hdiff_lt_eta.trans_le hphi_eta_ge
  let A : GaussCompletion M (S.h + 1) := l6_baseToK S x (φ ℓ)
  let B : GaussCompletion M (S.h + 1) :=
    l6_baseToK S (fun i => amb.ι (η i)) (φ ℓ)
  have hnormeq : ‖A‖ = ‖B‖ := by
    have hAB : ‖A - B‖ < ‖B‖ := by simpa [A, B] using hdiff_lt_phi
    have hne : ‖A - B‖ ≠ ‖B‖ := ne_of_lt hAB
    have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := A - B) (y := B) hne
    have hsum : (A - B) + B = A := by abel
    rw [hsum] at hmax
    have hle : ‖A - B‖ ≤ ‖B‖ := hAB.le
    have hmax' : max ‖A - B‖ ‖B‖ = ‖B‖ := max_eq_right hle
    rw [hmax, hmax']
  have hpowle : (ℓ : ℝ) ^ Cη ≤ (ℓ : ℝ) ^ C := by
    apply pow_le_pow_right₀ hℓ1
    dsimp only [C]
    omega
  have hnegpow : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cη)) := by
    apply Real.rpow_le_rpow_of_exponent_le hb1
    linarith
  calc ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C))
      ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cη)) := hnegpow
    _ ≤ ‖B‖ := hphi_eta_ge
    _ = ‖A‖ := hnormeq.symm
    _ = ‖l6_baseToK S x (φ ℓ)‖ := rfl

private lemma l6_powY_totalDegree_le (S : FrobSystem 𝔽) {J : ℕ} (hJ : 1 ≤ J)
    (Q : MvPolynomial (Fin S.NN) 𝔽) :
    (S.powY J Q).totalDegree ≤ J * Q.totalDegree := by
  classical
  let g : Fin S.NN → MvPolynomial (Fin S.NN) 𝔽 := fun i =>
    if (i : ℕ) < S.m + (S.h + 1) then MvPolynomial.X i else MvPolynomial.X i ^ J
  have hg : ∀ i ∈ Q.vars, (g i).totalDegree ≤ J := by
    intro i _
    dsimp only [g]
    split_ifs with h
    · rw [MvPolynomial.totalDegree_X]
      exact hJ
    · have hpow := MvPolynomial.totalDegree_pow
        (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) J
      have hX : (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽).totalDegree = 1 := by simp
      exact hpow.trans (by rw [hX, mul_one])
  have h := l5a1e_totalDegree_aeval_le_of_vars (R := 𝔽) g J Q hg
  simpa [FrobSystem.powY, g] using h

private lemma l6_aeval_norm_le {n : ℕ} (f : MvPolynomial (Fin n) 𝔽) (a : Fin n → M)
    {B : ℝ} (hB : 1 ≤ B) (ha : ∀ i, ‖a i‖ ≤ B) :
    ‖MvPolynomial.aeval (R := 𝔽) a f‖ ≤ B ^ f.totalDegree := by
  have hB0 : 0 ≤ B := by linarith
  have hcoef : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    set x := ‖algebraMap 𝔽 M c‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have hxq : x ^ Fintype.card 𝔽 = x := by
      rw [hx, ← norm_pow, ← map_pow, FiniteField.pow_card]
    by_contra hlt
    push Not at hlt
    have h2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card (α := 𝔽)
    have h3 : x ^ 2 ≤ x ^ Fintype.card 𝔽 := pow_le_pow_right₀ hlt.le h2
    nlinarith [mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < x - 1)]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro d hd
  rw [norm_mul]
  have h1 : ‖algebraMap 𝔽 M (f.coeff d)‖ ≤ 1 := hcoef _
  have h2 : ‖∏ i ∈ d.support, a i ^ d i‖ ≤ B ^ (d.sum fun _ e => e) := by
    calc ‖∏ i ∈ d.support, a i ^ d i‖ = ∏ i ∈ d.support, ‖a i‖ ^ d i := by
          simp [norm_prod, norm_pow]
      _ ≤ ∏ i ∈ d.support, B ^ d i := by
          gcongr with i hi
          exact ha i
      _ = B ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = B ^ (d.sum fun _ e => e) := rfl
  calc ‖algebraMap 𝔽 M (f.coeff d)‖ * ‖∏ i ∈ d.support, a i ^ d i‖
      ≤ 1 * B ^ (d.sum fun _ e => e) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = B ^ (d.sum fun _ e => e) := one_mul _
    _ ≤ B ^ f.totalDegree := pow_le_pow_right₀ hB (le_totalDegree hd)

private lemma l6_baseToK_norm_le (S : FrobSystem 𝔽) (x : Fin S.m → M)
    (φ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) {R : ℝ} {D : ℕ}
    (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hD : φ.totalDegree ≤ D) :
    ‖l6_baseToK S x φ‖ ≤ R ^ D := by
  classical
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  let P := MvPolynomial.map (MvPolynomial.aeval (R := 𝔽) x).toRingHom (l6_splitXT S φ)
  have hnorm : ‖l6_baseToK S x φ‖ = gaussNormMv P := by
    rw [l6_baseToK_eq_gaussPoly_split]
    exact norm_gaussPoly P
  have hcoeff : ∀ α : Fin (S.h + 1) →₀ ℕ, ‖P.coeff α‖ ≤ R ^ D := by
    intro α
    have hcoeff_eq : P.coeff α = MvPolynomial.aeval (R := 𝔽) x (l6_xCoeff S φ α) := by
      dsimp only [P]
      rw [MvPolynomial.coeff_map]
      rfl
    rw [hcoeff_eq]
    have hdeg := (l6_xCoeff_totalDegree_le S φ α).trans hD
    have hb := l6_aeval_norm_le (l6_xCoeff S φ α) x hR hx
    exact hb.trans (pow_le_pow_right₀ hR hdeg)
  have hPle : gaussNormMv P ≤ R ^ D := by
    have h0 : 0 ≤ R ^ D := pow_nonneg hR0 D
    have hle : P.support.sup (fun m => ‖P.coeff m‖₊) ≤ Real.toNNReal (R ^ D) := by
      rw [Finset.sup_le_iff]
      intro m hm
      rw [← NNReal.coe_le_coe]
      rw [Real.coe_toNNReal _ h0]
      exact hcoeff m
    have hle' : ((P.support.sup (fun m => ‖P.coeff m‖₊) : NNReal) : ℝ) ≤ R ^ D := by
      have hc := NNReal.coe_le_coe.mpr hle
      simpa [Real.coe_toNNReal _ h0] using hc
    simpa [gaussNormMv] using hle'
  rw [hnorm]
  exact hPle

private lemma l6_det_norm_le {K0 : Type*} [NormedField K0] [IsUltrametricDist K0]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K0) {E : ℝ} (hE : 0 ≤ E)
    (hA : ∀ i j, ‖A i j‖ ≤ E) : ‖A.det‖ ≤ E ^ n := by
  classical
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hE n) ?_
  intro σ hσ
  rw [norm_mul, norm_prod]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : K0)‖ ≤ 1 :=
    IsUltrametricDist.norm_intCast_le_one (R := K0) (Equiv.Perm.sign σ : ℤ)
  have hprod : ∏ i : Fin n, ‖A (σ i) i‖ ≤ E ^ n := by
    calc ∏ i : Fin n, ‖A (σ i) i‖
        ≤ ∏ _i : Fin n, E :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hA (σ i) i)
      _ = E ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖((Equiv.Perm.sign σ : ℤ) : K0)‖ * ∏ i : Fin n, ‖A (σ i) i‖
      ≤ 1 * E ^ n := mul_le_mul hsign hprod (Finset.prod_nonneg fun i _ => norm_nonneg _)
        zero_le_one
    _ = E ^ n := one_mul _

private lemma l6_adjugate_norm_le {K0 : Type*} [NormedField K0] [IsUltrametricDist K0]
    {n : ℕ} (B : Matrix (Fin n) (Fin n) K0)
    {E : ℝ} (hE : 1 ≤ E) (hB : ∀ i j, ‖B i j‖ ≤ E) (a b : Fin n) :
    ‖B.adjugate a b‖ ≤ E ^ n := by
  rw [Matrix.adjugate_apply]
  refine l6_det_norm_le (B.updateRow b (Pi.single a 1)) (le_trans zero_le_one hE) ?_
  intro i j
  by_cases hi : i = b
  · subst hi
    rw [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp [hE] <;> linarith
  · rw [Matrix.updateRow_ne hi]
    exact hB i j

private lemma l6_inv_norm {K0 : Type*} [NormedField K0] [IsUltrametricDist K0]
    {n : ℕ} (B : Matrix (Fin n) (Fin n) K0)
    {E δ₀ : ℝ} (hE : 1 ≤ E) (hB : ∀ i j, ‖B i j‖ ≤ E)
    (hδ : 0 < δ₀) (hdet : δ₀ ≤ ‖B.det‖) :
    ∀ a b, ‖B⁻¹ a b‖ ≤ E ^ n / δ₀ := by
  intro a b
  have hdet0 : B.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    linarith
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv]
  have hinv : ‖B.det‖⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ hdet
  calc ‖B.det‖⁻¹ * ‖B.adjugate a b‖
      ≤ δ₀⁻¹ * E ^ n :=
        mul_le_mul hinv (l6_adjugate_norm_le B hE hB a b) (norm_nonneg _) (by positivity)
    _ = E ^ n / δ₀ := by ring

private lemma l6_gxK_sub_norm_le
    (S : FrobSystem 𝔽) {Gf : GaussField 𝔽 L S.h} {amb : AmbientData 𝔽 L M}
    {η : Fin S.m → L}
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    {x x' : Fin S.m → M}
    (hx : x ∈ S.fibreBall Gf amb η ρ₀) (hx' : x' ∈ S.fibreBall Gf amb η ρ₀) :
    ∀ k : Fin S.D, ‖l6_gxK κ (Gx x k) - l6_gxK κ (Gx x' k)‖ ≤
      max C₀ 0 * (⨆ j, ‖x j - x' j‖) := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) :=
    isUltrametricDist_gaussCompletion
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt hb
  intro k
  have hsup0 : 0 ≤ ⨆ j, ‖x j - x' j‖ := Real.iSup_nonneg (fun j => norm_nonneg _)
  have hxdisc : IsDisc ‖Gf.θ‖ (Gx x k) := hdisc x hx k
  have hx'disc : IsDisc ‖Gf.θ‖ (Gx x' k) := hdisc x' hx' k
  have hdiffdisc : IsDisc ‖Gf.θ‖ (Gx x k - Gx x' k) :=
    (PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖).sub_mem
      (show Gx x k ∈ PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖ from hxdisc)
      (show Gx x' k ∈ PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖ from hx'disc)
  have h1x : IsDisc 1 (Gx x k) := (isDisc_mono zero_lt_one hb1 hxdisc).1
  have h1x' : IsDisc 1 (Gx x' k) := (isDisc_mono zero_lt_one hb1 hx'disc).1
  have h1diff : IsDisc 1 (Gx x k - Gx x' k) :=
    (isDisc_mono zero_lt_one hb1 hdiffdisc).1
  have hκeq_x : l6_gxK κ (Gx x k) = κ ⟨Gx x k, h1x⟩ := by
    dsimp only [l6_gxK]; rw [dif_pos h1x]
  have hκeq_x' : l6_gxK κ (Gx x' k) = κ ⟨Gx x' k, h1x'⟩ := by
    dsimp only [l6_gxK]; rw [dif_pos h1x']
  have hdiffκ : κ ⟨Gx x k, h1x⟩ - κ ⟨Gx x' k, h1x'⟩ =
      κ ⟨Gx x k - Gx x' k, h1diff⟩ := by
    have hsub : (⟨Gx x k, h1x⟩ : ↥(PowerSeries.IsRestricted.subring (R := M) 1)) -
        ⟨Gx x' k, h1x'⟩ = ⟨Gx x k - Gx x' k, h1diff⟩ := by
      apply Subtype.ext; rfl
    rw [← hsub]
    exact (map_sub (f := κ) _ _).symm
  have hlip := hLip x hx x' hx' k
  have hdisc_le : discNorm ‖Gf.θ‖ (Gx x k - Gx x' k) ≤ max C₀ 0 * (⨆ j, ‖x j - x' j‖) := by
    by_cases hC0 : 0 ≤ C₀
    · exact hlip.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hsup0)
    · have hC0nn : C₀ ≤ 0 := le_of_not_ge hC0
      have hleft : C₀ * (⨆ j, ‖x j - x' j‖) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0nn hsup0
      have hmax0 : max C₀ 0 = 0 := max_eq_right hC0nn
      rw [hmax0, zero_mul]
      exact hlip.trans hleft
  have hdisc1_le : discNorm 1 (Gx x k - Gx x' k) ≤
      max C₀ 0 * (⨆ j, ‖x j - x' j‖) :=
    (isDisc_mono zero_lt_one hb1 hdiffdisc).2.trans hdisc_le
  rw [hκeq_x, hκeq_x', hdiffκ, hκnorm]
  exact hdisc1_le

private lemma l6_matrix_solution_bound {K0 : Type*} [NormedField K0] [IsUltrametricDist K0]
    {n : ℕ} (B : Matrix (Fin n) (Fin n) K0) (d c : Fin n → K0)
    {E δ₀ Qnorm : ℝ} (hE : 1 ≤ E) (hB : ∀ i j, ‖B i j‖ ≤ E)
    (hδ : 0 < δ₀) (hdet : δ₀ ≤ ‖B.det‖)
    (hc : B.mulVec c = d) (hQnorm : 0 ≤ Qnorm) (hd : ∀ b, ‖d b‖ ≤ Qnorm) :
    ∀ a, ‖c a‖ ≤ E ^ n / δ₀ * Qnorm := by
  classical
  have hE0 : 0 ≤ E := le_trans zero_le_one hE
  have hdet0 : B.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    linarith
  intro a
  have hdet_c : B.det * c a = (B.adjugate.mulVec d) a := by
    have h := congrFun (congrArg (fun v => B.adjugate.mulVec v) hc) a
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
    simpa [Pi.smul_apply, smul_eq_mul] using h
  have hc_a : c a = (B.det)⁻¹ * (B.adjugate.mulVec d) a := by
    rw [← hdet_c, ← mul_assoc, inv_mul_cancel₀ hdet0, one_mul]
  have hadj_bound : ‖(B.adjugate.mulVec d) a‖ ≤ E ^ n * Qnorm := by
    have hsum_bd : ‖∑ b : Fin n, B.adjugate a b * d b‖ ≤ E ^ n * Qnorm := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (pow_nonneg hE0 n) hQnorm) ?_
      intro b _
      rw [norm_mul]
      exact mul_le_mul (l6_adjugate_norm_le B hE hB a b) (hd b) (norm_nonneg _)
        (pow_nonneg hE0 n)
    simpa [Matrix.mulVec, dotProduct] using hsum_bd
  have hinvdet : ‖B.det‖⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ hdet
  have hfac : 0 ≤ E ^ n := pow_nonneg hE0 n
  rw [hc_a, norm_mul, norm_inv]
  calc ‖B.det‖⁻¹ * ‖(B.adjugate.mulVec d) a‖
      ≤ δ₀⁻¹ * (E ^ n * Qnorm) :=
        mul_le_mul hinvdet hadj_bound (norm_nonneg _) (inv_nonneg.mpr hδ.le)
    _ = E ^ n / δ₀ * Qnorm := by
        rw [div_eq_mul_inv]; ring

set_option maxHeartbeats 2000000 in
/-- L6-b helper (iii): Cramer coefficient control and the span evaluation bound. -/
theorem l6_span_bound
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    (hκG : ∀ k, ∃ hk : IsDisc 1 (G k), Gk k = κ ⟨G k, hk⟩)
    (φ : ℕ → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (cols : ∀ ℓ, Fin (n ℓ) → (Fin S.D →₀ ℕ))
    (hφdet : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x : Fin S.m → M,
      l6_pivotDet S x (P ℓ) (cols ℓ) = l6_baseToK S x (φ ℓ))
    (hφV : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      ∃ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V ℓ ∧
        MvPolynomial.aeval (R := 𝔽) w
          (MvPolynomial.rename (Fin.castAdd S.D) (φ ℓ)) ≠ 0)
    (hφinv : ∃ C : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C))) →
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) ≤ ‖l6_baseToK S x (φ ℓ)‖) :
    ∃ (ε K : ℕ → ℝ) (Cr : ℕ),
      Negligible 𝒰 ‖Gf.θ‖ ε ∧ Moderate 𝒰 ‖Gf.θ‖ K ∧
      ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
        (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
        l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
          ε ℓ + K ℓ * ⨆ j, ‖x j - amb.ι (η j)‖ := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) :=
    isUltrametricDist_gaussCompletion
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt hb
  let b : ℝ := ‖Gf.θ‖
  have hb_eq : b = ‖Gf.θ‖ := rfl
  have hbpos : 0 < b := by rw [hb_eq]; exact hb0
  have hbgt : 1 < b := by rw [hb_eq]; exact hb
  have hb1' : 1 ≤ b := le_of_lt hbgt
  obtain ⟨Cinv, hφinv⟩ := hφinv
  obtain ⟨CDeg, hD⟩ := hP
  obtain ⟨Cn, hnℓ⟩ := hn
  obtain ⟨CJ, hJℓ⟩ := hJ
  obtain ⟨CH, hHℓ⟩ := hH
  let Cpow : ℕ := CJ + CDeg
  obtain ⟨εW, hεWneg, hWsmall⟩ := H'.W_loci.small Cpow
  have hεWpos : Negligible 𝒰 ‖Gf.θ‖ (fun ℓ => max (εW ℓ) 0) := by
    intro C
    filter_upwards [hεWneg C] with ℓ hℓ
    exact max_le hℓ (Real.rpow_nonneg hb0.le _)
  -- ball and point bounds
  let ηx : Fin S.m → M := fun i => amb.ι (η i)
  have hmarkη : ∀ i, ηx (S.mark i) = amb.ι (Gf.marking i) := by
    intro i
    dsimp only [ηx]
    rw [H'.pt.marking i]
  have hηmem : ηx ∈ S.fibreBall Gf amb η ρ₀ := by
    refine ⟨hmarkη, fun j => ?_⟩
    dsimp only [ηx]
    rw [sub_self, norm_zero]
    exact hρ₀.le
  let Rη : ℝ := ∑ i : Fin S.m, ‖amb.ι (η i)‖
  have hRη0 : 0 ≤ Rη := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  let Rball : ℝ := 1 + Rη + ρ₀
  have hRball1 : 1 ≤ Rball := by
    dsimp only [Rball]; linarith [hRη0, hρ₀.le]
  have hRball0 : 0 ≤ Rball := le_trans zero_le_one hRball1
  have hη_le_Rball : ∀ j : Fin S.m, ‖amb.ι (η j)‖ ≤ Rball := by
    intro j
    have hmem := Finset.single_le_sum (f := fun i : Fin S.m => ‖amb.ι (η i)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp only [Rball]; linarith [hRη0]
  have hρ_le_Rball : ρ₀ ≤ Rball := by
    dsimp only [Rball]; linarith [hRη0]
  have hx_coord_ball : ∀ x : Fin S.m → M,
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) → ∀ j, ‖x j‖ ≤ Rball := by
    intro x hball j
    have htri : ‖x j‖ ≤ max ‖x j - amb.ι (η j)‖ ‖amb.ι (η j)‖ := by
      have h := IsUltrametricDist.norm_add_le_max (x j - amb.ι (η j)) (amb.ι (η j))
      have hsum : (x j - amb.ι (η j)) + amb.ι (η j) = x j := by abel
      rwa [hsum] at h
    exact htri.trans (max_le ((hball j).trans hρ_le_Rball) (hη_le_Rball j))
  -- constants for norms of the Gauss point coordinates
  let Cg : ℝ := 1 + ∑ k : Fin S.D, discNorm b (G k)
  have hCg1 : 1 ≤ Cg := by
    have hsum0 : 0 ≤ ∑ k : Fin S.D, discNorm b (G k) :=
      Finset.sum_nonneg (fun k _ => by
        rw [discNorm]; exact PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _))
    dsimp only [Cg]; linarith
  have hGk_le_Cg : ∀ k : Fin S.D, discNorm b (G k) ≤ Cg := by
    intro k
    have hmem := Finset.single_le_sum (f := fun k : Fin S.D => discNorm b (G k))
      (fun k _ => by
        rw [discNorm]; exact PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _))
      (Finset.mem_univ k)
    dsimp only [Cg]; linarith
  let C0p : ℝ := max C₀ 0
  have hC0p0 : 0 ≤ C0p := le_max_right _ _
  let Cd : ℝ := max (max Cg (C0p * ρ₀)) ((S.D : ℝ) + 1)
  have hCd1 : 1 ≤ Cd := by
    have h1 : 1 ≤ max (max Cg (C0p * ρ₀)) ((S.D : ℝ) + 1) :=
      le_trans (le_trans hCg1 (le_max_left _ _)) (le_max_left _ _)
    exact h1
  have hCd0 : 0 ≤ Cd := le_trans zero_le_one hCd1
  have hCd_Cg : Cg ≤ Cd := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCd_C0ρ : C0p * ρ₀ ≤ Cd := le_trans (le_max_right _ _) (le_max_left _ _)
  have hGdisc_b : ∀ k : Fin S.D, IsDisc b (G k) := by
    intro k; rw [hb_eq]; exact H'.pt.disc k
  have hGk_norm_le_Cd : ∀ k : Fin S.D, ‖Gk k‖ ≤ Cd := by
    intro k
    obtain ⟨hk, hGk⟩ := hκG k
    rw [hGk, hκnorm]
    change discNorm 1 (G k) ≤ Cd
    have h1 := isDisc_mono zero_lt_one hb1' (hGdisc_b k)
    exact h1.2.trans ((hGk_le_Cg k).trans hCd_Cg)
  have hgxK_norm_le_Cd : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ k : Fin S.D,
      ‖l6_gxK κ (Gx x k)‖ ≤ Cd := by
    intro x hxmem k
    have hxdisc : IsDisc b (Gx x k) := by
      have h := hdisc x hxmem k; rw [hb_eq]; exact h
    have hdiffdisc : IsDisc b (Gx x k - Gx ηx k) := by
      have hsub := (PowerSeries.IsRestricted.subring (R := M) b).sub_mem
        (show Gx x k ∈ PowerSeries.IsRestricted.subring (R := M) b from hxdisc)
        (show Gx ηx k ∈ PowerSeries.IsRestricted.subring (R := M) b from by
          have h := hdisc ηx hηmem k; rw [← hb_eq] at h; exact h)
      exact hsub
    have hsup_nonneg : 0 ≤ ⨆ j, ‖x j - amb.ι (η j)‖ :=
      Real.iSup_nonneg (fun j => norm_nonneg _)
    have hsup_le : (⨆ j, ‖x j - amb.ι (η j)‖) ≤ ρ₀ :=
      Real.iSup_le (fun j => hxmem.2 j) hρ₀.le
    have hlipk := hLip x hxmem ηx hηmem k
    have hdiff_bound : discNorm b (Gx x k - Gx ηx k) ≤ C0p * ρ₀ := by
      have h1 : discNorm b (Gx x k - Gx ηx k) ≤
          C₀ * (⨆ j, ‖x j - amb.ι (η j)‖) := by
        have hlin := hlipk
        simpa only [b, ηx] using hlin
      have h2 : C₀ * (⨆ j, ‖x j - amb.ι (η j)‖) ≤ C0p * ρ₀ := by
        by_cases hC0 : 0 ≤ C₀
        · exact mul_le_mul (le_max_left C₀ 0) hsup_le hsup_nonneg hC0p0
        · have hC0nn : C₀ ≤ 0 := le_of_not_ge hC0
          have hleft : C₀ * (⨆ j, ‖x j - amb.ι (η j)‖) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hC0nn hsup_nonneg
          have hright : 0 ≤ C0p * ρ₀ := mul_nonneg hC0p0 hρ₀.le
          linarith
      exact h1.trans h2
    have hdiff_norm_le : discNorm 1 (Gx x k - Gx ηx k) ≤ C0p * ρ₀ :=
      (isDisc_mono zero_lt_one hb1' hdiffdisc).2.trans hdiff_bound
    have hdiff_disc1 : IsDisc 1 (Gx x k - Gx ηx k) :=
      (isDisc_mono zero_lt_one hb1' hdiffdisc).1
    have hGxη : Gx ηx k = G k := congrFun hGη k
    have h1x : IsDisc 1 (Gx x k) := (isDisc_mono zero_lt_one hb1' hxdisc).1
    have h1η : IsDisc 1 (Gx ηx k) := by
      rw [hGxη]; exact (isDisc_mono zero_lt_one hb1' (hGdisc_b k)).1
    have hκeq_x : l6_gxK κ (Gx x k) = κ ⟨Gx x k, h1x⟩ := by
      dsimp only [l6_gxK]; rw [dif_pos h1x]
    have hκeq_η : l6_gxK κ (Gx ηx k) = κ ⟨Gx ηx k, h1η⟩ := by
      dsimp only [l6_gxK]; rw [dif_pos h1η]
    have hdiffκ : κ ⟨Gx x k, h1x⟩ - κ ⟨Gx ηx k, h1η⟩ =
        κ ⟨Gx x k - Gx ηx k, hdiff_disc1⟩ := by
      have hsub : (⟨Gx x k, h1x⟩ : ↥(PowerSeries.IsRestricted.subring (R := M) 1)) -
          ⟨Gx ηx k, h1η⟩ = ⟨Gx x k - Gx ηx k, hdiff_disc1⟩ := by
        apply Subtype.ext
        rfl
      rw [← hsub]
      exact (map_sub (f := κ) _ _).symm
    have hκdiff_norm : ‖l6_gxK κ (Gx x k) - l6_gxK κ (Gx ηx k)‖ ≤ C0p * ρ₀ := by
      rw [hκeq_x, hκeq_η, hdiffκ, hκnorm]
      exact hdiff_norm_le
    have htri : ‖l6_gxK κ (Gx x k)‖ ≤
        max ‖l6_gxK κ (Gx x k) - l6_gxK κ (Gx ηx k)‖ ‖l6_gxK κ (Gx ηx k)‖ := by
      have h := IsUltrametricDist.norm_add_le_max
        (l6_gxK κ (Gx x k) - l6_gxK κ (Gx ηx k)) (l6_gxK κ (Gx ηx k))
      have hsum : (l6_gxK κ (Gx x k) - l6_gxK κ (Gx ηx k)) +
          l6_gxK κ (Gx ηx k) = l6_gxK κ (Gx x k) := by abel
      rwa [hsum] at h
    have hηbound : ‖l6_gxK κ (Gx ηx k)‖ ≤ Cd := by
      rw [hGxη]
      dsimp only [l6_gxK]
      have h1G := (isDisc_mono zero_lt_one hb1' (hGdisc_b k)).1
      rw [dif_pos h1G, hκnorm]
      change discNorm 1 (G k) ≤ Cd
      exact (isDisc_mono zero_lt_one hb1' (hGdisc_b k)).2.trans
        ((hGk_le_Cg k).trans hCd_Cg)
    exact htri.trans (max_le (hκdiff_norm.trans hCd_C0ρ) hηbound)
  let Rpt : ℝ := max Rball Cd
  have hRpt1 : 1 ≤ Rpt := le_trans hRball1 (le_max_left _ _)
  have hRpt0 : 0 ≤ Rpt := le_trans zero_le_one hRpt1
  have hRball_le_Rpt : Rball ≤ Rpt := le_max_left _ _
  have hCd_le_Rpt : Cd ≤ Rpt := le_max_right _ _
  obtain ⟨Mpt, hMpt⟩ : ∃ Mpt : ℕ, Rpt ≤ b ^ Mpt := by
    have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbgt
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop Rpt)
    exact ⟨k0, hk0 k0 le_rfl⟩
  have hgeMpt : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), Mpt ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop Mpt
  have hpη_eq : l6_gaussPoint κ Gx ηx = frobPointK S amb η Gk := by
    funext i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change l6_gaussPoint κ Gx ηx (S.ix j) = frobPointK S amb η Gk (S.ix j)
        rw [l6_gaussPoint, l6_pt_ix]
        have hr : frobPointK S amb η Gk (S.ix j) = gaussC M (S.h + 1) (amb.ι (η j)) := by
          simp [frobPointK, FrobSystem.ix]
        rw [hr]
      · change l6_gaussPoint κ Gx ηx (S.itz t) = frobPointK S amb η Gk (S.itz t)
        rw [l6_gaussPoint, l6_pt_itz]
        have hr : frobPointK S amb η Gk (S.itz t) = gaussVar M (S.h + 1) t := by
          simp [frobPointK, FrobSystem.itz]
        rw [hr]
    · change l6_gaussPoint κ Gx ηx (S.iY k) = frobPointK S amb η Gk (S.iY k)
      rw [l6_gaussPoint, l6_pt_iY]
      have hr : frobPointK S amb η Gk (S.iY k) = Gk k := by
        simp [frobPointK, FrobSystem.iY]
      rw [hr]
      have hGxη : Gx ηx k = G k := congrFun hGη k
      rw [hGxη]
      obtain ⟨hk, hGk⟩ := hκG k
      dsimp only [l6_gxK]
      rw [dif_pos hk]
      exact hGk.symm
  -- moderate constants
  let Eseq : ℕ → ℝ := fun ℓ => b ^ ((ℓ : ℝ) ^ (CDeg + 1))
  have hEseq1 : ∀ ℓ, 1 ≤ Eseq ℓ := fun ℓ => by
    have hℓ0 : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    exact Real.one_le_rpow hb1' (pow_nonneg hℓ0 (CDeg + 1))
  have hEseq_nonneg : ∀ ℓ, 0 ≤ Eseq ℓ := fun ℓ => le_trans zero_le_one (hEseq1 ℓ)
  let Clip0 : ℝ := max 1 C0p
  have hClip01 : 1 ≤ Clip0 := le_max_left _ _
  have hClip00 : 0 ≤ Clip0 := le_trans zero_le_one hClip01
  have hClip0C0 : C0p ≤ Clip0 := le_max_right _ _
  let ClipExp : ℕ := Cpow + 1
  let Klip : ℕ → ℝ := fun ℓ => Clip0 * b ^ ((ℓ : ℝ) ^ ClipExp)
  have hKlip_mod : Moderate 𝒰 ‖Gf.θ‖ Klip := by
    have hpow : Moderate 𝒰 b (fun ℓ => b ^ ((ℓ : ℝ) ^ ClipExp)) :=
      ⟨ClipExp, Filter.Eventually.of_forall fun ℓ => le_rfl⟩
    exact Moderate.mul H'.free hb (moderate_const H'.free hb Clip0) hpow
      (fun ℓ => hClip00) (fun ℓ => Real.rpow_nonneg hbpos.le _)
  have hKlip_nonneg : ∀ ℓ, 0 ≤ Klip ℓ := fun ℓ =>
    mul_nonneg hClip00 (Real.rpow_nonneg hbpos.le _)
  obtain ⟨Mp, hMp⟩ : ∃ Mp : ℕ, Rball ≤ b ^ Mp := by
    have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbgt
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop Rball)
    exact ⟨k0, hk0 k0 le_rfl⟩
  have hge2 : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), 2 ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 2
  have hgeMp : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), Mp ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop Mp
  have hEseq_eq : ∀ ℓ, Eseq ℓ = b ^ (ℓ ^ (CDeg + 1)) := fun ℓ => by
    dsimp only [Eseq]
    apply Eq.symm
    rw [← Real.rpow_natCast b (ℓ ^ (CDeg + 1)), Nat.cast_pow]
  have hDleE : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      Rball ^ (Finset.univ.sup fun j => (P ℓ j).totalDegree) ≤ Eseq ℓ := by
    filter_upwards [hD, hgeMp, hge2] with ℓ hDℓ hℓMp hℓ2
    have hDℓ : (Finset.univ.sup fun j => (P ℓ j).totalDegree) ≤ ℓ ^ CDeg := hDℓ
    have h0 : Rball ^ (Finset.univ.sup fun j => (P ℓ j).totalDegree) ≤
        Rball ^ (ℓ ^ CDeg) := pow_le_pow_right₀ hRball1 hDℓ
    have h1 : Rball ^ (ℓ ^ CDeg) ≤ (b ^ Mp) ^ (ℓ ^ CDeg) :=
      pow_le_pow_left₀ hRball0 hMp _
    have h2 : (b ^ Mp) ^ (ℓ ^ CDeg) = b ^ (Mp * ℓ ^ CDeg) := by
      rw [← pow_mul]
    have h3 : Mp * ℓ ^ CDeg ≤ ℓ * ℓ ^ CDeg := Nat.mul_le_mul_right _ hℓMp
    have h4 : ℓ * ℓ ^ CDeg = ℓ ^ (CDeg + 1) := by rw [pow_succ']
    have h5 : b ^ (Mp * ℓ ^ CDeg) ≤ b ^ (ℓ ^ (CDeg + 1)) := by
      rw [← h4]
      exact pow_le_pow_right₀ hb1' h3
    calc Rball ^ (Finset.univ.sup fun j => (P ℓ j).totalDegree)
        ≤ Rball ^ (ℓ ^ CDeg) := h0
      _ ≤ (b ^ Mp) ^ (ℓ ^ CDeg) := h1
      _ = b ^ (Mp * ℓ ^ CDeg) := h2
      _ ≤ b ^ (ℓ ^ (CDeg + 1)) := h5
      _ = Eseq ℓ := (hEseq_eq ℓ).symm
  let Ccoef : ℕ := max (CDeg + 1 + Cn) Cinv + 1
  let Mcoef : ℕ → ℝ := fun ℓ => b ^ ((ℓ : ℝ) ^ Ccoef)
  have hMcoef_mod : Moderate 𝒰 ‖Gf.θ‖ Mcoef :=
    ⟨Ccoef, Filter.Eventually.of_forall fun ℓ => le_rfl⟩
  have hMcoef_nonneg : ∀ ℓ, 0 ≤ Mcoef ℓ := fun ℓ => Real.rpow_nonneg hbpos.le _
  have hMcoef_eq : ∀ ℓ, Mcoef ℓ = b ^ (ℓ ^ Ccoef) := fun ℓ => by
    dsimp only [Mcoef]
    apply Eq.symm
    rw [← Real.rpow_natCast b (ℓ ^ Ccoef), Nat.cast_pow]
  have hMcoef_bound : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      Eseq ℓ ^ (n ℓ) / (b ^ (-((ℓ : ℝ) ^ Cinv))) ≤ Mcoef ℓ := by
    filter_upwards [hnℓ, hge2] with ℓ hnℓ' hℓ2
    have hδeq : b ^ (-((ℓ : ℝ) ^ Cinv)) = (b ^ (ℓ ^ Cinv))⁻¹ := by
      rw [show (ℓ : ℝ) ^ Cinv = ((ℓ ^ Cinv : ℕ) : ℝ) by rw [Nat.cast_pow]]
      rw [Real.rpow_neg hbpos.le, Real.rpow_natCast]
    rw [hδeq, div_inv_eq_mul]
    rw [hEseq_eq ℓ]
    have hpowE : (b ^ (ℓ ^ (CDeg + 1))) ^ (n ℓ) =
        b ^ (ℓ ^ (CDeg + 1) * n ℓ) := by rw [pow_mul]
    rw [hpowE, ← pow_add]
    have hexp : ℓ ^ (CDeg + 1) * n ℓ + ℓ ^ Cinv ≤ ℓ ^ Ccoef := by
      have h1 : ℓ ^ (CDeg + 1) * n ℓ ≤ ℓ ^ (CDeg + 1 + Cn) := by
        calc ℓ ^ (CDeg + 1) * n ℓ ≤ ℓ ^ (CDeg + 1) * ℓ ^ Cn :=
              Nat.mul_le_mul_left _ hnℓ'
          _ = ℓ ^ (CDeg + 1 + Cn) := by rw [← pow_add]
      have ha : CDeg + 1 + Cn ≤ max (CDeg + 1 + Cn) Cinv := le_max_left _ _
      have hb' : Cinv ≤ max (CDeg + 1 + Cn) Cinv := le_max_right _ _
      have h2 : ℓ ^ (CDeg + 1 + Cn) ≤ ℓ ^ max (CDeg + 1 + Cn) Cinv :=
        Nat.pow_le_pow_right (by omega) ha
      have h3 : ℓ ^ Cinv ≤ ℓ ^ max (CDeg + 1 + Cn) Cinv :=
        Nat.pow_le_pow_right (by omega) hb'
      have hCcoef_eq : Ccoef = max (CDeg + 1 + Cn) Cinv + 1 := rfl
      conv_rhs => rw [hCcoef_eq, pow_succ']
      have hsum : ℓ ^ (CDeg + 1) * n ℓ + ℓ ^ Cinv ≤
          2 * ℓ ^ max (CDeg + 1 + Cn) Cinv := by
        have := h1.trans h2
        omega
      exact hsum.trans (Nat.mul_le_mul_right _ hℓ2)
    rw [hMcoef_eq ℓ]
    exact pow_le_pow_right₀ hb1' hexp
  let ε : ℕ → ℝ := fun ℓ => Mcoef ℓ * max (εW ℓ) 0
  let Kf : ℕ → ℝ := fun ℓ => Mcoef ℓ * Klip ℓ
  have hεneg : Negligible 𝒰 ‖Gf.θ‖ ε := by
    have h := Negligible.mul_moderate H'.free hb hεWpos hMcoef_mod
      (fun ℓ => le_max_right (εW ℓ) 0) hMcoef_nonneg
    simpa [ε, mul_comm] using h
  have hKmod : Moderate 𝒰 ‖Gf.θ‖ Kf :=
    Moderate.mul H'.free hb hMcoef_mod hKlip_mod hMcoef_nonneg hKlip_nonneg
  refine ⟨ε, Kf, Cinv, hεneg, hKmod, ?_⟩
  have hF_M : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have h1' : algebraMap 𝔽 M c = amb.ι (algebraMap 𝔽 L c) := (amb.ι.commutes c).symm
      rw [h1', amb.isometry, Gf.norm_const c hc]
  have hF_K : ∀ c : 𝔽, ‖algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c‖ ≤ 1 := by
    intro c
    have h1' : algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
        gaussC M (S.h + 1) (algebraMap 𝔽 M c) := rfl
    rw [h1', norm_gaussC]
    exact hF_M c
  have hcharprime : Nat.Prime (ringChar 𝔽) := CharP.char_is_prime 𝔽 (ringChar 𝔽)
  filter_upwards [hvert, hφdet, hφinv, hWsmall, hDleE, hMcoef_bound,
    hD, hJℓ, hHℓ, hnℓ, hge2, hgeMpt] with ℓ hvertℓ hφdetℓ hφinvℓ hWsmallℓ hDleEℓ
      hMcoef_boundℓ hDℓ hJℓ' hHℓ' hnℓ' hℓ2 hℓMpt
  intro x hxV hmark hball htiny
  have hxmem : x ∈ S.fibreBall Gf amb η ρ₀ := ⟨hmark, hball⟩
  let δ : ℝ := ⨆ j, ‖x j - amb.ι (η j)‖
  have hδnonneg : 0 ≤ δ := Real.iSup_nonneg (fun j => norm_nonneg _)
  have hδbdd : BddAbove (Set.range fun j => ‖x j - amb.ι (η j)‖) :=
    ⟨ρ₀, by rintro _ ⟨j, rfl⟩; exact hball j⟩
  have hxcoord : ∀ j, ‖x j‖ ≤ Rball := hx_coord_ball x hball
  have hJ1 : 1 ≤ J ℓ := by
    obtain ⟨k, hk⟩ := hvertℓ.powJ
    rw [hk]
    exact Nat.one_le_pow k (ringChar 𝔽) hcharprime.pos
  let Dℓ : ℕ := Finset.univ.sup fun j => (P ℓ j).totalDegree
  have hDsup : Dℓ ≤ ℓ ^ CDeg := hDℓ
  have hpowdeg_le : ∀ j : Fin (n ℓ),
      (S.powY (J ℓ) (P ℓ j)).totalDegree ≤ ℓ ^ Cpow := by
    intro j
    have h1 := l6_powY_totalDegree_le S hJ1 (P ℓ j)
    have h2 : (P ℓ j).totalDegree ≤ Dℓ :=
      Finset.le_sup (s := Finset.univ) (f := fun k => (P ℓ k).totalDegree)
        (Finset.mem_univ j)
    calc (S.powY (J ℓ) (P ℓ j)).totalDegree
        ≤ J ℓ * (P ℓ j).totalDegree := h1
      _ ≤ J ℓ * Dℓ := Nat.mul_le_mul_left _ h2
      _ ≤ ℓ ^ CJ * ℓ ^ CDeg := Nat.mul_le_mul hJℓ' hDsup
      _ = ℓ ^ Cpow := by rw [← pow_add]
  have hWbd : ∀ j : Fin (n ℓ),
      ‖MvPolynomial.aeval (R := 𝔽) (frobPointK S amb η Gk)
        (S.powY (J ℓ) (P ℓ j))‖ ≤ max (εW ℓ) 0 := by
    intro j
    have h := hWsmallℓ (S.powY (J ℓ) (P ℓ j)) (hvertℓ.vanish j) (hpowdeg_le j)
    exact h.trans (le_max_left _ _)
  let xk : Fin S.m → GaussCompletion M (S.h + 1) :=
    fun i => gaussC M (S.h + 1) (x i)
  let tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1) :=
    fun t => gaussVar M (S.h + 1) t
  let Yval : Fin S.D → GaussCompletion M (S.h + 1) :=
    fun k => (l6_gxK κ (Gx x k)) ^ (J ℓ)
  let specP : Fin (n ℓ) → MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    fun j => l6_specPoly S xk tzk (P ℓ j)
  have hvx_eq : ∀ j : Fin (n ℓ),
      MvPolynomial.eval Yval (specP j) =
        MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
          (S.powY (J ℓ) (P ℓ j)) := by
    intro j
    have hsp := l6_eval_specPoly_eq S xk tzk (P ℓ j) Yval
    have hsp2 := l6_aeval_powY S xk tzk (fun k => l6_gxK κ (Gx x k)) (J ℓ) (P ℓ j)
    rw [hsp, ← hsp2]
    rfl
  have hptX_coord : ∀ i : Fin S.NN, ‖l6_gaussPoint κ Gx x i‖ ≤ Rpt := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖l6_gaussPoint κ Gx x (S.ix j)‖ ≤ Rpt
        rw [l6_gaussPoint, l6_pt_ix]
        rw [norm_gaussC]
        exact (hxcoord j).trans hRball_le_Rpt
      · change ‖l6_gaussPoint κ Gx x (S.itz t)‖ ≤ Rpt
        rw [l6_gaussPoint, l6_pt_itz]
        rw [gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRpt1
    · change ‖l6_gaussPoint κ Gx x (S.iY k)‖ ≤ Rpt
      rw [l6_gaussPoint, l6_pt_iY]
      exact (hgxK_norm_le_Cd x hxmem k).trans hCd_le_Rpt
  have hptY_coord : ∀ i : Fin S.NN, ‖l6_gaussPoint κ Gx ηx i‖ ≤ Rpt := by
    intro i
    rw [hpη_eq]
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖frobPointK S amb η Gk (S.ix j)‖ ≤ Rpt
        have h : frobPointK S amb η Gk (S.ix j) =
            gaussC M (S.h + 1) (amb.ι (η j)) := by
          simp [frobPointK, FrobSystem.ix]
        rw [h, norm_gaussC]
        exact (hη_le_Rball j).trans hRball_le_Rpt
      · change ‖frobPointK S amb η Gk (S.itz t)‖ ≤ Rpt
        have h : frobPointK S amb η Gk (S.itz t) =
            gaussVar M (S.h + 1) t := by
          simp [frobPointK, FrobSystem.itz]
        rw [h, gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRpt1
    · change ‖frobPointK S amb η Gk (S.iY k)‖ ≤ Rpt
      have h : frobPointK S amb η Gk (S.iY k) = Gk k := by
        simp [frobPointK, FrobSystem.iY]
      rw [h]
      exact (hGk_norm_le_Cd k).trans hCd_le_Rpt
  have hδ_le_clip : δ ≤ Clip0 * δ := by
    have := mul_le_mul_of_nonneg_right hClip01 hδnonneg
    simpa using this
  have hpxy_diff : ∀ i : Fin S.NN,
      ‖l6_gaussPoint κ Gx x i - l6_gaussPoint κ Gx ηx i‖ ≤ Clip0 * δ := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖l6_gaussPoint κ Gx x (S.ix j) -
            l6_gaussPoint κ Gx ηx (S.ix j)‖ ≤ Clip0 * δ
        simp only [l6_gaussPoint, l6_pt_ix]
        have hsub : gaussC M (S.h + 1) (x j) - gaussC M (S.h + 1) (amb.ι (η j)) =
            gaussC M (S.h + 1) (x j - amb.ι (η j)) :=
          (map_sub (gaussC M (S.h + 1)) (x j) (amb.ι (η j))).symm
        rw [hsub, norm_gaussC]
        exact (le_ciSup hδbdd j).trans hδ_le_clip
      · change ‖l6_gaussPoint κ Gx x (S.itz t) -
            l6_gaussPoint κ Gx ηx (S.itz t)‖ ≤ Clip0 * δ
        simp only [l6_gaussPoint, l6_pt_itz]
        rw [sub_self, norm_zero]
        exact mul_nonneg hClip00 hδnonneg
    · change ‖l6_gaussPoint κ Gx x (S.iY k) -
          l6_gaussPoint κ Gx ηx (S.iY k)‖ ≤ Clip0 * δ
      simp only [l6_gaussPoint, l6_pt_iY]
      have h := l6_gxK_sub_norm_le S Gx ρ₀ C₀ hρ₀ hdisc hLip κ hκnorm hxmem hηmem k
      calc ‖l6_gxK κ (Gx x k) - l6_gxK κ (Gx ηx k)‖
          ≤ max C₀ 0 * δ := by simpa [δ] using h
        _ ≤ Clip0 * δ := mul_le_mul_of_nonneg_right hClip0C0 hδnonneg
  have heval_diff : ∀ j : Fin (n ℓ),
      ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x) (S.powY (J ℓ) (P ℓ j)) -
        MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
          (S.powY (J ℓ) (P ℓ j))‖ ≤ Rpt ^ (ℓ ^ Cpow) * (Clip0 * δ) := by
    intro j
    exact norm_aeval_sub_aeval_le (R := GaussCompletion M (S.h + 1)) hF_K
      (S.powY (J ℓ) (P ℓ j)) (l6_gaussPoint κ Gx x) (l6_gaussPoint κ Gx ηx)
      hRpt1 (mul_nonneg hClip00 hδnonneg) hptX_coord hptY_coord hpxy_diff
      (hpowdeg_le j)
  have hRptpow_bound : Rpt ^ (ℓ ^ Cpow) * Clip0 ≤ Klip ℓ := by
    have hpow_le : Rpt ^ (ℓ ^ Cpow) ≤ b ^ (ℓ ^ ClipExp) := by
      have h1 : Rpt ^ (ℓ ^ Cpow) ≤ (b ^ Mpt) ^ (ℓ ^ Cpow) :=
        pow_le_pow_left₀ hRpt0 hMpt _
      have h2 : (b ^ Mpt) ^ (ℓ ^ Cpow) = b ^ (Mpt * ℓ ^ Cpow) := by
        rw [← pow_mul]
      have h3 : Mpt * ℓ ^ Cpow ≤ ℓ * ℓ ^ Cpow := Nat.mul_le_mul_right _ hℓMpt
      have h4 : ℓ * ℓ ^ Cpow = ℓ ^ ClipExp := by
        dsimp only [ClipExp]; rw [pow_succ']
      calc Rpt ^ (ℓ ^ Cpow) ≤ (b ^ Mpt) ^ (ℓ ^ Cpow) := h1
        _ = b ^ (Mpt * ℓ ^ Cpow) := h2
        _ ≤ b ^ (ℓ * ℓ ^ Cpow) := pow_le_pow_right₀ hb1' h3
        _ = b ^ (ℓ ^ ClipExp) := by rw [h4]
    have hcast : b ^ (ℓ ^ ClipExp) = b ^ ((ℓ : ℝ) ^ ClipExp) := by
      apply Eq.symm
      rw [← Real.rpow_natCast b (ℓ ^ ClipExp), Nat.cast_pow]
    calc Rpt ^ (ℓ ^ Cpow) * Clip0 ≤ b ^ (ℓ ^ ClipExp) * Clip0 :=
          mul_le_mul_of_nonneg_right hpow_le hClip00
      _ = Clip0 * b ^ ((ℓ : ℝ) ^ ClipExp) := by rw [hcast]; ring
      _ = Klip ℓ := rfl
  have hv_bound : ∀ j : Fin (n ℓ),
      ‖MvPolynomial.eval Yval (specP j)‖ ≤ max (εW ℓ) 0 + Klip ℓ * δ := by
    intro j
    have heq := hvx_eq j
    rw [heq]
    have htri : ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
          (S.powY (J ℓ) (P ℓ j))‖ ≤
        max ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
            (S.powY (J ℓ) (P ℓ j)) -
          MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j))‖
          ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j))‖ := by
      have h := IsUltrametricDist.norm_add_le_max
        (MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
            (S.powY (J ℓ) (P ℓ j)) -
          MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j)))
        (MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j)))
      have hsum : (MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
            (S.powY (J ℓ) (P ℓ j)) -
          MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j))) +
          MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j)) =
          MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
            (S.powY (J ℓ) (P ℓ j)) := by abel
      rwa [hsum] at h
    have hdiff_le : ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
          (S.powY (J ℓ) (P ℓ j)) -
        MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
          (S.powY (J ℓ) (P ℓ j))‖ ≤ Klip ℓ * δ := by
      refine (heval_diff j).trans ?_
      have hmul : Rpt ^ (ℓ ^ Cpow) * (Clip0 * δ) =
          (Rpt ^ (ℓ ^ Cpow) * Clip0) * δ := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hRptpow_bound hδnonneg
    have hptY_le : ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
          (S.powY (J ℓ) (P ℓ j))‖ ≤ max (εW ℓ) 0 := by
      rw [hpη_eq]
      exact hWbd j
    have hmax_le : max ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
            (S.powY (J ℓ) (P ℓ j)) -
          MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j))‖
          ‖MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx ηx)
            (S.powY (J ℓ) (P ℓ j))‖ ≤ max (εW ℓ) 0 + Klip ℓ * δ := by
      apply max_le
      · exact hdiff_le.trans (le_add_of_nonneg_left (le_max_right (εW ℓ) 0))
      · exact hptY_le.trans (le_add_of_nonneg_right (mul_nonneg (hKlip_nonneg ℓ) hδnonneg))
    exact htri.trans hmax_le
  let Mmat : Matrix (Fin (n ℓ)) (Fin (n ℓ)) (GaussCompletion M (S.h + 1)) :=
    Matrix.of fun a b => (specP a).coeff (cols ℓ b)
  let B : Matrix (Fin (n ℓ)) (Fin (n ℓ)) (GaussCompletion M (S.h + 1)) := Mmat.transpose
  have hBentry : ∀ i j : Fin (n ℓ), ‖B i j‖ ≤ Eseq ℓ := by
    intro i j
    have hcoeff : (specP j).coeff (cols ℓ i) =
        l6_baseToK S x (l6_baseCoeff S (P ℓ j) (cols ℓ i)) :=
      l6_baseCoeff_spec S x (P ℓ j) (cols ℓ i)
    have hdeg : (l6_baseCoeff S (P ℓ j) (cols ℓ i)).totalDegree ≤ Dℓ :=
      (l6_baseCoeff_totalDegree_le S (P ℓ j) (cols ℓ i)).trans
        (Finset.le_sup (s := Finset.univ) (f := fun k => (P ℓ k).totalDegree)
          (Finset.mem_univ j))
    have hnorm := l6_baseToK_norm_le S x (l6_baseCoeff S (P ℓ j) (cols ℓ i))
      hRball1 hxcoord hdeg
    change ‖(specP j).coeff (cols ℓ i)‖ ≤ Eseq ℓ
    rw [hcoeff]
    exact hnorm.trans hDleEℓ
  have hdetB_eq : B.det = l6_pivotDet S x (P ℓ) (cols ℓ) := by
    dsimp only [B, Mmat]
    rw [Matrix.det_transpose]
    rfl
  have hdetB_ge : b ^ (-((ℓ : ℝ) ^ Cinv)) ≤ ‖B.det‖ := by
    rw [hdetB_eq, hφdetℓ x]
    exact hφinvℓ x hxV hmark hball htiny
  have hδdet_pos : 0 < b ^ (-((ℓ : ℝ) ^ Cinv)) := Real.rpow_pos_of_pos hbpos _
  -- coefficient control and evaluation of an arbitrary span element
  have hterm_bound : ∀ (Q : {Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) //
        Q ∈ l6_relSpan S x (n ℓ) (P ℓ) ∧ Q ≠ 0}),
      ‖MvPolynomial.eval Yval Q.1‖ / max 1 (gaussNormMv Q.1) ≤
        Mcoef ℓ * (max (εW ℓ) 0 + Klip ℓ * δ) := by
    intro Q
    obtain ⟨c, hcsum⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (GaussCompletion M (S.h + 1))).mp Q.2.1
    let d : Fin (n ℓ) → GaussCompletion M (S.h + 1) :=
      fun b => Q.1.coeff (cols ℓ b)
    let Qnorm : ℝ := max 1 (gaussNormMv Q.1)
    have hQnormpos : 0 < Qnorm := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hQnorm_nonneg : 0 ≤ Qnorm := le_of_lt hQnormpos
    have hQeq : Q.1 = ∑ a : Fin (n ℓ), c a • specP a := hcsum.symm
    have hBmul : B.mulVec c = d := by
      funext b
      have hmatrix : (B.mulVec c) b = ∑ a : Fin (n ℓ), Mmat a b * c a := by
        simp only [B, Mmat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      rw [hmatrix]
      have hsumcoeff : (∑ a : Fin (n ℓ), Mmat a b * c a) =
          (∑ a : Fin (n ℓ), c a • specP a).coeff (cols ℓ b) := by
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]
        exact mul_comm _ _
      rw [hsumcoeff, ← hQeq]
    have hd_bound : ∀ b : Fin (n ℓ), ‖d b‖ ≤ Qnorm := by
      intro b
      exact (norm_coeff_le_gaussNormMv Q.1 (cols ℓ b)).trans (le_max_right _ _)
    have hc_bound0 := l6_matrix_solution_bound B d c (hEseq1 ℓ) hBentry
      hδdet_pos hdetB_ge hBmul hQnorm_nonneg hd_bound
    have hc_bound : ∀ a : Fin (n ℓ), ‖c a‖ ≤ Mcoef ℓ * Qnorm := by
      intro a
      refine (hc_bound0 a).trans ?_
      exact mul_le_mul_of_nonneg_right hMcoef_boundℓ hQnorm_nonneg
    have hVbound_nonneg : 0 ≤ max (εW ℓ) 0 + Klip ℓ * δ :=
      add_nonneg (le_max_right _ _) (mul_nonneg (hKlip_nonneg ℓ) hδnonneg)
    have hevalQ : MvPolynomial.eval Yval Q.1 =
        ∑ a : Fin (n ℓ), c a * MvPolynomial.eval Yval (specP a) := by
      rw [hQeq, MvPolynomial.eval_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.smul_eval]
    have hevalQ_le : ‖MvPolynomial.eval Yval Q.1‖ ≤
        Mcoef ℓ * Qnorm * (max (εW ℓ) 0 + Klip ℓ * δ) := by
      rw [hevalQ]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (mul_nonneg (hMcoef_nonneg ℓ) hQnorm_nonneg) hVbound_nonneg) ?_
      intro a _
      rw [norm_mul]
      have h1 : ‖c a‖ ≤ Mcoef ℓ * Qnorm := hc_bound a
      have h2 : ‖MvPolynomial.eval Yval (specP a)‖ ≤
          max (εW ℓ) 0 + Klip ℓ * δ := hv_bound a
      exact mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (hMcoef_nonneg ℓ) hQnorm_nonneg)
    have hratio : ‖MvPolynomial.eval Yval Q.1‖ / Qnorm ≤
        Mcoef ℓ * (max (εW ℓ) 0 + Klip ℓ * δ) := by
      rw [div_le_iff₀ hQnormpos]
      calc ‖MvPolynomial.eval Yval Q.1‖
          ≤ Mcoef ℓ * Qnorm * (max (εW ℓ) 0 + Klip ℓ * δ) := hevalQ_le
        _ = Mcoef ℓ * (max (εW ℓ) 0 + Klip ℓ * δ) * Qnorm := by ring
    simpa [Qnorm] using hratio
  dsimp only [l6_alpha]
  refine Real.iSup_le (fun Q => ?_) ?_
  · have hEq : Mcoef ℓ * (max (εW ℓ) 0 + Klip ℓ * δ) = ε ℓ + Kf ℓ * δ := by
      dsimp only [ε, Kf]; ring
    change ‖MvPolynomial.eval Yval Q.1‖ / max 1 (gaussNormMv Q.1) ≤ ε ℓ + Kf ℓ * δ
    rw [← hEq]
    exact hterm_bound Q
  have hRHS_nonneg : 0 ≤ ε ℓ + Kf ℓ * δ := by
    dsimp only [ε, Kf]
    exact add_nonneg (mul_nonneg (hMcoef_nonneg ℓ) (le_max_right _ _))
      (mul_nonneg (mul_nonneg (hMcoef_nonneg ℓ) (hKlip_nonneg ℓ)) hδnonneg)
  exact hRHS_nonneg

/-- L6-b auxiliary: a uniform moderate bound for `α_x` on the large fibre ball, obtained
from `l6_alpha_bddAbove` and the Lipschitz bound for `Gx`. -/
private theorem l6_alpha_bddAbove_moderate
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd)
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1) :
    ∃ B : ℕ → ℝ, Moderate 𝒰 ‖Gf.θ‖ B ∧ (∀ ℓ, 0 ≤ B ℓ) ∧
      ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
        (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
        l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤ B ℓ := by
  classical
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt hb
  let b : ℝ := ‖Gf.θ‖
  have hb_eq : b = ‖Gf.θ‖ := rfl
  have hbpos : 0 < b := by rw [hb_eq]; exact hb0
  have hbgt : 1 < b := by rw [hb_eq]; exact hb
  have hb1' : 1 ≤ b := le_of_lt hbgt
  have hB0 : 0 ≤ b := le_trans zero_le_one hb1'
  let ηx : Fin S.m → M := fun i => amb.ι (η i)
  have hmarkη : ∀ i, ηx (S.mark i) = amb.ι (Gf.marking i) := by
    intro i
    dsimp only [ηx]
    rw [H'.pt.marking i]
  have hηmem : ηx ∈ S.fibreBall Gf amb η ρ₀ := by
    refine ⟨hmarkη, fun j => ?_⟩
    dsimp only [ηx]
    rw [sub_self, norm_zero]
    exact hρ₀.le
  let Cg : ℝ := 1 + ∑ k : Fin S.D, discNorm ‖Gf.θ‖ (G k)
  have hCg1 : 1 ≤ Cg := by
    have hsum0 : 0 ≤ ∑ k : Fin S.D, discNorm ‖Gf.θ‖ (G k) :=
      Finset.sum_nonneg (fun k _ => by
        rw [discNorm]
        exact PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _))
    dsimp only [Cg]; linarith
  have hGk_le_Cg : ∀ k : Fin S.D, discNorm ‖Gf.θ‖ (G k) ≤ Cg := by
    intro k
    have hmem := Finset.single_le_sum (f := fun k : Fin S.D => discNorm ‖Gf.θ‖ (G k))
      (fun k _ => by
        rw [discNorm]
        exact PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _))
      (Finset.mem_univ k)
    dsimp only [Cg]; linarith
  let C0p : ℝ := max C₀ 0
  have hC0p0 : 0 ≤ C0p := le_max_right _ _
  let Cd : ℝ := max (max Cg (C0p * ρ₀)) ((S.D : ℝ) + 1)
  have hCd1 : 1 ≤ Cd := by
    have h1 : 1 ≤ max (max Cg (C0p * ρ₀)) ((S.D : ℝ) + 1) := by
      apply le_trans (le_trans hCg1 (le_max_left _ _)) (le_max_left _ _)
    exact h1
  have hCd0 : 0 ≤ Cd := le_trans zero_le_one hCd1
  have hCdD : (S.D : ℝ) + 1 ≤ Cd := le_max_right _ _
  have hCd_Cg : Cg ≤ Cd := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCd_C0ρ : C0p * ρ₀ ≤ Cd := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCdpos : 0 < Cd := lt_of_lt_of_le zero_lt_one hCd1
  obtain ⟨Mp, hM⟩ : ∃ Mp : ℕ, Cd ≤ b ^ Mp := by
    have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbgt
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop Cd)
    exact ⟨k0, hk0 k0 le_rfl⟩
  obtain ⟨CJ, hJb⟩ := hJ
  obtain ⟨CH, hHb⟩ := hH
  let Cmod : ℕ := CJ + CH + 2
  refine ⟨fun ℓ => b ^ ((ℓ : ℝ) ^ Cmod), ⟨Cmod, Filter.Eventually.of_forall fun ℓ => le_rfl⟩,
    fun ℓ => Real.rpow_nonneg hB0 _, ?_⟩
  have hge : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), max Mp 2 ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop _
  filter_upwards [hvert, hJb, hHb, hge] with ℓ hvertℓ hJℓ hHℓ hℓge
  have hℓM : Mp ≤ ℓ := le_trans (le_max_left _ _) hℓge
  have hℓ2 : 2 ≤ ℓ := le_trans (le_max_right _ _) hℓge
  have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  intro x hxV hmark hball
  have hxmem : x ∈ S.fibreBall Gf amb η ρ₀ := ⟨hmark, hball⟩
  have hsup_nonneg : 0 ≤ ⨆ j, ‖x j - amb.ι (η j)‖ :=
    Real.iSup_nonneg (fun j => norm_nonneg _)
  have hsup_le : (⨆ j, ‖x j - amb.ι (η j)‖) ≤ ρ₀ :=
    Real.iSup_le (fun j => hball j) hρ₀.le
  have hxdisc : ∀ k : Fin S.D, IsDisc b (Gx x k) := by
    intro k
    have h := hdisc x hxmem k
    rw [hb_eq]
    exact h
  have hGdisc : ∀ k : Fin S.D, IsDisc b (G k) := by
    intro k
    have h := H'.pt.disc k
    rw [hb_eq]
    exact h
  have hdiffdisc : ∀ k : Fin S.D, IsDisc b (Gx x k - G k) := by
    intro k
    have hsub := (PowerSeries.IsRestricted.subring (R := M) b).sub_mem
      (show Gx x k ∈ PowerSeries.IsRestricted.subring (R := M) b from hxdisc k)
      (show G k ∈ PowerSeries.IsRestricted.subring (R := M) b from hGdisc k)
    exact hsub
  have hGx_le_Cd : ∀ k : Fin S.D, discNorm b (Gx x k) ≤ Cd := by
    intro k
    have hlipk := hLip x hxmem ηx hηmem k
    have hdiff_bound : discNorm b (Gx x k - G k) ≤ C0p * ρ₀ := by
      have h1 : discNorm b (Gx x k - G k) ≤ C₀ * (⨆ j, ‖x j - amb.ι (η j)‖) := by
        have hlin := hlipk
        simpa only [b, ηx, hGη] using hlin
      have h2 : C₀ * (⨆ j, ‖x j - amb.ι (η j)‖) ≤ C0p * ρ₀ := by
        by_cases hC0 : 0 ≤ C₀
        · have hC0le : C₀ ≤ C0p := le_max_left _ _
          exact mul_le_mul hC0le hsup_le hsup_nonneg hC0p0
        · have hC0nn : C₀ ≤ 0 := le_of_not_ge hC0
          have hleft : C₀ * (⨆ j, ‖x j - amb.ι (η j)‖) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hC0nn hsup_nonneg
          have hright : 0 ≤ C0p * ρ₀ := mul_nonneg hC0p0 hρ₀.le
          linarith
      exact h1.trans h2
    have hadd := discNorm_add_le hbpos (hdiffdisc k) (hGdisc k)
      (f := Gx x k - G k) (g := G k)
    have hsum : Gx x k - G k + G k = Gx x k := by abel
    rw [hsum] at hadd
    exact hadd.trans (max_le (hdiff_bound.trans hCd_C0ρ) ((hGk_le_Cg k).trans hCd_Cg))
  have hYnorm : ∀ k : Fin S.D, ‖(l6_gxK κ (Gx x k)) ^ (J ℓ)‖ ≤ Cd ^ (J ℓ) := by
    intro k
    have h1 := isDisc_mono zero_lt_one hb1' (hxdisc k)
    have hκeq : l6_gxK κ (Gx x k) = κ ⟨Gx x k, h1.1⟩ := by
      dsimp only [l6_gxK]
      rw [dif_pos h1.1]
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [hκeq, hκnorm]
    change discNorm 1 (Gx x k) ≤ Cd
    exact h1.2.trans (hGx_le_Cd k)
  let Y : Fin S.D → GaussCompletion M (S.h + 1) :=
    fun k => (l6_gxK κ (Gx x k)) ^ (J ℓ)
  let R : ℝ := 1 + ∑ k : Fin S.D, ‖Y k‖
  have hR1 : 1 ≤ R := by
    have hsum0 : 0 ≤ ∑ k : Fin S.D, ‖Y k‖ :=
      Finset.sum_nonneg (fun k _ => norm_nonneg _)
    dsimp only [R]; linarith
  have hR_le_Cd : R ≤ Cd ^ (J ℓ + 1) := by
    have hsumY : ∑ k : Fin S.D, ‖Y k‖ ≤ (S.D : ℝ) * Cd ^ (J ℓ) := by
      calc ∑ k : Fin S.D, ‖Y k‖
          ≤ ∑ _k : Fin S.D, Cd ^ (J ℓ) :=
              Finset.sum_le_sum (fun k _ => hYnorm k)
        _ = (S.D : ℝ) * Cd ^ (J ℓ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow1 : 1 ≤ Cd ^ (J ℓ) := one_le_pow₀ hCd1
    have h1 : R ≤ 1 + (S.D : ℝ) * Cd ^ (J ℓ) := by dsimp only [R]; linarith
    have h2 : (1 : ℝ) + (S.D : ℝ) * Cd ^ (J ℓ) ≤
        Cd * Cd ^ (J ℓ) := by
      have : (1 : ℝ) + (S.D : ℝ) * Cd ^ (J ℓ) ≤ ((S.D : ℝ) + 1) * Cd ^ (J ℓ) := by
        have := mul_le_mul_of_nonneg_left hpow1 (by positivity : (0 : ℝ) ≤ 1)
        nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right hCdD (pow_nonneg hCd0 _))
    have h3 : Cd * Cd ^ (J ℓ) = Cd ^ (J ℓ + 1) := by rw [pow_succ']
    exact h1.trans (h2.trans_eq h3)
  have halpha_le : l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤ R ^ (Hd ℓ) := by
    dsimp only [l6_alpha]
    refine Real.iSup_le (fun Q => ?_) (pow_nonneg (le_trans zero_le_one hR1) (Hd ℓ))
    have hmem : Q.1 ∈ l6_zdegSubmodule (M := M) S (Hd ℓ) :=
      l6_relSpan_le_zdeg S x (n ℓ) (P ℓ) hvertℓ.degZ Q.2.1
    have hQdeg : ∀ ν ∈ Q.1.support, ∑ k : Fin S.D, ν k ≤ Hd ℓ := hmem
    have hYb : ∀ k : Fin S.D, ‖Y k‖ ≤ R := by
      intro k
      have hmemY := Finset.single_le_sum (f := fun k : Fin S.D => ‖Y k‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ k)
      dsimp only [R]
      linarith
    have heval := l6_norm_eval_le_of_zdeg S Q.1 hQdeg Y hR1 hYb
    have hdenpos : 0 < max 1 (gaussNormMv Q.1) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [div_le_iff₀ hdenpos]
    calc ‖MvPolynomial.eval Y Q.1‖
        ≤ gaussNormMv Q.1 * R ^ (Hd ℓ) := heval
      _ ≤ max 1 (gaussNormMv Q.1) * R ^ (Hd ℓ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (le_trans zero_le_one hR1) (Hd ℓ))
      _ = R ^ (Hd ℓ) * max 1 (gaussNormMv Q.1) := by ring
  have hRzero : 0 ≤ R := le_trans zero_le_one hR1
  have hRH_le : R ^ (Hd ℓ) ≤ (Cd ^ (J ℓ + 1)) ^ (Hd ℓ) :=
    pow_le_pow_left₀ hRzero hR_le_Cd _
  have hCd_le_b : Cd ^ ((J ℓ + 1) * Hd ℓ) ≤ b ^ ((ℓ : ℝ) ^ Cmod) := by
    have hpow_eq : (Cd ^ (J ℓ + 1)) ^ (Hd ℓ) = Cd ^ ((J ℓ + 1) * Hd ℓ) :=
      (pow_mul Cd (J ℓ + 1) (Hd ℓ)).symm
    have hJ1 : J ℓ + 1 ≤ 2 * ℓ ^ CJ := by
      have hpow1 : 1 ≤ ℓ ^ CJ := Nat.one_le_pow CJ ℓ (by omega)
      omega
    have hHle : Hd ℓ ≤ ℓ ^ CH := hHℓ
    have hprod : (J ℓ + 1) * Hd ℓ ≤ 2 * ℓ ^ (CJ + CH) := by
      calc (J ℓ + 1) * Hd ℓ ≤ (2 * ℓ ^ CJ) * ℓ ^ CH :=
            Nat.mul_le_mul hJ1 hHle
        _ = 2 * (ℓ ^ CJ * ℓ ^ CH) := by ring
        _ = 2 * ℓ ^ (CJ + CH) := by rw [← pow_add]
    have hprod_le : 2 * ℓ ^ (CJ + CH) ≤ ℓ ^ (CJ + CH + 1) := by
      have h2le : 2 ≤ ℓ := hℓ2
      rw [pow_succ']
      exact Nat.mul_le_mul_right (ℓ ^ (CJ + CH)) h2le
    have hMul : Mp * ((J ℓ + 1) * Hd ℓ) ≤ ℓ * ℓ ^ (CJ + CH + 1) :=
      Nat.mul_le_mul hℓM (hprod.trans hprod_le)
    have hExp : Mp * ((J ℓ + 1) * Hd ℓ) ≤ ℓ ^ Cmod := by
      have hM' : ℓ * ℓ ^ (CJ + CH + 1) = ℓ ^ (CJ + CH + 2) := by
        have h1 : ℓ ^ (CJ + CH + 2) = ℓ ^ (CJ + CH + 1) * ℓ := by
          rw [show CJ + CH + 2 = (CJ + CH + 1) + 1 by omega, pow_succ]
        rw [h1, mul_comm]
      have : CJ + CH + 2 = Cmod := rfl
      rw [hM'] at hMul; simpa [Cmod] using hMul
    have hcalc : Cd ^ ((J ℓ + 1) * Hd ℓ) ≤ (b ^ Mp) ^ ((J ℓ + 1) * Hd ℓ) :=
      pow_le_pow_left₀ hCd0 hM _
    have hcalc2 : (b ^ Mp) ^ ((J ℓ + 1) * Hd ℓ) = b ^ (Mp * ((J ℓ + 1) * Hd ℓ)) :=
      (pow_mul b Mp ((J ℓ + 1) * Hd ℓ)).symm
    have hcalc3 : b ^ (Mp * ((J ℓ + 1) * Hd ℓ)) ≤ b ^ (ℓ ^ Cmod) :=
      pow_le_pow_right₀ hb1' hExp
    have hcast : b ^ (ℓ ^ Cmod) = b ^ ((ℓ : ℝ) ^ Cmod) := by
      rw [← Real.rpow_natCast b (ℓ ^ Cmod), Nat.cast_pow]
    calc Cd ^ ((J ℓ + 1) * Hd ℓ)
        ≤ (b ^ Mp) ^ ((J ℓ + 1) * Hd ℓ) := hcalc
      _ = b ^ (Mp * ((J ℓ + 1) * Hd ℓ)) := hcalc2
      _ ≤ b ^ (ℓ ^ Cmod) := hcalc3
      _ = b ^ ((ℓ : ℝ) ^ Cmod) := hcast
  calc l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤ R ^ (Hd ℓ) := halpha_le
    _ ≤ (Cd ^ (J ℓ + 1)) ^ (Hd ℓ) := hRH_le
    _ = Cd ^ ((J ℓ + 1) * Hd ℓ) := (pow_mul Cd (J ℓ + 1) (Hd ℓ)).symm
    _ ≤ b ^ ((ℓ : ℝ) ^ Cmod) := hCd_le_b

/-- L6 helper B: smallness of `α_x` on the fibre ball: it is bounded by a negligible term
(from `W`-vanishing at `η`) plus a moderate multiple of `‖x - η‖` (from `hLip`). -/
theorem l6_alpha_small
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    (hκG : ∀ k, ∃ hk : IsDisc 1 (G k), Gk k = κ ⟨G k, hk⟩) :
    ∃ (ε K : ℕ → ℝ),
      Negligible 𝒰 ‖Gf.θ‖ ε ∧ Moderate 𝒰 ‖Gf.θ‖ K ∧
      ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
        (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
        (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
          ε ℓ + K ℓ * ⨆ j, ‖x j - amb.ι (η j)‖) ∧
        BddAbove (Set.range fun Q : {Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) //
            Q ∈ l6_relSpan S x (n ℓ) (P ℓ) ∧ Q ≠ 0} =>
          ‖MvPolynomial.eval (fun k : Fin S.D => (l6_gxK κ (Gx x k)) ^ (J ℓ)) Q.1‖ /
            max 1 (gaussNormMv Q.1)) := by
  classical
  have hbpos : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one Gf.one_lt_norm_theta
  obtain ⟨φ, cols, hφdeg, hφdet, hφV⟩ :=
    l6_pivot_minor H' J Hd n P hJ hH hn hP hvert
  obtain ⟨hφetaC, hφeta⟩ := l6_pivot_eta_lower_bound H' φ hφdeg hφV
  obtain ⟨Cinv, hφinv_point⟩ :=
    l6_pivot_inverse_moderate H' J Hd n P hJ hH hn hP hvert
      φ hφdeg ⟨hφetaC, hφeta⟩ ρ₀ hρ₀
  have hφinv : ∃ C : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C))) →
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C)) ≤ ‖l6_baseToK S x (φ ℓ)‖ :=
    ⟨Cinv, hφinv_point⟩
  obtain ⟨ε, K, Cr, hε, hK, hbound⟩ :=
    l6_span_bound H' J Hd n P hJ hH hn hP hvert
      Gx hGη ρ₀ C₀ hρ₀ hdisc hLip hDiff κ hκC hκt hκnorm hκG
      φ cols hφdet hφV hφinv
  obtain ⟨B, hBmod, hBnonneg, hBbd⟩ :=
    l6_alpha_bddAbove_moderate H' J Hd n P hJ hH hvert
      Gx hGη ρ₀ C₀ hρ₀ hdisc hLip κ hκC hκt hκnorm
  have hKposmod : Moderate 𝒰 ‖Gf.θ‖ (fun ℓ => max (K ℓ) 0) := by
    obtain ⟨CK, hCK⟩ := hK
    refine ⟨CK, ?_⟩
    filter_upwards [hCK] with ℓ hℓ
    exact max_le hℓ (Real.rpow_nonneg hbpos.le _)
  have hPowmod : Moderate 𝒰 ‖Gf.θ‖ (fun ℓ => ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) :=
    ⟨Cr, Filter.Eventually.of_forall fun ℓ => le_rfl⟩
  have hKoutmod : Moderate 𝒰 ‖Gf.θ‖
      (fun ℓ => B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) :=
    Moderate.mul H'.free Gf.one_lt_norm_theta hBmod hPowmod
      hBnonneg (fun ℓ => Real.rpow_nonneg hbpos.le _)
  have hKtotmod : Moderate 𝒰 ‖Gf.θ‖
      (fun ℓ => max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) :=
    Moderate.add H'.free Gf.one_lt_norm_theta hKposmod hKoutmod
      (fun ℓ => le_max_right _ _)
      (fun ℓ => mul_nonneg (hBnonneg ℓ) (Real.rpow_nonneg hbpos.le _))
  have hεposneg : Negligible 𝒰 ‖Gf.θ‖ (fun ℓ => max (ε ℓ) 0) := by
    intro C
    filter_upwards [hε C] with ℓ hℓ
    exact max_le hℓ (Real.rpow_nonneg hbpos.le _)
  refine ⟨fun ℓ => max (ε ℓ) 0,
    fun ℓ => max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr),
    hεposneg, hKtotmod, ?_⟩
  filter_upwards [hbound, hBbd, hvert] with ℓ hboundℓ hBbdℓ hvertℓ
  intro x hx hmark hball
  refine ⟨?_, l6_alpha_bddAbove S κ Gx x (J ℓ) (Hd ℓ) (n ℓ) (P ℓ) hvertℓ.degZ⟩
  let δ : ℝ := ⨆ j, ‖x j - amb.ι (η j)‖
  have hδnonneg : 0 ≤ δ := Real.iSup_nonneg (fun j => norm_nonneg _)
  have hδbdd : BddAbove (Set.range fun j => ‖x j - amb.ι (η j)‖) :=
    ⟨ρ₀, by rintro _ ⟨j, rfl⟩; exact hball j⟩
  have hKout0 : 0 ≤ B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) :=
    mul_nonneg (hBnonneg ℓ) (Real.rpow_nonneg hbpos.le _)
  by_cases hδle : δ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))
  · have htin : ∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)) :=
      fun j => (le_ciSup hδbdd j).trans hδle
    have hα := hboundℓ x hx hmark hball htin
    have hmul : K ℓ * δ ≤
        (max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) * δ :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_left (K ℓ) 0]) hδnonneg
    calc l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤ ε ℓ + K ℓ * δ := hα
      _ ≤ max (ε ℓ) 0 + (max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) * δ := by
          have hεle : ε ℓ ≤ max (ε ℓ) 0 := le_max_left _ _
          linarith
  · have hδge : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)) < δ := lt_of_not_ge hδle
    have hαleB : l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤ B ℓ := hBbdℓ x hx hmark hball
    have hpowpos : 0 < ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) := Real.rpow_pos_of_pos hbpos _
    have hinv : ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)) * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) = 1 := by
      rw [← Real.rpow_add hbpos]
      have hzero : -((ℓ : ℝ) ^ Cr) + (ℓ : ℝ) ^ Cr = 0 := by ring
      rw [hzero, Real.rpow_zero]
    have hone : 1 ≤ ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * δ := by
      calc (1 : ℝ) = ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)) := by
            rw [mul_comm]; exact hinv.symm
        _ ≤ ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * δ :=
            mul_le_mul_of_nonneg_left hδge.le hpowpos.le
    have hBle : B ℓ ≤ B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * δ := by
      calc B ℓ = B ℓ * 1 := (mul_one _).symm
        _ ≤ B ℓ * (‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * δ) :=
            mul_le_mul_of_nonneg_left hone (hBnonneg ℓ)
        _ = B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * δ := by ring
    have hKtot0 : 0 ≤ max (K ℓ) 0 := le_max_right _ _
    have hleKtot : B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * δ ≤
        (max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) * δ := by
      rw [add_mul]
      have : 0 ≤ max (K ℓ) 0 * δ := mul_nonneg hKtot0 hδnonneg
      linarith
    change l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤ max (ε ℓ) 0 +
      (max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) * δ
    have hε0 : 0 ≤ max (ε ℓ) 0 := le_max_right _ _
    calc l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤ B ℓ := hαleB
      _ ≤ B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr) * δ := hBle
      _ ≤ (max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) * δ := hleKtot
      _ ≤ max (ε ℓ) 0 + (max (K ℓ) 0 + B ℓ * ‖Gf.θ‖ ^ ((ℓ : ℝ) ^ Cr)) * δ := by linarith

/-! ### Helpers for the L6-c stability statement -/

/-- `P` has `Z`-degree at most `d` (the sum of exponents on the `Z`-variables). -/
private def l6_ZdegLe (S : FrobSystem 𝔽) (P : MvPolynomial (Fin S.NN) 𝔽) (d : ℕ) : Prop :=
  ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ d

private lemma l6_ZdegLe_C (S : FrobSystem 𝔽) (c : 𝔽) :
    l6_ZdegLe S (MvPolynomial.C c) 0 := by
  classical
  intro μ hμ
  by_cases hc : c = 0
  · have hC0 : (MvPolynomial.C c : MvPolynomial (Fin S.NN) 𝔽) = 0 := by
      rw [hc]; simp
    rw [hC0, MvPolynomial.support_zero] at hμ
    simp at hμ
  · have hμ0 : μ = 0 := by
      rw [MvPolynomial.support_C] at hμ
      simp [hc] at hμ
      exact hμ
    subst hμ0
    simp

private lemma l6_ZdegLe_zero (S : FrobSystem 𝔽) :
    l6_ZdegLe S (0 : MvPolynomial (Fin S.NN) 𝔽) 0 := by
  intro μ hμ
  simp at hμ

private lemma l6_ZdegLe_add (S : FrobSystem 𝔽) {P Q : MvPolynomial (Fin S.NN) 𝔽} {d e : ℕ}
    (hP : l6_ZdegLe S P d) (hQ : l6_ZdegLe S Q e) :
    l6_ZdegLe S (P + Q) (max d e) := by
  intro μ hμ
  have hsub := MvPolynomial.support_add (p := P) (q := Q) hμ
  rcases Finset.mem_union.mp hsub with h | h
  · exact (hP μ h).trans (le_max_left _ _)
  · exact (hQ μ h).trans (le_max_right _ _)

private lemma l6_ZdegLe_neg (S : FrobSystem 𝔽) {P : MvPolynomial (Fin S.NN) 𝔽} {d : ℕ}
    (hP : l6_ZdegLe S P d) : l6_ZdegLe S (-P) d := by
  intro μ hμ
  have hmem : μ ∈ P.support := by
    by_contra h
    have hc : P.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp h
    have hcoeff : (-P).coeff μ = 0 := by
      rw [MvPolynomial.coeff_neg, hc, neg_zero]
    exact (MvPolynomial.mem_support_iff.mp hμ) hcoeff
  exact hP μ hmem

private lemma l6_ZdegLe_mul (S : FrobSystem 𝔽) {P Q : MvPolynomial (Fin S.NN) 𝔽} {d e : ℕ}
    (hP : l6_ZdegLe S P d) (hQ : l6_ZdegLe S Q e) :
    l6_ZdegLe S (P * Q) (d + e) := by
  classical
  intro μ hμ
  obtain ⟨α, hα, β, hβ, rfl⟩ :=
    Finset.mem_add.1 (MvPolynomial.support_mul P Q hμ)
  have hsum : ∑ k : Fin S.D, (α + β) (S.iY k) =
      (∑ k : Fin S.D, α (S.iY k)) + ∑ k : Fin S.D, β (S.iY k) := by
    simp [Finsupp.add_apply, Finset.sum_add_distrib]
  rw [hsum]
  exact add_le_add (hP α hα) (hQ β hβ)

private lemma l6_ZdegLe_pow (S : FrobSystem 𝔽) {P : MvPolynomial (Fin S.NN) 𝔽} {d : ℕ}
    (hP : l6_ZdegLe S P d) (n : ℕ) :
    l6_ZdegLe S (P ^ n) (n * d) := by
  induction n with
  | zero =>
      simpa using l6_ZdegLe_C S 1
  | succ n ih =>
      rw [pow_succ]
      have h1 := l6_ZdegLe_mul S ih hP
      simpa [Nat.succ_mul, add_comm] using h1

private lemma l6_ZdegLe_sum {S : FrobSystem 𝔽} {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial (Fin S.NN) 𝔽} {d : ℕ}
    (hf : ∀ i ∈ s, l6_ZdegLe S (f i) d) :
    l6_ZdegLe S (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro μ hμ
      simp at hμ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := l6_ZdegLe_add S (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simpa using h1

private lemma l6_ZdegLe_prod {S : FrobSystem 𝔽} {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial (Fin S.NN) 𝔽} {d : ι → ℕ}
    (hf : ∀ i ∈ s, l6_ZdegLe S (f i) (d i)) :
    l6_ZdegLe S (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l6_ZdegLe_C (S := S) 1
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 := l6_ZdegLe_mul S (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact h1

private lemma l6_ZdegLe_aeval (S : FrobSystem 𝔽)
    (g : Fin S.NN → MvPolynomial (Fin S.NN) 𝔽) {H : ℕ}
    (P : MvPolynomial (Fin S.NN) 𝔽)
    (hP : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H)
    (hg : ∀ i, l6_ZdegLe S (g i) (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1)) :
    l6_ZdegLe S (MvPolynomial.aeval (R := 𝔽) g P) H := by
  classical
  have hsum_eq : MvPolynomial.aeval (R := 𝔽) g P =
      ∑ μ ∈ P.support, MvPolynomial.aeval (R := 𝔽) g
        (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    exact map_sum (MvPolynomial.aeval (R := 𝔽) g) _ _
  rw [hsum_eq]
  refine l6_ZdegLe_sum P.support ?_
  intro μ hμ
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial]
  have hC : l6_ZdegLe S (MvPolynomial.C (P.coeff μ)) 0 := l6_ZdegLe_C S _
  have hprod : l6_ZdegLe S (μ.prod fun i e => g i ^ e) H := by
    rw [Finsupp.prod]
    have hprod' : l6_ZdegLe S (∏ i ∈ μ.support, g i ^ μ i)
        (∑ i ∈ μ.support, μ i * (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1)) := by
      refine l6_ZdegLe_prod μ.support ?_
      intro i hi
      simpa using l6_ZdegLe_pow S (hg i) (μ i)
    have hsplit : (∑ i ∈ μ.support, μ i * (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1)) =
        ∑ k : Fin S.D, μ (S.iY k) := by
      have h1 : (∑ i ∈ μ.support, μ i * (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1)) =
          ∑ i : Fin S.NN, μ i * (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1) := by
        rw [Finset.sum_subset (Finset.subset_univ _)]
        intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
      rw [h1, Fin.sum_univ_add]
      simp [FrobSystem.iY]
    intro ν hν
    exact (hprod' ν hν).trans (by rw [hsplit]; exact hP μ hμ)
  have hmul := l6_ZdegLe_mul S hC hprod
  simpa using hmul

private lemma l6_ZdegLe_of_isBase (S : FrobSystem 𝔽)
    {P : MvPolynomial (Fin S.NN) 𝔽} (hP : S.IsBase P) :
    l6_ZdegLe S P 0 := by
  intro μ hμ
  have h0 : ∑ k : Fin S.D, μ (S.iY k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact hP μ hμ k
  exact h0.le

private lemma l6_ZdegLe_X_base (S : FrobSystem 𝔽) (i : Fin (S.m + (S.h + 1))) :
    l6_ZdegLe S (MvPolynomial.X (Fin.castAdd S.D i)) 0 := by
  classical
  intro μ hμ
  rw [MvPolynomial.support_X] at hμ
  have hμeq : μ = Finsupp.single (Fin.castAdd S.D i) 1 := by simpa using hμ
  subst hμeq
  have hzero : ∑ k : Fin S.D,
      (Finsupp.single (Fin.castAdd S.D i) (1 : ℕ)) (S.iY k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [Finsupp.single_eq_of_ne]
    intro h
    have hval := congrArg (fun x : Fin S.NN => (x : ℕ)) h
    simp only [FrobSystem.iY, Fin.val_natAdd, Fin.val_castAdd] at hval
    have hi := i.isLt
    omega
  exact hzero.le

private lemma l6_ZdegLe_X_Y (S : FrobSystem 𝔽) (k : Fin S.D) :
    l6_ZdegLe S (MvPolynomial.X (S.iY k)) 1 := by
  classical
  intro μ hμ
  rw [MvPolynomial.support_X] at hμ
  have hμeq : μ = Finsupp.single (S.iY k) 1 := by simpa using hμ
  subst hμeq
  have hsum : ∑ l : Fin S.D, (Finsupp.single (S.iY k) (1 : ℕ)) (S.iY l) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      rw [Finsupp.single_eq_of_ne]
      intro h
      apply hlk
      apply Fin.ext
      have hv := congrArg (fun x : Fin S.NN => (x : ℕ)) h
      simp only [FrobSystem.iY, Fin.val_natAdd] at hv
      omega
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  exact hsum.le

/-- The affine Frobenius substitution `P ↦ P(x^{[Q]}, t, z, A^{[J]} Z + b^{[J]})` on base
polynomials. -/
noncomputable def l6_PhiJPoly (S : FrobSystem 𝔽) (J : ℕ) :
    Fin S.NN → MvPolynomial (Fin S.NN) 𝔽 :=
  Fin.append
    (Fin.append (fun i : Fin S.m => MvPolynomial.X (S.ix i) ^ Fintype.card 𝔽)
      (fun t : Fin (S.h + 1) => MvPolynomial.X (S.itz t)))
    (fun k : Fin S.D =>
      (∑ l : Fin S.D, (S.liftXT (S.A k l)) ^ J * MvPolynomial.X (S.iY l)) +
        (S.liftXT (S.b k)) ^ J)

noncomputable def l6_PhiJAct (S : FrobSystem 𝔽) (J : ℕ)
    (P : MvPolynomial (Fin S.NN) 𝔽) : MvPolynomial (Fin S.NN) 𝔽 :=
  MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) P

private lemma l6_PhiJPoly_ix (S : FrobSystem 𝔽) (J : ℕ) (i : Fin S.m) :
    l6_PhiJPoly S J (S.ix i) = MvPolynomial.X (S.ix i) ^ Fintype.card 𝔽 := by
  simp [l6_PhiJPoly, FrobSystem.ix]

private lemma l6_PhiJPoly_itz (S : FrobSystem 𝔽) (J : ℕ) (t : Fin (S.h + 1)) :
    l6_PhiJPoly S J (S.itz t) = MvPolynomial.X (S.itz t) := by
  simp [l6_PhiJPoly, FrobSystem.itz]

private lemma l6_PhiJPoly_iY (S : FrobSystem 𝔽) (J : ℕ) (k : Fin S.D) :
    l6_PhiJPoly S J (S.iY k) =
      (∑ l : Fin S.D, (S.liftXT (S.A k l)) ^ J * MvPolynomial.X (S.iY l)) +
        (S.liftXT (S.b k)) ^ J := by
  simp [l6_PhiJPoly, FrobSystem.iY]

private lemma l6_PhiJPoly_ZdegLe (S : FrobSystem 𝔽) (J : ℕ) :
    ∀ i : Fin S.NN, l6_ZdegLe S (l6_PhiJPoly S J i)
      (if (i : ℕ) < S.m + (S.h + 1) then 0 else 1) := by
  intro i
  refine Fin.addCases (fun v => ?_) (fun k => ?_) i
  · have hlt : ((Fin.castAdd S.D v : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp
    rw [if_pos hlt]
    refine Fin.addCases (fun j => ?_) (fun t => ?_) v
    · change l6_ZdegLe S (l6_PhiJPoly S J (S.ix j)) 0
      rw [l6_PhiJPoly_ix]
      change l6_ZdegLe S
        (MvPolynomial.X (Fin.castAdd S.D (Fin.castAdd (S.h + 1) j)) ^
          Fintype.card 𝔽) 0
      have h := l6_ZdegLe_pow S (l6_ZdegLe_X_base S (Fin.castAdd (S.h + 1) j))
        (Fintype.card 𝔽)
      simpa using h
    · change l6_ZdegLe S (l6_PhiJPoly S J (S.itz t)) 0
      rw [l6_PhiJPoly_itz]
      change l6_ZdegLe S (MvPolynomial.X (Fin.castAdd S.D (Fin.natAdd S.m t))) 0
      exact l6_ZdegLe_X_base S (Fin.natAdd S.m t)
  · have hnot : ¬ ((Fin.natAdd (S.m + (S.h + 1)) k : Fin S.NN) : ℕ) <
        S.m + (S.h + 1) := by simp
    rw [if_neg hnot]
    change l6_ZdegLe S (l6_PhiJPoly S J (S.iY k)) 1
    rw [l6_PhiJPoly_iY]
    have hA : ∀ l : Fin S.D,
        l6_ZdegLe S ((S.liftXT (S.A k l)) ^ J * MvPolynomial.X (S.iY l)) 1 := by
      intro l
      have h1 : l6_ZdegLe S ((S.liftXT (S.A k l)) ^ J) 0 := by
        simpa using l6_ZdegLe_pow S
          (l6_ZdegLe_of_isBase S (l6_liftXT_isBase S (S.A k l))) J
      have h2 := l6_ZdegLe_mul S h1 (l6_ZdegLe_X_Y S l)
      simpa using h2
    have hsum : l6_ZdegLe S
        (∑ l : Fin S.D, (S.liftXT (S.A k l)) ^ J * MvPolynomial.X (S.iY l)) 1 :=
      l6_ZdegLe_sum Finset.univ (fun l _ => hA l)
    have hbT : l6_ZdegLe S ((S.liftXT (S.b k)) ^ J) 0 := by
      simpa using l6_ZdegLe_pow S
        (l6_ZdegLe_of_isBase S (l6_liftXT_isBase S (S.b k))) J
    have hadd := l6_ZdegLe_add S hsum hbT
    simpa using hadd

private lemma l6_sum_pow_char_pow {R : Type*} [CommRing R] {p k : ℕ}
    [CharP R p] [Fact p.Prime] [ExpChar R p] {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
      simp [zero_pow (pow_pos hp0 k).ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

private lemma l6_powY_X_ix (S : FrobSystem 𝔽) (J : ℕ) (i : Fin S.m) :
    S.powY J (MvPolynomial.X (S.ix i)) = MvPolynomial.X (S.ix i) := by
  change MvPolynomial.aeval (R := 𝔽)
    (fun i : Fin S.NN => if (i : ℕ) < S.m + (S.h + 1) then
      (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) else MvPolynomial.X i ^ J)
    (MvPolynomial.X (S.ix i)) = _
  rw [MvPolynomial.aeval_X]
  have h : ((S.ix i : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
    simp only [FrobSystem.ix, Fin.val_castAdd]
    have := i.isLt
    omega
  rw [if_pos h]

private lemma l6_powY_X_itz (S : FrobSystem 𝔽) (J : ℕ) (t : Fin (S.h + 1)) :
    S.powY J (MvPolynomial.X (S.itz t)) = MvPolynomial.X (S.itz t) := by
  change MvPolynomial.aeval (R := 𝔽)
    (fun i : Fin S.NN => if (i : ℕ) < S.m + (S.h + 1) then
      (MvPolynomial.X i : MvPolynomial (Fin S.NN) 𝔽) else MvPolynomial.X i ^ J)
    (MvPolynomial.X (S.itz t)) = _
  rw [MvPolynomial.aeval_X]
  have h : ((S.itz t : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
    simp only [FrobSystem.itz, Fin.val_castAdd, Fin.val_natAdd]
    have := t.isLt
    omega
  rw [if_pos h]

private lemma l6_powY_X_Y (S : FrobSystem 𝔽) (J : ℕ) (k : Fin S.D) :
    S.powY J (MvPolynomial.X (S.iY k)) = MvPolynomial.X (S.iY k) ^ J := by
  simp [FrobSystem.powY, FrobSystem.iY]

private lemma l6_powY_rename_ix (S : FrobSystem 𝔽) (J : ℕ)
    (c : MvPolynomial (Fin S.m) 𝔽) :
    S.powY J (MvPolynomial.rename S.ix c) = MvPolynomial.rename S.ix c := by
  let L : MvPolynomial (Fin S.m) 𝔽 →+* MvPolynomial (Fin S.NN) 𝔽 :=
    (S.powY J).toRingHom.comp (MvPolynomial.rename S.ix).toRingHom
  let R : MvPolynomial (Fin S.m) 𝔽 →+* MvPolynomial (Fin S.NN) 𝔽 :=
    (MvPolynomial.rename S.ix).toRingHom
  have h : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [L, R, FrobSystem.powY]
    · intro i
      simp [L, R, l6_powY_X_ix]
  exact DFunLike.congr_fun h c

private lemma l6_powY_liftXT (S : FrobSystem 𝔽) (J : ℕ)
    (a : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    S.powY J (S.liftXT a) = S.liftXT a := by
  classical
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [show S.liftXT (p + q) = S.liftXT p + S.liftXT q by
        simp [FrobSystem.liftXT, Polynomial.eval₂_add], map_add, hp, hq]
  | monomial n c =>
      have h1 : S.liftXT (Polynomial.monomial n c) =
          MvPolynomial.rename S.ix c * MvPolynomial.X (S.itz 0) ^ n := by
        simp [FrobSystem.liftXT, Polynomial.eval₂_monomial, mul_comm]
      rw [h1, map_mul, map_pow, l6_powY_rename_ix, l6_powY_X_itz]

private lemma l6_PhiJ_powYPoly_Y (S : FrobSystem 𝔽) {J : ℕ}
    (hJ : ∃ k, J = ringChar 𝔽 ^ k) (k : Fin S.D) :
    S.powY J (l6_PhiJPoly S J (S.iY k)) = (S.PhiPoly (S.iY k)) ^ J := by
  classical
  haveI : Fact (ringChar 𝔽).Prime := ⟨CharP.char_is_prime 𝔽 (ringChar 𝔽)⟩
  obtain ⟨kk, rfl⟩ := hJ
  rw [l6_PhiJPoly_iY]
  have hPhi : S.PhiPoly (S.iY k) =
      (∑ l : Fin S.D, S.liftXT (S.A k l) * MvPolynomial.X (S.iY l)) +
        S.liftXT (S.b k) := by
    simp [FrobSystem.PhiPoly, FrobSystem.iY]
  rw [hPhi, map_add, map_pow, l6_powY_liftXT, map_sum]
  have hterm : ∀ l : Fin S.D,
      S.powY (ringChar 𝔽 ^ kk)
        ((S.liftXT (S.A k l)) ^ (ringChar 𝔽 ^ kk) *
          MvPolynomial.X (S.iY l)) =
        (S.liftXT (S.A k l)) ^ (ringChar 𝔽 ^ kk) *
          (MvPolynomial.X (S.iY l)) ^ (ringChar 𝔽 ^ kk) := by
    intro l
    rw [map_mul, map_pow, l6_powY_liftXT, l6_powY_X_Y]
  simp_rw [hterm]
  rw [add_pow_char_pow, l6_sum_pow_char_pow Finset.univ
    (fun l => S.liftXT (S.A k l) * MvPolynomial.X (S.iY l))]
  congr 1
  simp_rw [mul_pow]

private lemma l6_PhiJ_powY (S : FrobSystem 𝔽) {J : ℕ}
    (hJ : ∃ k, J = ringChar 𝔽 ^ k) (P : MvPolynomial (Fin S.NN) 𝔽) :
    S.powY J (l6_PhiJAct S J P) =
      MvPolynomial.aeval (R := 𝔽) (S.PhiPoly) (S.powY J P) := by
  classical
  let L : MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.NN) 𝔽 :=
    (S.powY J).toRingHom.comp (MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J)).toRingHom
  let R : MvPolynomial (Fin S.NN) 𝔽 →+* MvPolynomial (Fin S.NN) 𝔽 :=
    (MvPolynomial.aeval (R := 𝔽) (S.PhiPoly)).toRingHom.comp (S.powY J).toRingHom
  have hLR : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [L, R, FrobSystem.powY]
    · intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change (S.powY J) (MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J)
              (MvPolynomial.X (S.ix j))) =
            MvPolynomial.aeval (R := 𝔽) (S.PhiPoly)
              (S.powY J (MvPolynomial.X (S.ix j)))
          rw [MvPolynomial.aeval_X, l6_PhiJPoly_ix, map_pow, l6_powY_X_ix]
          rw [MvPolynomial.aeval_X]
          simp [FrobSystem.PhiPoly, FrobSystem.ix]
        · change (S.powY J) (MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J)
              (MvPolynomial.X (S.itz t))) =
            MvPolynomial.aeval (R := 𝔽) (S.PhiPoly)
              (S.powY J (MvPolynomial.X (S.itz t)))
          rw [MvPolynomial.aeval_X, l6_PhiJPoly_itz, l6_powY_X_itz]
          rw [MvPolynomial.aeval_X]
          simp [FrobSystem.PhiPoly, FrobSystem.itz]
      · change (S.powY J) (MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J)
            (MvPolynomial.X (S.iY k))) =
          MvPolynomial.aeval (R := 𝔽) (S.PhiPoly)
            (S.powY J (MvPolynomial.X (S.iY k)))
        rw [MvPolynomial.aeval_X, l6_PhiJ_powYPoly_Y S hJ k, l6_powY_X_Y]
        rw [map_pow, MvPolynomial.aeval_X]
  exact DFunLike.congr_fun hLR P

private lemma l6_PhiJAct_ZdegLe (S : FrobSystem 𝔽) (J : ℕ)
    (P : MvPolynomial (Fin S.NN) 𝔽) {H : ℕ}
    (hP : ∀ μ ∈ P.support, ∑ k : Fin S.D, μ (S.iY k) ≤ H) :
    l6_ZdegLe S (l6_PhiJAct S J P) H :=
  l6_ZdegLe_aeval S (l6_PhiJPoly S J) P hP (l6_PhiJPoly_ZdegLe S J)

/-- Ring/algebra-hom view of `l6_specPoly` for generator-by-generator proofs. -/
private noncomputable def l6_specPolyHom (S : FrobSystem 𝔽)
    (xk : Fin S.m → GaussCompletion M (S.h + 1))
    (tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1)) :
    MvPolynomial (Fin S.NN) 𝔽 →ₐ[𝔽]
      MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
  MvPolynomial.aeval (R := 𝔽) (fun i : Fin S.NN =>
    if h : (i : ℕ) < S.m + (S.h + 1) then
      MvPolynomial.C (l6_pt xk tzk (fun _ : Fin S.D => (0 : GaussCompletion M (S.h + 1))) i)
    else
      MvPolynomial.X ⟨(i : ℕ) - (S.m + (S.h + 1)), by
        have hi := i.isLt
        simp only [FrobSystem.NN] at hi
        omega⟩)

/-- Compatibility of `l6_specPoly` with `S.liftXT`. -/
private lemma l6_specPoly_liftXT (S : FrobSystem 𝔽)
    (x : Fin S.m → M) (a : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
      (fun j => gaussVar M (S.h + 1) j) (S.liftXT a) =
      MvPolynomial.C (gaussPoly M (S.h + 1)
        (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
          (MvPolynomial.X (0 : Fin (S.h + 1))) a)) := by
  classical
  let xk := fun i => gaussC M (S.h + 1) (x i)
  let tzk := fun j => gaussVar M (S.h + 1) j
  have hspec_eq : ∀ P, l6_specPoly S xk tzk P = l6_specPolyHom S xk tzk P := fun _ => rfl
  have hspec_ix : ∀ i : Fin S.m,
      l6_specPolyHom S xk tzk (MvPolynomial.X (S.ix i)) = MvPolynomial.C (xk i) := by
    intro i
    have hlt : ((S.ix i : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp only [FrobSystem.ix, Fin.val_castAdd]; have := i.isLt; omega
    simp [l6_specPolyHom, hlt, l6_pt_ix]
  have hspec_itz : ∀ t : Fin (S.h + 1),
      l6_specPolyHom S xk tzk (MvPolynomial.X (S.itz t)) = MvPolynomial.C (tzk t) := by
    intro t
    have hlt : ((S.itz t : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp only [FrobSystem.itz, Fin.val_castAdd, Fin.val_natAdd]; have := t.isLt; omega
    simp [l6_specPolyHom, hlt, l6_pt_itz]
  have hspec_rename : ∀ c : MvPolynomial (Fin S.m) 𝔽,
      l6_specPolyHom S xk tzk (MvPolynomial.rename S.ix c) =
        MvPolynomial.C (gaussC M (S.h + 1) (aeval x c)) := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C r =>
        rw [MvPolynomial.rename_C, MvPolynomial.aeval_C]
        change l6_specPolyHom S xk tzk (algebraMap 𝔽 _ r) = _
        rw [AlgHom.commutes]
        rfl
    | add p q hp hq =>
        rw [map_add, map_add, map_add,
          (gaussC M (S.h + 1)).map_add, MvPolynomial.C_add, hp, hq]
    | mul_X p i hp =>
        rw [map_mul, map_mul, MvPolynomial.rename_X, hp, hspec_ix i,
          show aeval x (p * MvPolynomial.X i) = aeval x p * x i by
            rw [map_mul, MvPolynomial.aeval_X],
          (gaussC M (S.h + 1)).map_mul, MvPolynomial.C_mul]
  rw [hspec_eq]
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
      have hl : S.liftXT (p + q) = S.liftXT p + S.liftXT q := by
        simp [FrobSystem.liftXT, Polynomial.eval₂_add]
      have hg : gaussPoly M (S.h + 1)
          (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
            (MvPolynomial.X (0 : Fin (S.h + 1))) (p + q)) =
          gaussPoly M (S.h + 1)
            (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
              (MvPolynomial.X (0 : Fin (S.h + 1))) p) +
          gaussPoly M (S.h + 1)
            (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
              (MvPolynomial.X (0 : Fin (S.h + 1))) q) := by
        rw [Polynomial.eval₂_add, (gaussPoly M (S.h + 1)).map_add]
      rw [hl, map_add, hg, MvPolynomial.C_add, hp, hq]
  | monomial n c =>
      have h1 : S.liftXT (Polynomial.monomial n c) =
          MvPolynomial.rename S.ix c * MvPolynomial.X (S.itz 0) ^ n := by
        simp [FrobSystem.liftXT, Polynomial.eval₂_monomial, mul_comm]
      rw [h1, map_mul, map_pow, hspec_rename, hspec_itz 0,
        Polynomial.eval₂_monomial]
      have hgp : gaussPoly M (S.h + 1)
          (MvPolynomial.C (aeval x c) * MvPolynomial.X (0 : Fin (S.h + 1)) ^ n) =
          gaussC M (S.h + 1) (aeval x c) * gaussVar M (S.h + 1) 0 ^ n := by
        rw [(gaussPoly M (S.h + 1)).map_mul, (gaussPoly M (S.h + 1)).map_pow]
        have hC : gaussPoly M (S.h + 1) (MvPolynomial.C (aeval x c)) =
            gaussC M (S.h + 1) (aeval x c) := by
          change (gaussPoly M (S.h + 1)).comp MvPolynomial.C (aeval x c) =
            gaussC M (S.h + 1) (aeval x c)
          rfl
        have hX : gaussPoly M (S.h + 1) (MvPolynomial.X (0 : Fin (S.h + 1))) =
            gaussVar M (S.h + 1) 0 := by simp [gaussPoly, gaussVar]
        rw [hC, hX]
      rw [show (MvPolynomial.C.comp (aeval x).toRingHom) c = MvPolynomial.C (aeval x c) from rfl,
        hgp, MvPolynomial.C_mul, MvPolynomial.C_pow]

set_option maxHeartbeats 800000 in
/-- Specialization intertwines `l6_PhiJAct` with the `σ`-semilinear affine substitution. -/
private lemma l6_specPoly_l6_PhiJAct (S : FrobSystem 𝔽) (x : Fin S.m → M) (J : ℕ)
    (P : MvPolynomial (Fin S.NN) 𝔽)
    (σ : GaussCompletion M (S.h + 1) →+* GaussCompletion M (S.h + 1))
    (hσC : ∀ a : M, σ (gaussC M (S.h + 1) a) =
      gaussC M (S.h + 1) (a ^ Fintype.card 𝔽))
    (hσvar : ∀ t : Fin (S.h + 1), σ (gaussVar M (S.h + 1) t) =
      gaussVar M (S.h + 1) t) :
    l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
      (fun j => gaussVar M (S.h + 1) j) (l6_PhiJAct S J P) =
      l6_affineSubst S
        (fun i k => (l6_Ab S x i k) ^ J)
        (fun i => (l6_bvec S x i) ^ J)
        (MvPolynomial.map σ
          (l6_specPoly S (fun i => gaussC M (S.h + 1) (x i))
            (fun j => gaussVar M (S.h + 1) j) P)) := by
  classical
  let xk := fun i => gaussC M (S.h + 1) (x i)
  let tzk := fun j => gaussVar M (S.h + 1) j
  let aff := l6_affineSubst S (fun i k => (l6_Ab S x i k) ^ J) (fun i => (l6_bvec S x i) ^ J)
  let affHom : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) →ₐ[GaussCompletion M (S.h + 1)]
      MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    MvPolynomial.aeval (R := GaussCompletion M (S.h + 1))
      (fun i : Fin S.D =>
        (∑ k : Fin S.D, MvPolynomial.C ((l6_Ab S x i k) ^ J) * MvPolynomial.X k) +
          MvPolynomial.C ((l6_bvec S x i) ^ J))
  have hspec_ix : ∀ j : Fin S.m,
      l6_specPolyHom S xk tzk (MvPolynomial.X (S.ix j)) = MvPolynomial.C (xk j) := by
    intro j
    have hlt : ((S.ix j : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp only [FrobSystem.ix, Fin.val_castAdd]; have := j.isLt; omega
    simp [l6_specPolyHom, hlt, l6_pt_ix]
  have hspec_itz : ∀ t : Fin (S.h + 1),
      l6_specPolyHom S xk tzk (MvPolynomial.X (S.itz t)) = MvPolynomial.C (tzk t) := by
    intro t
    have hlt : ((S.itz t : Fin S.NN) : ℕ) < S.m + (S.h + 1) := by
      simp only [FrobSystem.itz, Fin.val_castAdd, Fin.val_natAdd]; have := t.isLt; omega
    simp [l6_specPolyHom, hlt, l6_pt_itz]
  have hspec_iY : ∀ k : Fin S.D,
      l6_specPolyHom S xk tzk (MvPolynomial.X (S.iY k)) = MvPolynomial.X k := by
    intro k
    simp [l6_specPolyHom, FrobSystem.iY]
  change l6_specPolyHom S xk tzk (MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) P) =
    affHom (MvPolynomial.map σ (l6_specPolyHom S xk tzk P))
  induction P using MvPolynomial.induction_on with
  | C c =>
      rw [MvPolynomial.aeval_C]
      change l6_specPolyHom S xk tzk (algebraMap 𝔽 _ c) =
        affHom (MvPolynomial.map σ (l6_specPolyHom S xk tzk (algebraMap 𝔽 _ c)))
      rw [AlgHom.commutes]
      change MvPolynomial.C (gaussC M (S.h + 1) (algebraMap 𝔽 M c)) =
        affHom (MvPolynomial.map σ (MvPolynomial.C (gaussC M (S.h + 1) (algebraMap 𝔽 M c))))
      rw [MvPolynomial.map_C]
      change MvPolynomial.C (gaussC M (S.h + 1) (algebraMap 𝔽 M c)) =
        affHom (algebraMap _ _ (σ (gaussC M (S.h + 1) (algebraMap 𝔽 M c))))
      rw [AlgHom.commutes]
      change MvPolynomial.C (gaussC M (S.h + 1) (algebraMap 𝔽 M c)) =
        MvPolynomial.C (σ (gaussC M (S.h + 1) (algebraMap 𝔽 M c)))
      rw [hσC, ← map_pow, FiniteField.pow_card]
  | add p q hp hq =>
      have h1 : MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) (p + q) =
          MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) p +
          MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) q := map_add _ _ _
      have h2 : ∀ a b, l6_specPolyHom S xk tzk (a + b) =
          l6_specPolyHom S xk tzk a + l6_specPolyHom S xk tzk b := fun a b => map_add _ a b
      have h3 : ∀ a b : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)),
          MvPolynomial.map σ (a + b) = MvPolynomial.map σ a + MvPolynomial.map σ b :=
        fun a b => (MvPolynomial.map σ : _ →+* _).map_add a b
      have h4 : ∀ a b, affHom (a + b) = affHom a + affHom b := fun a b =>
        affHom.toRingHom.map_add a b
      rw [h1, h2, h2, h3, h4, hp, hq]
  | mul_X p i hp =>
      have h1 : MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) (p * MvPolynomial.X i) =
          MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) p *
          MvPolynomial.aeval (R := 𝔽) (l6_PhiJPoly S J) (MvPolynomial.X i) := map_mul _ _ _
      have h2 : ∀ a b, l6_specPolyHom S xk tzk (a * b) =
          l6_specPolyHom S xk tzk a * l6_specPolyHom S xk tzk b := fun a b => map_mul _ a b
      have h3 : ∀ a b : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)),
          MvPolynomial.map σ (a * b) = MvPolynomial.map σ a * MvPolynomial.map σ b :=
        fun a b => RingHom.map_mul (MvPolynomial.map σ) a b
      have h4 : ∀ a b, affHom (a * b) = affHom a * affHom b := fun a b =>
        affHom.toRingHom.map_mul a b
      rw [h1, h2, h2, h3, h4, hp]
      refine congrArg (affHom (MvPolynomial.map σ (l6_specPolyHom S xk tzk p)) * ·) ?_
      rw [MvPolynomial.aeval_X]
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change l6_specPolyHom S xk tzk (l6_PhiJPoly S J (S.ix j)) =
            affHom (MvPolynomial.map σ (l6_specPolyHom S xk tzk (MvPolynomial.X (S.ix j))))
          rw [l6_PhiJPoly_ix, map_pow, hspec_ix, MvPolynomial.map_C, ← MvPolynomial.C_pow]
          change MvPolynomial.C (xk j ^ Fintype.card 𝔽) =
            affHom (algebraMap _ _ (σ (xk j)))
          rw [AlgHom.commutes]
          change MvPolynomial.C (xk j ^ Fintype.card 𝔽) = MvPolynomial.C (σ (xk j))
          simp only [xk, hσC, map_pow]
        · change l6_specPolyHom S xk tzk (l6_PhiJPoly S J (S.itz t)) =
            affHom (MvPolynomial.map σ (l6_specPolyHom S xk tzk (MvPolynomial.X (S.itz t))))
          rw [l6_PhiJPoly_itz, hspec_itz, MvPolynomial.map_C]
          change MvPolynomial.C (tzk t) = affHom (algebraMap _ _ (σ (tzk t)))
          rw [AlgHom.commutes]
          change MvPolynomial.C (tzk t) = MvPolynomial.C (σ (tzk t))
          rw [hσvar]
      · change l6_specPolyHom S xk tzk (l6_PhiJPoly S J (S.iY k)) =
          affHom (MvPolynomial.map σ (l6_specPolyHom S xk tzk (MvPolynomial.X (S.iY k))))
        rw [l6_PhiJPoly_iY, map_add, map_sum, map_pow,
          show l6_specPolyHom S xk tzk (S.liftXT (S.b k)) =
            MvPolynomial.C (l6_bvec S x k) from l6_specPoly_liftXT S x (S.b k),
          hspec_iY, MvPolynomial.map_X, ← MvPolynomial.C_pow]
        simp only [affHom, MvPolynomial.aeval_X]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_pow,
          show l6_specPolyHom S xk tzk (S.liftXT (S.A k l)) =
            MvPolynomial.C (l6_Ab S x k l) from l6_specPoly_liftXT S x (S.A k l),
          hspec_iY, ← MvPolynomial.C_pow]

set_option maxHeartbeats 800000 in
/-- An affine substitution with an invertible matrix is injective. -/
private lemma l6_affineSubst_injective (S : FrobSystem 𝔽)
    (Mmat Bmat : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)))
    (c : Fin S.D → GaussCompletion M (S.h + 1))
    (hBM : Bmat * Mmat = 1) :
    Function.Injective (l6_affineSubst S Mmat c) := by
  classical
  have hMB : Mmat * Bmat = 1 := mul_eq_one_comm.mp hBM
  let affM : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) →ₐ[GaussCompletion M (S.h + 1)]
      MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    MvPolynomial.aeval (R := GaussCompletion M (S.h + 1))
      (fun i : Fin S.D =>
        (∑ k : Fin S.D, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) + MvPolynomial.C (c i))
  let d : Fin S.D → GaussCompletion M (S.h + 1) :=
    fun i => -(∑ k : Fin S.D, Bmat i k * c k)
  let affB : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) →ₐ[GaussCompletion M (S.h + 1)]
      MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    MvPolynomial.aeval (R := GaussCompletion M (S.h + 1))
      (fun i : Fin S.D =>
        (∑ k : Fin S.D, MvPolynomial.C (Bmat i k) * MvPolynomial.X k) + MvPolynomial.C (d i))
  have he : ∀ i : Fin S.D, -(∑ k : Fin S.D, Mmat i k * d k) = c i := by
    intro i
    simp only [d, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have : ∀ l : Fin S.D,
        ∑ k : Fin S.D, Mmat i k * Bmat k l * c l = (Mmat * Bmat) i l * c l := by
      intro l; simp [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [this, hMB, Matrix.one_apply]
    simp
  have hright : ∀ Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)),
      affB (l6_affineSubst S Mmat c Q) = Q := by
    intro Q
    change affB (affM Q) = Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
        change affB (affM (algebraMap _ _ a)) = algebraMap _ _ a
        rw [AlgHom.commutes, AlgHom.commutes]
    | add p q hp hq =>
        have hM : affM (p + q) = affM p + affM q := affM.toRingHom.map_add p q
        have hB : ∀ a b, affB (a + b) = affB a + affB b := fun a b => affB.toRingHom.map_add a b
        rw [hM, hB, hp, hq]
    | mul_X p i hp =>
        have hM : affM (p * MvPolynomial.X i) = affM p * affM (MvPolynomial.X i) :=
          affM.toRingHom.map_mul p (MvPolynomial.X i)
        have hB : ∀ a b, affB (a * b) = affB a * affB b := fun a b => affB.toRingHom.map_mul a b
        have hBadd : ∀ a b, affB (a + b) = affB a + affB b := fun a b => affB.toRingHom.map_add a b
        rw [hM, hB, hp]
        refine congrArg (p * ·) ?_
        have hval : affM (MvPolynomial.X i) =
            (∑ k : Fin S.D, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) +
              MvPolynomial.C (c i) := MvPolynomial.aeval_X _ i
        rw [hval]
        have hBsum : ∀ s : Finset (Fin S.D),
            affB (∑ k ∈ s, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) =
            ∑ k ∈ s, affB (MvPolynomial.C (Mmat i k) * MvPolynomial.X k) := by
          intro s
          induction s using Finset.induction_on with
          | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact affB.toRingHom.map_zero
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, hBadd, ih]
        rw [hBadd, hBsum]
        have hterm : ∀ k : Fin S.D,
            affB (MvPolynomial.C (Mmat i k) * MvPolynomial.X k) =
            (∑ l : Fin S.D, MvPolynomial.C (Mmat i k * Bmat k l) * MvPolynomial.X l) +
              MvPolynomial.C (Mmat i k * d k) := by
          intro k
          rw [map_mul,
            show affB (MvPolynomial.C (Mmat i k)) = MvPolynomial.C (Mmat i k) by
              change affB (algebraMap _ _ (Mmat i k)) = _; rw [AlgHom.commutes]; rfl,
            show affB (MvPolynomial.X k) =
              (∑ l : Fin S.D, MvPolynomial.C (Bmat k l) * MvPolynomial.X l) +
                MvPolynomial.C (d k) from MvPolynomial.aeval_X _ k,
            mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [← mul_assoc, ← MvPolynomial.C_mul]
          · rw [← MvPolynomial.C_mul]
        have hcB : affB (MvPolynomial.C (c i)) = MvPolynomial.C (c i) := by
          change affB (algebraMap _ _ (c i)) = _; rw [AlgHom.commutes]; rfl
        rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, hcB,
          add_assoc]
        have hc0 : (∑ k : Fin S.D,
            (MvPolynomial.C (Mmat i k * d k) :
              MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)))) +
            MvPolynomial.C (c i) = 0 := by
          have hCsum : ∀ s : Finset (Fin S.D),
              ∑ k ∈ s, MvPolynomial.C (Mmat i k * d k) =
              (MvPolynomial.C (∑ k ∈ s, Mmat i k * d k) :
                MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) := by
            intro s
            induction s using Finset.induction_on with
            | empty => rw [Finset.sum_empty, Finset.sum_empty, MvPolynomial.C_0]
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, MvPolynomial.C_add]
          rw [hCsum Finset.univ, ← MvPolynomial.C_add, ← he i]
          simp
        rw [hc0, add_zero]
        rw [Finset.sum_comm]
        have hsum_l : ∀ l : Fin S.D,
            (∑ k : Fin S.D, MvPolynomial.C (Mmat i k * Bmat k l) * MvPolynomial.X l) =
            MvPolynomial.C ((Mmat * Bmat) i l) * MvPolynomial.X l := by
          intro l
          rw [← Finset.sum_mul]
          refine congrArg (· * MvPolynomial.X l) ?_
          have hCsum : ∀ s : Finset (Fin S.D),
              ∑ k ∈ s, MvPolynomial.C (Mmat i k * Bmat k l) =
              (MvPolynomial.C (∑ k ∈ s, Mmat i k * Bmat k l) :
                MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) := by
            intro s
            induction s using Finset.induction_on with
            | empty => rw [Finset.sum_empty, Finset.sum_empty, MvPolynomial.C_0]
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, MvPolynomial.C_add]
          exact hCsum Finset.univ
        rw [Finset.sum_congr rfl (fun l _ => hsum_l l), hMB]
        simp [Matrix.one_apply]
  exact Function.LeftInverse.injective hright

/-- Bordered determinant criterion for membership in the span of `n` polynomials in `Z`. -/
private lemma l6_span_mem_of_bordered {K : Type*} [Field K] {D n : ℕ}
    (v : Fin n → MvPolynomial (Fin D) K) (w : MvPolynomial (Fin D) K)
    (cols : Fin n → (Fin D →₀ ℕ))
    (hdet : (Matrix.of fun a b : Fin n => (v a).coeff (cols b)).det ≠ 0)
    (hborder : ∀ β : Fin D →₀ ℕ,
      (Matrix.of fun i j : Fin (n + 1) =>
        (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
          (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j)).det = 0) :
    w ∈ Submodule.span K (Set.range v) := by
  classical
  let d : K := (Matrix.of fun a b : Fin n => (v a).coeff (cols b)).det
  let c : Fin n → K := fun r =>
    -((-1 : K) ^ (r.val + 1) *
      (Matrix.of fun a b : Fin n =>
        (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v (r.succ.succAbove a)).coeff
          (cols b)).det)
  have heq : d • w = ∑ r : Fin n, c r • v r := by
    apply MvPolynomial.ext
    intro β
    have h0 := hborder β
    have hcomp := Matrix.det_succ_column_zero
      (Matrix.of fun i j : Fin (n + 1) =>
        (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
          (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j))
    rw [hcomp, Fin.sum_univ_succ] at h0
    have hlead : ((-1 : K) ^ ((0 : Fin (n + 1)) : ℕ) *
        (Matrix.of fun i j : Fin (n + 1) =>
          (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
            (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j)) 0 0 *
        ((Matrix.of fun i j : Fin (n + 1) =>
          (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
            (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j)).submatrix
          (Fin.succAbove 0) Fin.succ).det) = d * w.coeff β := by
      have hsub : ((Matrix.of fun i j : Fin (n + 1) =>
          (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
            (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j)).submatrix
          (Fin.succAbove 0) Fin.succ) =
          Matrix.of fun a b : Fin n => (v a).coeff (cols b) := by
        ext a b
        simp [Fin.succAbove_zero]
      rw [hsub]
      simp [d, mul_comm]
    have htail : (∑ r : Fin n,
        (-1 : K) ^ (r.succ : ℕ) *
          (Matrix.of fun i j : Fin (n + 1) =>
            (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
              (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j)) r.succ 0 *
          ((Matrix.of fun i j : Fin (n + 1) =>
            (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
              (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j)).submatrix
            r.succ.succAbove Fin.succ).det) =
        -(∑ r : Fin n, c r * (v r).coeff β) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsubr : ((Matrix.of fun i j : Fin (n + 1) =>
          (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v i).coeff
            (Fin.cons (α := fun _ => Fin D →₀ ℕ) β cols j)).submatrix
          r.succ.succAbove Fin.succ) =
          Matrix.of fun a b : Fin n =>
            (Fin.cons (α := fun _ => MvPolynomial (Fin D) K) w v (r.succ.succAbove a)).coeff
              (cols b) := by
        ext a b
        simp [Matrix.submatrix_apply, Fin.cons_succ]
      rw [hsubr]
      simp only [c, Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Matrix.of_apply,
        neg_mul, neg_neg, pow_succ]
      ring
    rw [hlead, htail] at h0
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_smul, smul_eq_mul]
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  have hw : w = ∑ r : Fin n, (d⁻¹ * c r) • v r := by
    calc w = d⁻¹ • (d • w) := by rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
      _ = d⁻¹ • ∑ r : Fin n, c r • v r := by rw [heq]
      _ = ∑ r : Fin n, (d⁻¹ * c r) • v r := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
  rw [hw]
  refine Submodule.sum_mem _ fun r _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- A base polynomial `R` with `S.IsBase R` pulls back through `l6_toBaseY` to a constant. -/
private lemma l6_toBaseY_of_isBase (S : FrobSystem 𝔽)
    {R : MvPolynomial (Fin S.NN) 𝔽} (hR : S.IsBase R) :
    ∃ r₀ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
      l6_toBaseY S R = MvPolynomial.C r₀ ∧
      MvPolynomial.rename (Fin.castAdd S.D) r₀ = R := by
  classical
  let proj : Fin S.NN → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 := fun i =>
    if h : (i : ℕ) < S.m + (S.h + 1) then MvPolynomial.X ⟨i, h⟩ else 0
  let r₀ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 := MvPolynomial.aeval (R := 𝔽) proj R
  refine ⟨r₀, ?_, ?_⟩
  · have hsum : R = ∑ ν ∈ R.support, MvPolynomial.monomial ν (R.coeff ν) :=
      MvPolynomial.as_sum R
    have hr0 : r₀ = ∑ ν ∈ R.support, MvPolynomial.aeval (R := 𝔽) proj
        (MvPolynomial.monomial ν (R.coeff ν)) := by
      dsimp only [r₀]
      conv_lhs => rw [hsum]
      exact map_sum _ _ _
    rw [hsum, map_sum, hr0, map_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    simp only [l6_toBaseY, MvPolynomial.eval₂Hom_monomial, MvPolynomial.aeval_monomial,
      RingHom.comp_apply, MvPolynomial.algebraMap_eq]
    rw [map_mul]
    congr 1
    rw [map_finsuppProd]
    refine Finsupp.prod_congr fun i hi => ?_
    rw [map_pow]
    congr 1
    have hlt : (i : ℕ) < S.m + (S.h + 1) := by
      by_contra hge
      push_neg at hge
      let k : Fin S.D := ⟨(i : ℕ) - (S.m + (S.h + 1)), by
        have := i.isLt; simp only [FrobSystem.NN] at this; omega⟩
      have hik : i = S.iY k := by
        apply Fin.ext; simp only [FrobSystem.iY, Fin.val_natAdd, k]; omega
      rw [hik] at hi
      exact (Finsupp.mem_support_iff.mp hi) (hR ν hν k)
    simp [proj, hlt]
  · have hsum : R = ∑ ν ∈ R.support, MvPolynomial.monomial ν (R.coeff ν) :=
      MvPolynomial.as_sum R
    have hr0 : r₀ = ∑ ν ∈ R.support, MvPolynomial.aeval (R := 𝔽) proj
        (MvPolynomial.monomial ν (R.coeff ν)) := by
      dsimp only [r₀]
      conv_lhs => rw [hsum]
      exact map_sum _ _ _
    rw [hr0, map_sum]
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [MvPolynomial.aeval_monomial, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.rename_C, map_finsuppProd, MvPolynomial.monomial_eq,
      Finsupp.prod, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hlt : (i : ℕ) < S.m + (S.h + 1) := by
      by_contra hge
      push_neg at hge
      let k : Fin S.D := ⟨(i : ℕ) - (S.m + (S.h + 1)), by
        have := i.isLt; simp only [FrobSystem.NN] at this; omega⟩
      have hik : i = S.iY k := by
        apply Fin.ext; simp only [FrobSystem.iY, Fin.val_natAdd, k]; omega
      rw [hik] at hi
      exact (Finsupp.mem_support_iff.mp hi) (hR ν hν k)
    simp only [proj, dif_pos hlt, map_pow, MvPolynomial.rename_X]
    congr 2

/-- A polynomial vanishing on `V × M^{h+1} × M^D` has zero image in `l5a1e_B S V[Z]`. -/
private lemma l6_toB_eq_zero_of_vanish (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (R : MvPolynomial (Fin S.NN) 𝔽)
    (hvan : ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V → aeval w R = 0) :
    l5a1e_toB S V R = 0 := by
  classical
  haveI : Infinite M := by
    haveI : IsAlgClosed M := inferInstance
    infer_instance
  apply MvPolynomial.ext
  intro μ
  rw [MvPolynomial.coeff_zero, l6_baseCoeff_toB]
  let g : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 := l6_baseCoeff S R μ
  change l5a1e_baseMap S V g = 0
  have hg_van : ∀ wb : Fin (S.m + (S.h + 1)) → M,
      (fun i => wb (Fin.castAdd (S.h + 1) i)) ∈ V → aeval wb g = 0 := by
    intro wb hwb
    have hZ_van : ∀ z : Fin S.D → M,
        MvPolynomial.eval z (MvPolynomial.map (aeval wb).toRingHom (l6_toBaseY S R)) = 0 := by
      intro z
      let w : Fin S.NN → M := Fin.append wb z
      have hwV : (fun i => w (S.ix i)) ∈ V := by
        convert hwb using 1
        funext i
        simp [w, FrobSystem.ix]
      have hcomp : ((MvPolynomial.eval z).comp (MvPolynomial.map (aeval wb).toRingHom)).comp
          (l6_toBaseY S) = (aeval w).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [l6_toBaseY]
        · intro i
          refine Fin.addCases (fun b => ?_) (fun k => ?_) i
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_X, l6_toBaseY_X_base, MvPolynomial.map_C, MvPolynomial.eval_C,
              w, Fin.append_left]
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_X, show Fin.natAdd (S.m + (S.h + 1)) k = S.iY k from rfl,
              l6_toBaseY_X_Y, MvPolynomial.map_X, MvPolynomial.eval_X, w]
            exact (Fin.append_right wb z k).symm
      have := DFunLike.congr_fun hcomp R
      simpa using this.trans (hvan w hwV)
    have hpoly0 : MvPolynomial.map (aeval wb).toRingHom (l6_toBaseY S R) = 0 :=
      MvPolynomial.funext fun z => by simpa using hZ_van z
    have hcoeff := congrArg (fun p => p.coeff μ) hpoly0
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact hcoeff
  apply MvPolynomial.ext
  intro α
  rw [AddMonoidAlgebra.coeff_zero]
  have hmk : (l5a1e_baseMap S V g).coeff α =
      Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (l6_xCoeff S g α) := by
    have hmap : l5a1e_baseMap S V g =
        MvPolynomial.map (Ideal.Quotient.mk (vanishingIdeal 𝔽 V)) (l6_splitXT S g) := by
      induction g using MvPolynomial.induction_on with
      | C r =>
          simp only [l6_splitXT_C, MvPolynomial.map_C]
          change l5a1e_baseMap S V (algebraMap 𝔽 _ r) = _
          rw [AlgHom.commutes]; rfl
      | add p q hp hq =>
          rw [map_add (l5a1e_baseMap S V), map_add (l6_splitXT S),
            map_add (MvPolynomial.map _), hp, hq]
      | mul_X p i hp =>
          rw [map_mul (l5a1e_baseMap S V), map_mul (l6_splitXT S),
            map_mul (MvPolynomial.map _), hp]
          congr 1
          refine Fin.addCases (fun j => ?_) (fun t => ?_) i
          · simp [l5a1e_baseMap, l6_splitXT_X_x]
          · simp [l5a1e_baseMap, l6_splitXT_X_tz]
    rw [hmap, MvPolynomial.coeff_map]; rfl
  change (l5a1e_baseMap S V g).coeff α = 0
  rw [hmk, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]
  intro x hx
  have htz_van : ∀ tz : Fin (S.h + 1) → M,
      MvPolynomial.eval tz (MvPolynomial.map (aeval x).toRingHom (l6_splitXT S g)) = 0 := by
    intro tz
    let wb : Fin (S.m + (S.h + 1)) → M := Fin.append x tz
    have hwbV : (fun i => wb (Fin.castAdd (S.h + 1) i)) ∈ V := by
      convert hx using 1
      funext i
      simp [wb]
    have hcomp : ((MvPolynomial.eval tz).comp (MvPolynomial.map (aeval x).toRingHom)).comp
        (l6_splitXT S) = (aeval wb).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [l6_splitXT]
      · intro i
        refine Fin.addCases (fun j => ?_) (fun t => ?_) i
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, l6_splitXT_X_x, MvPolynomial.map_C, MvPolynomial.eval_C,
            wb, Fin.append_left]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, l6_splitXT_X_tz, MvPolynomial.map_X, MvPolynomial.eval_X,
            wb, Fin.append_right]
    have := DFunLike.congr_fun hcomp g
    simpa using this.trans (hg_van wb hwbV)
  have hpoly0 : MvPolynomial.map (aeval x).toRingHom (l6_splitXT S g) = 0 :=
    MvPolynomial.funext fun tz => by simpa using htz_van tz
  have hcoeff := congrArg (fun p => p.coeff α) hpoly0
  rw [MvPolynomial.coeff_map, show (0 : MvPolynomial (Fin (S.h + 1)) M).coeff α = 0 from rfl] at hcoeff
  exact hcoeff

/-- `l5a1e_baseMap` agrees with `MvPolynomial.map` of the quotient map after `l6_splitXT`. -/
private lemma l6_baseMap_eq_map_splitXT (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) :
    l5a1e_baseMap S V p =
      MvPolynomial.map (Ideal.Quotient.mk (vanishingIdeal 𝔽 V)) (l6_splitXT S p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [l6_splitXT_C, MvPolynomial.map_C]
      change l5a1e_baseMap S V (algebraMap 𝔽 _ r) = _
      rw [AlgHom.commutes]; rfl
  | add p q hp hq =>
      rw [map_add (l5a1e_baseMap S V), map_add (l6_splitXT S),
        map_add (MvPolynomial.map _), hp, hq]
  | mul_X p i hp =>
      rw [map_mul (l5a1e_baseMap S V), map_mul (l6_splitXT S),
        map_mul (MvPolynomial.map _), hp]
      congr 1
      refine Fin.addCases (fun j => ?_) (fun t => ?_) i
      · simp [l5a1e_baseMap, l6_splitXT_X_x]
      · simp [l5a1e_baseMap, l6_splitXT_X_tz]

set_option maxHeartbeats 400000 in
/-- Bordered determinant of `(Q, P_0, ..., P_{n-1})` vanishes at `(x, gaussVar)` whenever
`φ * Q = ∑ c_j * P_j` on `V × M^{h+1}` and `V` is irreducible over `𝔽`. -/
private lemma l6_eval_bordered_eq_zero (S : FrobSystem 𝔽) {V : Set (Fin S.m → M)}
    (hV : Var.IsIrredOver 𝔽 M V) {n : ℕ}
    (P : Fin n → MvPolynomial (Fin S.NN) 𝔽)
    (Q : MvPolynomial (Fin S.NN) 𝔽)
    (cols : Fin n → (Fin S.D →₀ ℕ))
    (φ : MvPolynomial (Fin S.NN) 𝔽)
    (c : Fin n → MvPolynomial (Fin S.NN) 𝔽)
    (hφbase : S.IsBase φ) (hcbase : ∀ j, S.IsBase (c j))
    (hφne : ∃ w₀ : Fin S.NN → M, (fun i => w₀ (S.ix i)) ∈ V ∧ aeval w₀ φ ≠ 0)
    (hrel : ∀ w : Fin S.NN → M, (fun i => w (S.ix i)) ∈ V →
      aeval w (φ * Q - ∑ j, c j * P j) = 0)
    {x : Fin S.m → M} (hx : x ∈ V) (β : Fin S.D →₀ ℕ) :
    (Matrix.of fun i j : Fin (n + 1) =>
      (l6_specPoly S (fun k => gaussC M (S.h + 1) (x k))
        (fun t => gaussVar M (S.h + 1) t)
        (Fin.cons (α := fun _ => MvPolynomial (Fin S.NN) 𝔽) Q P i)).coeff
        (Fin.cons (α := fun _ => Fin S.D →₀ ℕ) β cols j)).det = 0 := by
  classical
  haveI hIprime : (vanishingIdeal 𝔽 V).IsPrime := hV.2.2
  haveI hAdom : IsDomain (l5a1e_A S V) := Ideal.Quotient.isDomain _
  haveI hBdom : IsDomain (l5a1e_B S V) := inferInstance
  -- Factor `l6_baseToK S x` through `l5a1e_baseMap S V`.
  let mkK : l5a1e_A S V →+* GaussCompletion M (S.h + 1) :=
    Ideal.Quotient.lift (vanishingIdeal 𝔽 V)
      ((gaussC M (S.h + 1)).comp (aeval x).toRingHom)
      (fun p hp => by
        rw [mem_vanishingIdeal_iff] at hp
        simp [hp x hx])
  let toK : l5a1e_B S V →+* GaussCompletion M (S.h + 1) :=
    MvPolynomial.eval₂Hom mkK (gaussVar M (S.h + 1))
  have hfactor : ∀ p : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
      l6_baseToK S x p = toK (l5a1e_baseMap S V p) := by
    let lhs : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+* GaussCompletion M (S.h + 1) :=
      (MvPolynomial.aeval (R := 𝔽)
        (fun i : Fin (S.m + (S.h + 1)) =>
          Fin.addCases
            (fun j : Fin S.m => gaussC M (S.h + 1) (x j))
            (fun t : Fin (S.h + 1) => gaussVar M (S.h + 1) t) i)).toRingHom
    let rhs : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽 →+* GaussCompletion M (S.h + 1) :=
      toK.comp (l5a1e_baseMap S V).toRingHom
    have hlr : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C]
        have hc : l5a1e_baseMap S V (MvPolynomial.C r) =
            MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.C r)) := by
          rw [show (MvPolynomial.C r : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽) =
            algebraMap 𝔽 _ r from rfl, AlgHom.commutes]
          rfl
        rw [hc]
        simp only [toK, MvPolynomial.eval₂Hom_C, mkK, Ideal.Quotient.lift_mk, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        refine Fin.addCases (fun j => ?_) (fun t => ?_) i
        · simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Fin.addCases_left]
          have hxb : l5a1e_baseMap S V (MvPolynomial.X (Fin.castAdd (S.h + 1) j)) =
              MvPolynomial.C (Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (MvPolynomial.X j)) := by
            simp [l5a1e_baseMap]
          rw [hxb]
          simp [toK, mkK]
        · simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, Fin.addCases_right]
          have hxt : l5a1e_baseMap S V (MvPolynomial.X (Fin.natAdd S.m t)) =
              MvPolynomial.X t := by
            simp [l5a1e_baseMap]
          rw [hxt]
          simp [toK]
    intro p
    exact DFunLike.congr_fun hlr p
  -- Let `Δ_β ∈ l5a1e_B S V` be the bordered determinant.
  let M_B : Matrix (Fin (n + 1)) (Fin (n + 1)) (l5a1e_B S V) :=
    Matrix.of fun i j =>
      (l5a1e_toB S V (Fin.cons (α := fun _ => MvPolynomial (Fin S.NN) 𝔽) Q P i)).coeff
        (Fin.cons (α := fun _ => Fin S.D →₀ ℕ) β cols j)
  obtain ⟨φ₀, hφ₀_to, hφ₀_ren⟩ := l6_toBaseY_of_isBase S hφbase
  have hc₀_ex : ∀ j, ∃ r₀ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽,
      l6_toBaseY S (c j) = MvPolynomial.C r₀ := fun j => by
    obtain ⟨r₀, hr₀, _⟩ := l6_toBaseY_of_isBase S (hcbase j)
    exact ⟨r₀, hr₀⟩
  choose c₀ hc₀_to using hc₀_ex
  let φB : l5a1e_B S V := l5a1e_baseMap S V φ₀
  let cB : Fin n → l5a1e_B S V := fun j => l5a1e_baseMap S V (c₀ j)
  have hφB_ne : φB ≠ 0 := by
    intro h0
    obtain ⟨w₀, hw₀V, hw₀ne⟩ := hφne
    apply hw₀ne
    rw [← hφ₀_ren]
    let wb₀ : Fin (S.m + (S.h + 1)) → M := fun i => w₀ (Fin.castAdd S.D i)
    have hren : aeval w₀ (MvPolynomial.rename (Fin.castAdd S.D) φ₀) = aeval wb₀ φ₀ := by
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [hren]
    let x₀ : Fin S.m → M := fun i => w₀ (S.ix i)
    let tz₀ : Fin (S.h + 1) → M := fun t => w₀ (S.itz t)
    have hcomp : ((MvPolynomial.eval tz₀).comp (MvPolynomial.map (aeval x₀).toRingHom)).comp
        (l6_splitXT S) = (aeval wb₀).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [l6_splitXT]
      · intro i
        refine Fin.addCases (fun j => ?_) (fun t => ?_) i
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, l6_splitXT_X_x, MvPolynomial.map_C, MvPolynomial.eval_C,
            x₀, wb₀, FrobSystem.ix]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, l6_splitXT_X_tz, MvPolynomial.map_X, MvPolynomial.eval_X,
            tz₀, wb₀, FrobSystem.itz]
    have hzero : ∀ α, aeval x₀ (l6_xCoeff S φ₀ α) = 0 := by
      intro α
      have hα : φB.coeff α = 0 := by
        rw [h0]; rfl
      have hmk : φB.coeff α = Ideal.Quotient.mk (vanishingIdeal 𝔽 V) (l6_xCoeff S φ₀ α) := by
        rw [show φB = l5a1e_baseMap S V φ₀ from rfl,
          l6_baseMap_eq_map_splitXT S φ₀, MvPolynomial.coeff_map]; rfl
      rw [hmk, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff] at hα
      exact hα x₀ hw₀V
    have hmap0 : MvPolynomial.map (aeval x₀).toRingHom (l6_splitXT S φ₀) = 0 := by
      apply MvPolynomial.ext
      intro α
      rw [MvPolynomial.coeff_map, show (0 : MvPolynomial (Fin (S.h + 1)) M).coeff α = 0 from rfl]
      exact hzero α
    have hstep := DFunLike.congr_fun hcomp φ₀
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hstep
    have hev0 : MvPolynomial.eval tz₀ (MvPolynomial.map (aeval x₀).toRingHom (l6_splitXT S φ₀)) = 0 := by
      rw [hmap0, map_zero]
    rw [← hstep]
    exact hev0
  have hrelB : l5a1e_toB S V (φ * Q - ∑ j, c j * P j) = 0 :=
    l6_toB_eq_zero_of_vanish S _ hrel
  have hrow0 : ∀ j : Fin (n + 1),
      φB * M_B 0 j = ∑ r : Fin n, cB r * M_B r.succ j := by
    intro j
    have hcoeff : (l5a1e_toB S V (φ * Q)).coeff
        (Fin.cons (α := fun _ => Fin S.D →₀ ℕ) β cols j) =
        (l5a1e_toB S V (∑ r : Fin n, c r * P r)).coeff
        (Fin.cons (α := fun _ => Fin S.D →₀ ℕ) β cols j) := by
      have h0 : (l5a1e_toB S V (φ * Q) - l5a1e_toB S V (∑ r : Fin n, c r * P r)).coeff
          (Fin.cons (α := fun _ => Fin S.D →₀ ℕ) β cols j) = 0 := by
        rw [← map_sub, hrelB]; rfl
      exact sub_eq_zero.mp (by simpa [AddMonoidAlgebra.coeff_sub] using h0)
    rw [show l5a1e_toB S V (φ * Q) = l5a1e_toB S V φ * l5a1e_toB S V Q from map_mul _ _ _,
      show l5a1e_toB S V (∑ r : Fin n, c r * P r) = ∑ r : Fin n, l5a1e_toB S V (c r * P r) from
        map_sum _ _ _] at hcoeff
    have htoB_base : ∀ (R : MvPolynomial (Fin S.NN) 𝔽)
        (r₀ : MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽),
        l6_toBaseY S R = MvPolynomial.C r₀ →
        l5a1e_toB S V R = MvPolynomial.C (l5a1e_baseMap S V r₀) := by
      intro R r₀ hr₀
      rw [show l5a1e_toB S V R = MvPolynomial.map (l5a1e_baseMap S V).toRingHom (l6_toBaseY S R)
        by
          have h := fun μ => l6_baseCoeff_toB S (V := V) R μ
          apply MvPolynomial.ext; intro μ
          rw [MvPolynomial.coeff_map]; exact h μ]
      rw [hr₀, MvPolynomial.map_C]; rfl
    rw [htoB_base φ φ₀ hφ₀_to, MvPolynomial.coeff_C_mul] at hcoeff
    rw [MvPolynomial.coeff_sum] at hcoeff
    simp_rw [map_mul] at hcoeff
    have hsum_eq : (∑ r : Fin n, (l5a1e_toB S V (c r) * l5a1e_toB S V (P r)).coeff
        (Fin.cons (α := fun _ => Fin S.D →₀ ℕ) β cols j)) = ∑ r : Fin n, cB r * M_B r.succ j := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [htoB_base (c r) (c₀ r) (hc₀_to r), MvPolynomial.coeff_C_mul]
      simp [cB, M_B]
    rw [hsum_eq] at hcoeff
    simpa [φB, M_B] using hcoeff
  have hdet_zero_B : M_B.det = 0 := by
    have hmul : φB * M_B.det = 0 := by
      have hsmul : φB * M_B.det = (Matrix.updateRow M_B 0 (φB • M_B 0)).det := by
        rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      rw [hsmul]
      have hupd : Matrix.updateRow M_B 0 (φB • M_B 0) =
          Matrix.updateRow M_B 0 (∑ r : Fin n, cB r • M_B r.succ) := by
        ext i j
        by_cases hi : i = 0
        · subst hi
          simp [Matrix.updateRow_self, hrow0 j, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        · simp [Matrix.updateRow_ne hi]
      rw [hupd]
      have hsum_det : ∀ s : Finset (Fin n),
          (Matrix.updateRow M_B 0 (∑ r ∈ s, cB r • M_B r.succ)).det = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            rw [Finset.sum_empty]
            exact Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => by simp [Matrix.updateRow_self])
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, add_zero,
              Matrix.det_updateRow_smul,
              Matrix.det_zero_of_row_eq (i := 0) (j := a.succ)
                (M := Matrix.updateRow M_B 0 (M_B a.succ))
                (Fin.succ_ne_zero a).symm
                (by ext j; simp [Matrix.updateRow_self, Matrix.updateRow_ne (Fin.succ_ne_zero a)]),
              mul_zero]
      exact hsum_det Finset.univ
    exact (mul_eq_zero.mp hmul).resolve_left hφB_ne
  -- Map `M_B.det = 0` to `GaussCompletion M (S.h + 1)` via `toK`.
  have hmap_det : toK M_B.det =
      (Matrix.of fun i j : Fin (n + 1) =>
        (l6_specPoly S (fun k => gaussC M (S.h + 1) (x k))
          (fun t => gaussVar M (S.h + 1) t)
          (Fin.cons (α := fun _ => MvPolynomial (Fin S.NN) 𝔽) Q P i)).coeff
          (Fin.cons (α := fun _ => Fin S.D →₀ ℕ) β cols j)).det := by
    rw [toK.map_det M_B]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_B, Matrix.of_apply]
    rw [l6_baseCoeff_toB, ← hfactor]
    exact (l6_baseCoeff_spec S x _ _).symm
  rw [← hmap_det, hdet_zero_B, map_zero]

/-- A `σ`-semilinear injective map stabilizing a finite-dimensional subspace spanned by `n`
linearly independent vectors maps that subspace onto itself. -/
private lemma l6_semilinear_surj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (v : Fin n → V) (hv : LinearIndependent K v)
    (σ : K →+* K) (hσsurj : Function.Surjective σ)
    (T : V →+ V) (hTinj : Function.Injective T)
    (hTsmul : ∀ (a : K) (u : V), T (a • u) = σ a • T u)
    (hTmem : ∀ j : Fin n, T (v j) ∈ Submodule.span K (Set.range v)) :
    ∀ u ∈ Submodule.span K (Set.range v),
      ∃ u' ∈ Submodule.span K (Set.range v), u = T u' := by
  classical
  let U : Submodule K V := Submodule.span K (Set.range v)
  intro u hu
  by_cases hn0 : n = 0
  · subst hn0
    have hbot : U = ⊥ := by simp [U]
    have hu0 : u = 0 := by
      have huU : u ∈ U := hu
      rwa [hbot, Submodule.mem_bot] at huU
    exact ⟨0, Submodule.zero_mem _, by rw [hu0, map_zero]⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  let w : Fin n → U := fun j => ⟨T (v j), hTmem j⟩
  have hw_li : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgV : ∑ j : Fin n, g j • T (v j) = 0 := by
      simpa [w] using congrArg Subtype.val hg
    choose d hd using fun j => hσsurj (g j)
    have hTsum : T (∑ j : Fin n, d j • v j) = 0 := by
      rw [map_sum]
      simp_rw [hTsmul, hd]
      exact hgV
    have hsum0 : ∑ j : Fin n, d j • v j = 0 := hTinj (hTsum.trans (map_zero T).symm)
    have hd0 : ∀ j, d j = 0 := (Fintype.linearIndependent_iff.mp hv) d hsum0
    intro j
    rw [← hd j, hd0 j, map_zero]
  have hfinrank : Module.finrank K U = n := by
    simpa [U] using finrank_span_eq_card hv
  have hspan : Submodule.span K (Set.range w) = ⊤ :=
    hw_li.span_eq_top_of_card_eq_finrank (by simp [hfinrank])
  have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span K (Set.range w) := by
    rw [hspan]; trivial
  obtain ⟨g, hg⟩ := (Finsupp.mem_span_range_iff_exists_finsupp.mp hmem)
  choose d hd using fun j => hσsurj (g j)
  refine ⟨∑ j : Fin n, d j • v j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
  rw [map_sum]
  simp_rw [hTsmul, hd]
  have hgV := congrArg Subtype.val hg
  simpa [w, Finsupp.sum_fintype] using hgV.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Full proof of `l6_span_stable` assuming `1 ≤ Cr` (pending owner update to the frozen
signature of `l6_span_stable`). -/
private lemma l6_span_stable_of_one_le
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (φ : ℕ → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (cols : ∀ ℓ, Fin (n ℓ) → (Fin S.D →₀ ℕ))
    (hφdet : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x : Fin S.m → M,
      l6_pivotDet S x (P ℓ) (cols ℓ) = l6_baseToK S x (φ ℓ))
    (Cr : ℕ) (hCr : 1 ≤ Cr)
    (hφinv : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)) ≤ ‖l6_baseToK S x (φ ℓ)‖)
    (σ : GaussCompletion M (S.h + 1) →+* GaussCompletion M (S.h + 1))
    (hσC : ∀ a : M, σ (gaussC M (S.h + 1) a) =
      gaussC M (S.h + 1) (a ^ Fintype.card 𝔽))
    (hσvar : ∀ t : Fin (S.h + 1), σ (gaussVar M (S.h + 1) t) =
      gaussVar M (S.h + 1) t)
    (hσnorm : ∀ y : GaussCompletion M (S.h + 1),
      ‖σ y‖ = ‖y‖ ^ Fintype.card 𝔽)
    (hσbij : Function.Bijective σ) :
    ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
      ∀ Q ∈ l6_relSpan S x (n ℓ) (P ℓ),
        ∃ Q' ∈ l6_relSpan S x (n ℓ) (P ℓ),
          Q = l6_affineSubst S
            (fun i k => (l6_Ab S x i k) ^ (J ℓ))
            (fun i => (l6_bvec S x i) ^ (J ℓ))
            (MvPolynomial.map σ Q') := by
  classical
  haveI : Fact (ringChar 𝔽).Prime := ⟨CharP.char_is_prime 𝔽 (ringChar 𝔽)⟩
  haveI : CharP M (ringChar 𝔽) :=
    charP_of_injective_ringHom (algebraMap 𝔽 M).injective (ringChar 𝔽)
  letI : AddMonoidWithOne (GaussCompletion M (S.h + 1)) := inferInstance
  have hgaussCinj : Function.Injective (gaussC M (S.h + 1)) :=
    (injective_iff_map_eq_zero _).mpr fun a ha => by
      have := congrArg norm ha
      rw [norm_gaussC, norm_zero] at this
      exact norm_eq_zero.mp this
  haveI : CharP (GaussCompletion M (S.h + 1)) (ringChar 𝔽) :=
    charP_of_injective_ringHom hgaussCinj (ringChar 𝔽)
  haveI : ExpChar (GaussCompletion M (S.h + 1)) (ringChar 𝔽) :=
    ExpChar.prime (Fact.out : Nat.Prime (ringChar 𝔽))
  obtain ⟨ρ₀', _, _, _, hρ₀'pos, _, _, _, _, _, _, _, hAinv_ball, _⟩ := H'.adm.L2
  have hθ1 : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hθ0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hθ1
  -- Eventually `‖θ‖^{-ℓ^Cr} ≤ ρ₀'` (uses `1 ≤ Cr`).
  have hsmall_ball : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)) ≤ ρ₀' := by
    have htend : Filter.Tendsto (fun ℓ : ℕ => ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)))
        Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun ℓ : ℕ => -((ℓ : ℝ) ^ Cr))
          Filter.atTop Filter.atBot := by
        refine Filter.tendsto_neg_atTop_atBot.comp ?_
        exact (tendsto_pow_atTop (by omega : Cr ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atBot_of_base_gt_one ‖Gf.θ‖ hθ1).comp hexp
    exact H'.free (by
      rw [Nat.cofinite_eq_atTop]
      exact (htend.eventually (gt_mem_nhds hρ₀'pos)).mono fun _ h => h.le)
  have hphiW := dimension_b_phi H'
  have hVirred := H'.V_loci.irred
  filter_upwards [hvert, hφdet, hφinv, hsmall_ball, hphiW, hVirred] with
    ℓ hvd hdetℓ hinvℓ hballℓ hphiWℓ hVirredℓ
  intro x hxV hxmark hxρ hxtiny
  let xk := fun i => gaussC M (S.h + 1) (x i)
  let tzk := fun t => gaussVar M (S.h + 1) t
  let v : Fin (n ℓ) → MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    fun j => l6_specPoly S xk tzk (P ℓ j)
  -- Invertibility of `A(x,t)` from `H'.adm.L2`.
  have hx_in_ball : x ∈ S.fibreBall Gf amb η ρ₀' := by
    refine ⟨hxmark, fun j => (hxtiny j).trans hballℓ⟩
  obtain ⟨Ainv, hAinv_eq, _, _⟩ := hAinv_ball x hx_in_ball
  obtain ⟨kJ, hkJ⟩ := hvd.powJ
  have hJ_pos : 0 < J ℓ := by
    rw [hkJ]; exact pow_pos (Fact.out : Nat.Prime (ringChar 𝔽)).pos kJ
  let Mmat : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    Matrix.of fun i k => (l6_Ab S x i k) ^ (J ℓ)
  let Bmat : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    Matrix.of fun i k => (Ainv i k) ^ (J ℓ)
  have hBM : Bmat * Mmat = 1 := by
    ext i l
    simp only [Matrix.mul_apply, Bmat, Mmat, Matrix.of_apply, ← mul_pow]
    have hpow := l6_sum_pow_char_pow (p := ringChar 𝔽) (k := kJ) Finset.univ
      (fun k : Fin S.D => Ainv i k * l6_Ab S x k l)
    have hsum : (∑ k : Fin S.D, Ainv i k * l6_Ab S x k l) = (1 : Matrix _ _ _) i l := by
      have := congrArg (fun M' => M' i l) hAinv_eq
      simpa [Matrix.mul_apply, l6_Ab] using this
    rw [← hkJ] at hpow
    rw [← hpow, hsum]
    by_cases hil : i = l
    · subst hil; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hil, zero_pow hJ_pos.ne']
  -- The `σ`-semilinear map `T`.
  let affHom : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) →ₐ[GaussCompletion M (S.h + 1)]
      MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    MvPolynomial.aeval (R := GaussCompletion M (S.h + 1))
      (fun i : Fin S.D =>
        (∑ k : Fin S.D, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) +
          MvPolynomial.C ((l6_bvec S x i) ^ (J ℓ)))
  let T : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) →+
      MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    (affHom.toRingHom.comp (MvPolynomial.map σ)).toAddMonoidHom
  have hT_eq : ∀ u, T u = l6_affineSubst S (fun i k => (l6_Ab S x i k) ^ (J ℓ))
      (fun i => (l6_bvec S x i) ^ (J ℓ)) (MvPolynomial.map σ u) := fun _ => rfl
  have hTinj : Function.Injective T := by
    intro u₁ u₂ h
    exact (MvPolynomial.map_injective σ hσbij.1)
      ((l6_affineSubst_injective S Mmat Bmat (fun i => (l6_bvec S x i) ^ (J ℓ)) hBM) h)
  have hTsmul : ∀ (a : GaussCompletion M (S.h + 1))
      (u : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))),
      T (a • u) = σ a • T u := by
    intro a u
    change affHom (MvPolynomial.map σ (a • u)) = σ a • affHom (MvPolynomial.map σ u)
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      map_mul,
      show affHom (MvPolynomial.C (σ a)) = MvPolynomial.C (σ a) by
        change affHom (algebraMap _ _ (σ a)) = _; rw [AlgHom.commutes]; rfl,
      ← MvPolynomial.smul_eq_C_mul]
  -- Pivot determinant is nonzero at `x`.
  have hdet_ne : (Matrix.of fun a b : Fin (n ℓ) => (v a).coeff (cols ℓ b)).det ≠ 0 := by
    have hnorm : 0 < ‖l6_baseToK S x (φ ℓ)‖ :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hθ0 _) (hinvℓ x hxV hxmark hxρ hxtiny)
    have hne : l6_baseToK S x (φ ℓ) ≠ 0 := norm_pos_iff.mp hnorm
    rwa [← hdetℓ x] at hne
  -- Therefore `v` is linearly independent over `𝒦`.
  have hv_li : LinearIndependent (GaussCompletion M (S.h + 1)) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : Matrix.vecMul g (Matrix.of fun a b : Fin (n ℓ) => (v a).coeff (cols ℓ b)) = 0 := by
      funext b
      have hb := congrArg (fun p => p.coeff (cols ℓ b)) hg
      rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hb
      simpa [Matrix.vecMul, dotProduct, MvPolynomial.coeff_smul, smul_eq_mul] using hb
    have hg0 : g = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet_ne hvec
    intro j
    exact congrFun hg0 j
  -- Each `T (v j)` lies in `l6_relSpan S x (n ℓ) (P ℓ)`.
  have hTmem : ∀ j : Fin (n ℓ), T (v j) ∈ l6_relSpan S x (n ℓ) (P ℓ) := by
    intro j
    let Qj : MvPolynomial (Fin S.NN) 𝔽 := l6_PhiJAct S (J ℓ) (P ℓ j)
    have hTv : T (v j) = l6_specPoly S xk tzk Qj := by
      rw [hT_eq]
      exact (l6_specPoly_l6_PhiJAct S x (J ℓ) (P ℓ j) σ hσC hσvar).symm
    rw [hTv]
    have hQj_deg : ∀ μ' ∈ Qj.support, ∑ k : Fin S.D, μ' (S.iY k) ≤ Hd ℓ :=
      l6_PhiJAct_ZdegLe S (J ℓ) (P ℓ j) (hvd.degZ j)
    have hQj_van : S.powY (J ℓ) Qj ∈ vanishingIdeal 𝔽 (W ℓ) := by
      rw [l6_PhiJ_powY S hvd.powJ (P ℓ j), mem_vanishingIdeal_iff]
      intro w hw
      let lhs := (MvPolynomial.aeval (R := 𝔽) w).toRingHom.comp
        (MvPolynomial.aeval (R := 𝔽) S.PhiPoly).toRingHom
      let rhs := (MvPolynomial.aeval (R := 𝔽) (S.Phi w)).toRingHom
      have hcomp : lhs = rhs := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [lhs, rhs]
        · intro i
          simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X]
          rfl
      have hev := DFunLike.congr_fun hcomp (S.powY (J ℓ) (P ℓ j))
      change aeval w (aeval S.PhiPoly (S.powY (J ℓ) (P ℓ j))) = 0
      rw [show aeval w (aeval S.PhiPoly (S.powY (J ℓ) (P ℓ j))) =
        aeval (S.Phi w) (S.powY (J ℓ) (P ℓ j)) from hev]
      exact (mem_vanishingIdeal_iff.mp (hvd.vanish j)) (S.Phi w) (hphiWℓ w hw)
    obtain ⟨φj, cj, hφjbase, hcjbase, hφjne, hrelj⟩ := hvd.span Qj hQj_deg hQj_van
    refine l6_span_mem_of_bordered v (l6_specPoly S xk tzk Qj) (cols ℓ) hdet_ne ?_
    intro β
    have hb := l6_eval_bordered_eq_zero S hVirredℓ (P ℓ) Qj (cols ℓ) φj cj
      hφjbase hcjbase hφjne hrelj hxV β
    convert hb using 2
    ext i j
    refine Fin.cases ?_ (fun r => ?_) i <;> rfl
  exact l6_semilinear_surj v hv_li σ hσbij.2 T hTinj hTsmul hTmem

/-- L6-c auxiliary (stability of the specialized span): on the small fibre ball, the
specialized span `𝒥_x` is mapped onto itself by the inverse of the `σ`-semilinear affine
substitution `Z ↦ A(x,t)^{[J]} Z + b(x,t)^{[J]}`. Proven from the pivot minor and the
`Φ(𝒲) ⊆ 𝒲` inclusion (`dimension_b_phi`). -/
theorem l6_span_stable
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (φ : ℕ → MvPolynomial (Fin (S.m + (S.h + 1))) 𝔽)
    (cols : ∀ ℓ, Fin (n ℓ) → (Fin S.D →₀ ℕ))
    (hφdet : ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x : Fin S.m → M,
      l6_pivotDet S x (P ℓ) (cols ℓ) = l6_baseToK S x (φ ℓ))
    (Cr : ℕ) (hCr : 1 ≤ Cr)
    (hφinv : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
      ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr)) ≤ ‖l6_baseToK S x (φ ℓ)‖)
    (σ : GaussCompletion M (S.h + 1) →+* GaussCompletion M (S.h + 1))
    (hσC : ∀ a : M, σ (gaussC M (S.h + 1) a) =
      gaussC M (S.h + 1) (a ^ Fintype.card 𝔽))
    (hσvar : ∀ t : Fin (S.h + 1), σ (gaussVar M (S.h + 1) t) =
      gaussVar M (S.h + 1) t)
    (hσnorm : ∀ y : GaussCompletion M (S.h + 1),
      ‖σ y‖ = ‖y‖ ^ Fintype.card 𝔽)
    (hσbij : Function.Bijective σ) :
    ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
      ∀ Q ∈ l6_relSpan S x (n ℓ) (P ℓ),
        ∃ Q' ∈ l6_relSpan S x (n ℓ) (P ℓ),
          Q = l6_affineSubst S
            (fun i k => (l6_Ab S x i k) ^ (J ℓ))
            (fun i => (l6_bvec S x i) ^ (J ℓ))
            (MvPolynomial.map σ Q') := by
  exact l6_span_stable_of_one_le H' J Hd n P hJ hH hn hP hvert Gx hGη ρ₀ C₀ hρ₀ hdisc hLip hDiff
    φ cols hφdet Cr hCr hφinv σ hσC hσvar hσnorm hσbij

/-- Evaluation of the affine substitution `l6_affineSubst` at a point. -/
private lemma l6_affineSubst_eval (S : FrobSystem 𝔽)
    (Mmat : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)))
    (c : Fin S.D → GaussCompletion M (S.h + 1))
    (Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)))
    (y : Fin S.D → GaussCompletion M (S.h + 1)) :
    MvPolynomial.eval y (l6_affineSubst S Mmat c Q) =
      MvPolynomial.eval (fun i => (∑ k, Mmat i k * y k) + c i) Q := by
  classical
  let g : Fin S.D → MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    fun i => (∑ k : Fin S.D, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) +
      MvPolynomial.C (c i)
  let y' : Fin S.D → GaussCompletion M (S.h + 1) :=
    fun i => (∑ k, Mmat i k * y k) + c i
  change MvPolynomial.eval y
      (MvPolynomial.aeval (R := GaussCompletion M (S.h + 1)) g Q) =
    MvPolynomial.eval y' Q
  induction Q using MvPolynomial.induction_on with
  | C a =>
      simp [MvPolynomial.aeval_C, MvPolynomial.eval_C]
  | add p q hp hq =>
      rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp,
        MvPolynomial.aeval_X, MvPolynomial.eval_X]
      congr 1
      have hgi : g i = (∑ k : Fin S.D, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) +
          MvPolynomial.C (c i) := rfl
      rw [hgi]
      rw [MvPolynomial.eval_add, MvPolynomial.eval_sum, MvPolynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Gauss norm of an affine substitution of a `Z`-polynomial of `Z`-degree at most `H`. -/
private lemma l6_affineSubst_norm_le (S : FrobSystem 𝔽)
    (Mmat : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)))
    (c : Fin S.D → GaussCompletion M (S.h + 1))
    (Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) {H : ℕ}
    (hQ : ∀ ν ∈ Q.support, ∑ k : Fin S.D, ν k ≤ H)
    {R : ℝ} (hR : 1 ≤ R)
    (hM : ∀ i k, ‖Mmat i k‖ ≤ R) (hc : ∀ i, ‖c i‖ ≤ R) :
    gaussNormMv (l6_affineSubst S Mmat c Q) ≤ R ^ H * gaussNormMv Q := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) :=
    isUltrametricDist_gaussCompletion
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hzero : gaussNormMv (0 : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) = 0 := by
    simp [gaussNormMv]
  let g : Fin S.D → MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
    fun i => (∑ k : Fin S.D, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) +
      MvPolynomial.C (c i)
  have hgnorm_g : ∀ i, gaussNormMv (g i) ≤ R := by
    intro i
    have hsum_le : ∀ s : Finset (Fin S.D),
        gaussNormMv (∑ k ∈ s, MvPolynomial.C (Mmat i k) * MvPolynomial.X k) ≤ R := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, hzero]
          exact hR0
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (gaussNormMv_add_le _ _).trans (max_le ?_ ih)
          rw [gaussNormMv_mul, gaussNormMv_C, gaussNormMv_X, mul_one]
          exact hM i a
    refine (gaussNormMv_add_le _ _).trans (max_le (hsum_le Finset.univ) ?_)
    rw [gaussNormMv_C]
    exact hc i
  have hpow : ∀ (k : Fin S.D) (n : ℕ), gaussNormMv (g k ^ n) ≤ R ^ n := by
    intro k n
    induction n with
    | zero => simp [gaussNormMv]
    | succ n ih =>
        rw [pow_succ, gaussNormMv_mul]
        calc gaussNormMv (g k ^ n) * gaussNormMv (g k)
            ≤ R ^ n * R := mul_le_mul ih (hgnorm_g k) (gaussNormMv_nonneg _)
              (pow_nonneg hR0 n)
          _ = R ^ (n + 1) := by ring
  have hterm : ∀ ν : Fin S.D →₀ ℕ, ν ∈ Q.support →
      gaussNormMv (MvPolynomial.C (Q.coeff ν) * ∏ k : Fin S.D, g k ^ ν k) ≤
        R ^ H * gaussNormMv Q := by
    intro ν hν
    have hprod_le : gaussNormMv (∏ k : Fin S.D, g k ^ ν k) ≤ R ^ H := by
      have hprod : ∀ s : Finset (Fin S.D),
          gaussNormMv (∏ k ∈ s, g k ^ ν k) ≤ R ^ (∑ k ∈ s, ν k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [gaussNormMv]
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, gaussNormMv_mul]
            exact mul_le_mul (hpow a (ν a)) ih (gaussNormMv_nonneg _)
              (pow_nonneg hR0 _)
      have h : gaussNormMv (∏ k : Fin S.D, g k ^ ν k) ≤
          R ^ (∑ k : Fin S.D, ν k) := by
        simpa using hprod Finset.univ
      exact h.trans (pow_le_pow_right₀ hR (hQ ν hν))
    rw [gaussNormMv_mul, gaussNormMv_C]
    calc ‖Q.coeff ν‖ * gaussNormMv (∏ k : Fin S.D, g k ^ ν k)
        ≤ gaussNormMv Q * R ^ H :=
          mul_le_mul (norm_coeff_le_gaussNormMv Q ν) hprod_le (gaussNormMv_nonneg _)
            (gaussNormMv_nonneg Q)
      _ = R ^ H * gaussNormMv Q := by ring
  have hsum_sub : ∀ s : Finset (Fin S.D →₀ ℕ), s ⊆ Q.support →
      gaussNormMv (∑ ν ∈ s, MvPolynomial.C (Q.coeff ν) * ∏ k : Fin S.D, g k ^ ν k) ≤
        R ^ H * gaussNormMv Q := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, hzero]
        exact mul_nonneg (pow_nonneg hR0 H) (gaussNormMv_nonneg Q)
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (gaussNormMv_add_le _ _).trans (max_le ?_
          (ih (fun ν hν => hs (Finset.mem_insert_of_mem hν))))
        exact hterm a (hs (Finset.mem_insert_self a s))
  have haesum : l6_affineSubst S Mmat c Q =
      ∑ ν ∈ Q.support, MvPolynomial.C (Q.coeff ν) * ∏ k : Fin S.D, g k ^ ν k := by
    change MvPolynomial.aeval (R := GaussCompletion M (S.h + 1)) g Q = _
    conv_lhs => rw [MvPolynomial.as_sum Q]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun ν hν => ?_)
    rw [MvPolynomial.aeval_monomial]
    rw [MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [haesum]
  exact hsum_sub Q.support (fun _ h => h)

private lemma l6_gaussC_injective :
    Function.Injective (gaussC M (S.h + 1)) := by
  classical
  intro a b hab
  let e := WithAbs.equiv (gaussAbs M (S.h + 1))
  have hab' : UniformSpace.Completion.coeRingHom
        (e.symm.toRingHom (algebraMap (MvPolynomial (Fin (S.h + 1)) M)
          (GFrac M (S.h + 1)) (MvPolynomial.C a))) =
      UniformSpace.Completion.coeRingHom
        (e.symm.toRingHom (algebraMap (MvPolynomial (Fin (S.h + 1)) M)
          (GFrac M (S.h + 1)) (MvPolynomial.C b))) := by
    simpa only [gaussC, gaussPoly, RingHom.comp_apply] using hab
  have h1 : e.symm.toRingHom (algebraMap (MvPolynomial (Fin (S.h + 1)) M)
        (GFrac M (S.h + 1)) (MvPolynomial.C a)) =
      e.symm.toRingHom (algebraMap (MvPolynomial (Fin (S.h + 1)) M)
        (GFrac M (S.h + 1)) (MvPolynomial.C b)) :=
    (UniformSpace.Completion.coe_injective (α := WithAbs (gaussAbs M (S.h + 1))))
      hab'
  have h2 : algebraMap (MvPolynomial (Fin (S.h + 1)) M)
        (GFrac M (S.h + 1)) (MvPolynomial.C a) =
      algebraMap (MvPolynomial (Fin (S.h + 1)) M)
        (GFrac M (S.h + 1)) (MvPolynomial.C b) := e.symm.injective h1
  have h3 : (MvPolynomial.C (R := M) a : MvPolynomial (Fin (S.h + 1)) M) =
      MvPolynomial.C (R := M) b :=
    IsFractionRing.injective (MvPolynomial (Fin (S.h + 1)) M) (GFrac M (S.h + 1)) h2
  exact MvPolynomial.C_injective (Fin (S.h + 1)) M h3

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Inverse of an affine substitution whose linear part has a p-power inverse with inverse
matrix entries. -/
private lemma l6_affineSubst_inverse (S : FrobSystem 𝔽)
    (A Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)))
    (b : Fin S.D → GaussCompletion M (S.h + 1))
    {p : ℕ} [Fact p.Prime] [CharP M p]
    (hAinvA : Ainv * A = 1) {k : ℕ} (J : ℕ) (hJ : J = p ^ k)
    (Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1))) :
    l6_affineSubst S (fun i j : Fin S.D => (Ainv i j) ^ J)
      (fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ J * (b l) ^ J)
      (l6_affineSubst S (fun i j : Fin S.D => (A i j) ^ J)
        (fun i : Fin S.D => (b i) ^ J) Q) = Q := by
  classical
  haveI : Infinite M := inferInstance
  have hgaussCinj : Function.Injective (gaussC M (S.h + 1)) :=
    l6_gaussC_injective
  haveI : Infinite (GaussCompletion M (S.h + 1)) :=
    Infinite.of_injective (gaussC M (S.h + 1)) hgaussCinj
  letI : AddMonoidWithOne (GaussCompletion M (S.h + 1)) := inferInstance
  haveI : CharP (GaussCompletion M (S.h + 1)) p :=
    charP_of_injective_ringHom hgaussCinj p
  have hJpos : 0 < J := by
    rw [hJ]
    exact pow_pos (Fact.out : p.Prime).pos k
  have hAinvA' : A * Ainv = 1 := mul_eq_one_comm.mp hAinvA
  have hmatpow : ∀ i l, (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) =
      (if i = l then 1 else 0) := by
    intro i l
    have hsum : (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) =
        (∑ k : Fin S.D, A i k * Ainv k l) ^ J := by
      rw [hJ, sum_pow_char_pow]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_pow]
    rw [hsum]
    have hmat : (∑ k : Fin S.D, A i k * Ainv k l) = if i = l then 1 else 0 := by
      have h := congrFun (congrFun (show A * Ainv = 1 from hAinvA') i) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hmat]
    by_cases h : i = l <;> simp [h, hJpos.ne']
  apply MvPolynomial.funext
  intro y
  let p1 : Fin S.D → GaussCompletion M (S.h + 1) := fun i =>
    (∑ k : Fin S.D, (Ainv i k) ^ J * y k) + (-∑ l : Fin S.D, (Ainv i l) ^ J * (b l) ^ J)
  let p2 : Fin S.D → GaussCompletion M (S.h + 1) := fun i =>
    (∑ k : Fin S.D, (A i k) ^ J * p1 k) + (b i) ^ J
  have hstep1 : MvPolynomial.eval y
      (l6_affineSubst S (fun i j : Fin S.D => (Ainv i j) ^ J)
        (fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ J * (b l) ^ J)
        (l6_affineSubst S (fun i j : Fin S.D => (A i j) ^ J)
          (fun i : Fin S.D => (b i) ^ J) Q)) =
      MvPolynomial.eval p1
        (l6_affineSubst S (fun i j : Fin S.D => (A i j) ^ J)
          (fun i : Fin S.D => (b i) ^ J) Q) :=
    l6_affineSubst_eval (S := S)
      (Mmat := fun i j : Fin S.D => (Ainv i j) ^ J)
      (c := fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ J * (b l) ^ J)
      (Q := l6_affineSubst S (fun i j : Fin S.D => (A i j) ^ J)
        (fun i : Fin S.D => (b i) ^ J) Q) (y := y)
  have hstep2 : MvPolynomial.eval p1
      (l6_affineSubst S (fun i j : Fin S.D => (A i j) ^ J)
        (fun i : Fin S.D => (b i) ^ J) Q) =
      MvPolynomial.eval p2 Q :=
    l6_affineSubst_eval (S := S)
      (Mmat := fun i j : Fin S.D => (A i j) ^ J)
      (c := fun i : Fin S.D => (b i) ^ J) (Q := Q) (y := p1)
  have hvec_inv : ∀ i : Fin S.D,
      (∑ k : Fin S.D, (A i k) ^ J *
        (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J)) + (b i) ^ J = 0 := by
    intro i
    have h1 : ∀ k : Fin S.D, (A i k) ^ J *
        (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J) =
        -∑ l : Fin S.D, ((A i k) ^ J * (Ainv k l) ^ J) * (b l) ^ J := by
      intro k
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_neg_distrib]
    have hswap : (∑ k : Fin S.D, ∑ l : Fin S.D,
        ((A i k) ^ J * (Ainv k l) ^ J) * (b l) ^ J) =
        ∑ l : Fin S.D, (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * (b l) ^ J := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul]
    rw [hswap]
    have hdiag : (∑ l : Fin S.D,
        (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * (b l) ^ J) = (b i) ^ J := by
      rw [Finset.sum_eq_single i]
      · rw [hmatpow i i, if_pos rfl, one_mul]
      · intro l _ hli
        rw [hmatpow i l, if_neg (fun h => hli h.symm), zero_mul]
      · intro hi
        simp at hi
    rw [hdiag]
    exact neg_add_cancel _
  have hp2 : p2 = y := by
    funext i
    dsimp only [p2, p1]
    have hsplit : (∑ k : Fin S.D, (A i k) ^ J *
        ((∑ l : Fin S.D, (Ainv k l) ^ J * y l) +
          (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J))) =
        (∑ l : Fin S.D, (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * y l) +
          (∑ k : Fin S.D, (A i k) ^ J *
            (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J)) := by
      calc (∑ k : Fin S.D, (A i k) ^ J *
            ((∑ l : Fin S.D, (Ainv k l) ^ J * y l) +
              (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J)))
          = ∑ k : Fin S.D, (((A i k) ^ J *
                (∑ l : Fin S.D, (Ainv k l) ^ J * y l)) +
              ((A i k) ^ J * (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J))) := by
              refine Finset.sum_congr rfl (fun k _ => by ring)
        _ = (∑ k : Fin S.D, (A i k) ^ J *
                (∑ l : Fin S.D, (Ainv k l) ^ J * y l)) +
              (∑ k : Fin S.D, (A i k) ^ J *
                (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J)) := Finset.sum_add_distrib
        _ = (∑ l : Fin S.D, (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * y l) +
              (∑ k : Fin S.D, (A i k) ^ J *
                (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J)) := by
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun l _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit]
    have hdiag : (∑ l : Fin S.D,
        (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * y l) = y i := by
      rw [Finset.sum_eq_single i]
      · rw [hmatpow i i, if_pos rfl, one_mul]
      · intro l _ hli
        rw [hmatpow i l, if_neg (fun h => hli h.symm), zero_mul]
      · intro hi
        simp at hi
    calc (∑ l : Fin S.D,
          (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * y l) +
          (∑ k : Fin S.D, (A i k) ^ J *
            (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J)) + (b i) ^ J
        = (∑ l : Fin S.D,
            (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * y l) +
            ((∑ k : Fin S.D, (A i k) ^ J *
              (-∑ l : Fin S.D, (Ainv k l) ^ J * (b l) ^ J)) + (b i) ^ J) := by ring
      _ = (∑ l : Fin S.D,
            (∑ k : Fin S.D, (A i k) ^ J * (Ainv k l) ^ J) * y l) := by
            rw [hvec_inv i, add_zero]
      _ = y i := hdiag
  calc MvPolynomial.eval y
        (l6_affineSubst S (fun i j : Fin S.D => (Ainv i j) ^ J)
          (fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ J * (b l) ^ J)
          (l6_affineSubst S (fun i j : Fin S.D => (A i j) ^ J)
            (fun i : Fin S.D => (b i) ^ J) Q))
      = MvPolynomial.eval p1
          (l6_affineSubst S (fun i j : Fin S.D => (A i j) ^ J)
            (fun i : Fin S.D => (b i) ^ J) Q) := hstep1
    _ = MvPolynomial.eval p2 Q := hstep2
    _ = MvPolynomial.eval y Q := by rw [hp2]

/-- Embed a univariate polynomial over `M` as a polynomial in the `(t,z)` variables, with
`t = X 0`. -/
private noncomputable def l6_polyToMv (S : FrobSystem 𝔽) (P : Polynomial M) :
    MvPolynomial (Fin (S.h + 1)) M :=
  Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (S.h + 1))) P

private lemma l6_eval_polyToMv (S : FrobSystem 𝔽) (P : Polynomial M)
    (δ : Fin (S.h + 1) → M) :
    MvPolynomial.eval δ (l6_polyToMv S P) = P.eval (δ 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      have h : l6_polyToMv S (p + q) = l6_polyToMv S p + l6_polyToMv S q := by
        simp [l6_polyToMv, Polynomial.eval₂_add]
      rw [h, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a =>
      simp [l6_polyToMv, Polynomial.eval₂_monomial, mul_comm]

/-- Polynomials are restricted on every positive disc. -/
lemma l6_isDisc_poly (P : Polynomial M) {ρ : ℝ} (hρ : 0 < ρ) :
    IsDisc ρ (P : PowerSeries M) := by
  rw [IsDisc, PowerSeries.isRestricted_iff']
  have hev : (fun n : ℕ => ‖PowerSeries.coeff n (P : PowerSeries M)‖ * ρ ^ n) =ᶠ[Filter.atTop]
      fun _ => (0 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop P.natDegree] with n hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, norm_zero, zero_mul]
  exact Filter.Tendsto.congr' hev.symm tendsto_const_nhds

/-- Helper for L1b: `κ` sends polynomials in `t` to the corresponding Gauss polynomials. -/
private lemma l6_kappa_poly_aux {h : ℕ}
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (h + 1) 0)
    (P : Polynomial M) :
    κ ⟨(P : PowerSeries M), l6_isDisc_poly P zero_lt_one⟩ =
      gaussPoly M (h + 1)
        (Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
          (MvPolynomial.X (0 : Fin (h + 1))) P) := by
  classical
  let f : Polynomial M →+* GaussCompletion M (h + 1) :=
    κ.comp (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))).toRingHom
  let g : Polynomial M →+* GaussCompletion M (h + 1) :=
    (gaussPoly M (h + 1)).comp
      (Polynomial.eval₂RingHom (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
        (MvPolynomial.X (0 : Fin (h + 1))))
  have hfg : f = g := by
    apply Polynomial.ringHom_ext
    · intro a
      have hpolyC : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))
          (Polynomial.C a) : ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
          ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ := by
        apply Subtype.ext
        exact (TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ))
          (Polynomial.C a)).trans (Polynomial.coe_C a)
      simp [f, g, hpolyC, hκC a, gaussC]
    · have hpolyX : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))
          Polynomial.X : ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
          ⟨PowerSeries.monomial 1 1, PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ := by
        apply Subtype.ext
        rw [TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ))
          Polynomial.X, Polynomial.coe_X]
        ext b
        rw [PowerSeries.coeff_X, PowerSeries.coeff_monomial]
      simp [f, g, hpolyX, hκt, gaussVar]
  have hP := congrArg (fun φ : Polynomial M →+* GaussCompletion M (h + 1) => φ P) hfg
  have hsub : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
      ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
      ⟨(P : PowerSeries M), l6_isDisc_poly P zero_lt_one⟩ := by
    apply Subtype.ext
    exact TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) P
  rw [← hsub]
  exact hP

/-- `κ` is an isometry, hence continuous. -/
private lemma l6_kappa_continuous
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1) :
    Continuous κ := by
  have hκ_norm_eq : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = ‖f‖ := by
    intro f
    exact (hκnorm f).trans
      (TauCeti.PowerSeries.norm_eq_gaussNorm (R := M) (c := (1 : ℝ)) f).symm
  have hiso : Isometry κ := by
    apply Isometry.of_dist_eq
    intro f g
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : κ f - κ g = κ (f - g) := by
      symm
      apply eq_sub_of_add_eq
      have h := κ.map_add' (f - g) g
      rw [sub_add_cancel] at h
      exact h.symm
    rw [hsub, hκ_norm_eq]
  exact hiso.continuous

/-- The restricted truncations of a restricted power series converge to it. -/
private lemma l6_trunc_tendsto (g : PowerSeries M) (hg : IsDisc 1 g) :
    Tendsto (fun n : ℕ => (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))
      (PowerSeries.trunc n g) : ↥(PowerSeries.IsRestricted.subring (R := M) 1)))
      atTop (nhds ⟨g, hg⟩) :=
  TauCeti.PowerSeries.tendsto_trunc_atTop (R := M) (c := (1 : ℝ)) ⟨g, hg⟩

/-- The radius-one norm of a truncation is at most that of the series. -/
private lemma l6_discNorm_trunc_le {g : PowerSeries M} (hg : IsDisc 1 g) (n : ℕ) :
    discNorm 1 ((PowerSeries.trunc n g : Polynomial M) : PowerSeries M) ≤ discNorm 1 g := by
  have hbd : PowerSeries.HasGaussNorm (fun x => ‖x‖) 1 g :=
    ((PowerSeries.isRestricted_iff' (1 : ℝ) g).mp hg).bddAbove_range
  rw [discNorm, PowerSeries.gaussNorm_eq]
  refine Real.iSup_le (fun i => ?_)
    (PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _))
  by_cases hi : i < n
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hi]
    exact PowerSeries.le_gaussNorm _ _ _ hbd i
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg hi, norm_zero, zero_mul]
    exact PowerSeries.gaussNorm_nonneg _ _ _ (fun _ => norm_nonneg _)

/-- Substitute polynomial coordinates into `P` to get a polynomial in `(t,z)` over `M`;
the `Y`-coordinates are raised to the `J`-th power. -/
private noncomputable def l6_Qpoly (S : FrobSystem 𝔽) (J : ℕ)
    (x : Fin S.m → M) (p : Fin S.D → Polynomial M)
    (P : MvPolynomial (Fin S.NN) 𝔽) : MvPolynomial (Fin (S.h + 1)) M :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M))
    (fun i : Fin S.NN =>
      Fin.addCases
        (fun v : Fin (S.m + (S.h + 1)) =>
          Fin.addCases (fun j : Fin S.m => MvPolynomial.C (x j))
            (fun t : Fin (S.h + 1) => MvPolynomial.X t) v)
        (fun k : Fin S.D => (l6_polyToMv S (p k)) ^ J) i) P

/-- Evaluate the `(t,z)`-variables at `t ↦ X` and `z_j ↦ ζ_j`, retaining a univariate polynomial
in `t`. -/
private noncomputable def l6_evalTZ (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) :
    MvPolynomial (Fin (S.h + 1)) M →+* Polynomial M :=
  MvPolynomial.eval₂Hom Polynomial.C
    (Fin.cases Polynomial.X (fun j : Fin S.h => Polynomial.C (amb.ι (Gf.ζ j))))

/-- The polynomial point with `x` and `z = ζ` fixed, `t` the power-series variable, and
`Y`-coordinates raised to the `J`-th power. -/
private noncomputable def l6_psPoint (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ) (x : Fin S.m → M)
    (g : Fin S.D → PowerSeries M) : Fin S.NN → PowerSeries M := fun i =>
  Fin.addCases
    (fun v : Fin (S.m + (S.h + 1)) =>
      Fin.addCases (fun j : Fin S.m => PowerSeries.C (x j))
        (fun t : Fin (S.h + 1) =>
          Fin.cases PowerSeries.X (fun j : Fin S.h => PowerSeries.C (amb.ι (Gf.ζ j))) t) v)
    (fun k : Fin S.D => (g k) ^ J) i

private lemma l6_evalTZ_C (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (a : M) :
    l6_evalTZ S Gf amb (MvPolynomial.C a) = Polynomial.C a := by
  dsimp only [l6_evalTZ]
  rw [MvPolynomial.eval₂Hom_C]

private lemma l6_evalTZ_X0 (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) :
    l6_evalTZ S Gf amb (MvPolynomial.X (0 : Fin (S.h + 1))) = Polynomial.X := by
  dsimp only [l6_evalTZ]
  rw [MvPolynomial.eval₂Hom_X']
  change Fin.cases (Polynomial.X : Polynomial M)
    (fun j : Fin S.h => Polynomial.C (amb.ι (Gf.ζ j))) 0 = Polynomial.X
  rw [Fin.cases_zero]

private lemma l6_evalTZ_X_succ (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (j : Fin S.h) :
    l6_evalTZ S Gf amb (MvPolynomial.X (Fin.succ j)) =
      Polynomial.C (amb.ι (Gf.ζ j)) := by
  dsimp only [l6_evalTZ]
  rw [MvPolynomial.eval₂Hom_X']
  change Fin.cases (Polynomial.X : Polynomial M)
    (fun i : Fin S.h => Polynomial.C (amb.ι (Gf.ζ i))) (Fin.succ j) =
    Polynomial.C (amb.ι (Gf.ζ j))
  rw [Fin.cases_succ]

private lemma l6_evalTZ_polyToMv (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (Q : Polynomial M) :
    l6_evalTZ S Gf amb (l6_polyToMv S Q) = Q := by
  classical
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      have h : l6_polyToMv S (p + q) = l6_polyToMv S p + l6_polyToMv S q := by
        simp [l6_polyToMv, Polynomial.eval₂_add]
      rw [h, map_add, hp, hq]
  | monomial n a =>
      have h : l6_polyToMv S (Polynomial.monomial n a) =
          MvPolynomial.C a * MvPolynomial.X (0 : Fin (S.h + 1)) ^ n := by
        simp [l6_polyToMv, Polynomial.eval₂_monomial]
      rw [h, map_mul, map_pow, l6_evalTZ_C, l6_evalTZ_X0]
      exact Polynomial.C_mul_X_pow_eq_monomial (R := M) (a := a) (n := n)

private lemma l6_evalTZ_XC (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) :
    (Fin.cases (Polynomial.X : Polynomial M)
      (fun j : Fin S.h => Polynomial.C (amb.ι (Gf.ζ j)))) =
      fun t : Fin (S.h + 1) => Fin.cases (Polynomial.X : Polynomial M)
        (fun j : Fin S.h => Polynomial.C (amb.ι (Gf.ζ j))) t := rfl

private lemma l6_evalTZ_monomial (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (μ : Fin (S.h + 1) →₀ ℕ) (c : M) :
    l6_evalTZ S Gf amb (MvPolynomial.monomial μ c) =
      Polynomial.C c * Polynomial.X ^ μ 0 *
        Polynomial.C (∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)) := by
  classical
  rw [l6_evalTZ, MvPolynomial.eval₂Hom_monomial]
  let v : Fin (S.h + 1) → Polynomial M :=
    Fin.cases (Polynomial.X : Polynomial M)
      (fun j : Fin S.h => Polynomial.C (amb.ι (Gf.ζ j)))
  have htoUniv : (μ.prod fun i k => v i ^ k) = ∏ i : Fin (S.h + 1), v i ^ μ i := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) (by
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  rw [htoUniv, Fin.prod_univ_succ]
  have hv0 : v 0 = Polynomial.X := by
    dsimp only [v]; rw [Fin.cases_zero]
  have hvs : ∀ j : Fin S.h, v (Fin.succ j) = Polynomial.C (amb.ι (Gf.ζ j)) := by
    intro j; dsimp only [v]; rw [Fin.cases_succ]
  have hprod : (∏ j : Fin S.h, v (Fin.succ j) ^ μ (Fin.succ j)) =
      Polynomial.C (∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)) := by
    rw [show (∏ j : Fin S.h, v (Fin.succ j) ^ μ (Fin.succ j)) =
        ∏ j : Fin S.h, (Polynomial.C (amb.ι (Gf.ζ j))) ^ μ (Fin.succ j) from
      Finset.prod_congr rfl fun j _ => by rw [hvs j]]
    simp_rw [← map_pow (Polynomial.C : M →+* Polynomial M)]
    rw [← map_prod (Polynomial.C : M →+* Polynomial M)]
  rw [hv0, hprod]
  ring

/-- Coefficientwise congruence is preserved by powers. -/
private lemma l6_pow_coeff_eq_of_coeff_eq {u v : PowerSeries M} (N : ℕ)
    (h : ∀ m < N, PowerSeries.coeff m u = PowerSeries.coeff m v) (J : ℕ) :
    ∀ m < N, PowerSeries.coeff m (u ^ J) = PowerSeries.coeff m (v ^ J) := by
  induction J with
  | zero =>
      intro m _
      simp
  | succ J ih =>
      intro m hm
      have hu : u ^ (J + 1) = u ^ J * u := pow_succ u J
      have hv : v ^ (J + 1) = v ^ J * v := pow_succ v J
      rw [hu, hv, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : x.1 < N := by omega
      have h2 : x.2 < N := by omega
      rw [ih x.1 h1, h x.2 h2]

/-- Evaluation at a point of a disc is multiplicative on restricted series (nonarchimedean). -/
lemma l6_psEval_mul {ρ : ℝ} (hρ : 0 < ρ) {f g : PowerSeries M}
    (hf : IsDisc ρ f) (hg : IsDisc ρ g) {τ : M} (hτ : ‖τ‖ ≤ ρ) :
    psEval (f * g) τ = psEval f τ * psEval g τ := by
  let a : ℕ → M := fun i => PowerSeries.coeff i f * τ ^ i
  let b : ℕ → M := fun j => PowerSeries.coeff j g * τ ^ j
  have hsf : Summable a := (summable_eval_of_isDisc hρ hf hτ).1
  have hsg : Summable b := (summable_eval_of_isDisc hρ hg hτ).1
  have hprod : Summable (fun x : ℕ × ℕ => a x.1 * b x.2) :=
    hsf.mul_of_nonarchimedean hsg
  have hterm : ∀ n : ℕ, PowerSeries.coeff n (f * g) * τ ^ n =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, a x.1 * b x.2 := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    dsimp [a, b]
    rw [← hsum, pow_add]
    ring
  unfold psEval
  calc (∑' n, PowerSeries.coeff n (f * g) * τ ^ n)
      = ∑' n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, a x.1 * b x.2 :=
        tsum_congr hterm
    _ = (∑' i, a i) * (∑' j, b j) :=
        (hsf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsg hprod).symm

/-- Evaluation at a point of a disc is additive on restricted series. -/
lemma l6_psEval_add {ρ : ℝ} (hρ : 0 < ρ) {f g : PowerSeries M}
    (hf : IsDisc ρ f) (hg : IsDisc ρ g) {τ : M} (hτ : ‖τ‖ ≤ ρ) :
    psEval (f + g) τ = psEval f τ + psEval g τ := by
  have hsf := (summable_eval_of_isDisc hρ hf hτ).1
  have hsg := (summable_eval_of_isDisc hρ hg hτ).1
  unfold psEval
  rw [← hsf.tsum_add hsg]
  refine tsum_congr fun n => ?_
  rw [show PowerSeries.coeff n (f + g) = PowerSeries.coeff n f + PowerSeries.coeff n g from
    map_add (PowerSeries.coeff n) f g, add_mul]

lemma l6_psEval_C (a τ : M) : psEval (PowerSeries.C a) τ = a := by
  unfold psEval
  rw [tsum_eq_single 0]
  · simp
  · intro b hb
    simp [PowerSeries.coeff_C, hb]

lemma l6_isDisc_C (a : M) {ρ : ℝ} (hρ : 0 < ρ) :
    IsDisc ρ (PowerSeries.C a) := by
  simpa using l6_isDisc_poly (Polynomial.C a) hρ

lemma l6_isDisc_X {ρ : ℝ} (hρ : 0 < ρ) :
    IsDisc ρ (PowerSeries.X : PowerSeries M) := by
  simpa using l6_isDisc_poly (Polynomial.X : Polynomial M) hρ

lemma l6_isDisc_pow {ρ : ℝ} (hρ : 0 < ρ) {f : PowerSeries M}
    (hf : IsDisc ρ f) (J : ℕ) : IsDisc ρ (f ^ J) := by
  induction J with
  | zero => simpa using l6_isDisc_C (M := M) (1 : M) hρ
  | succ J ih =>
      rw [pow_succ]
      exact (PowerSeries.IsRestricted.subring (R := M) ρ).mul_mem ih hf

lemma l6_psEval_pow {ρ : ℝ} (hρ : 0 < ρ) {f : PowerSeries M}
    (hf : IsDisc ρ f) {τ : M} (hτ : ‖τ‖ ≤ ρ) (J : ℕ) :
    psEval (f ^ J) τ = (psEval f τ) ^ J := by
  induction J with
  | zero =>
      have h1 : IsDisc ρ (1 : PowerSeries M) := by simpa using l6_isDisc_C (M := M) (1 : M) hρ
      simpa using l6_psEval_C (M := M) 1 τ
  | succ J ih =>
      rw [pow_succ, l6_psEval_mul hρ (l6_isDisc_pow hρ hf J) hf hτ, ih, pow_succ]

private lemma l6_kappa_trunc_tendsto (S : FrobSystem 𝔽)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    {g : PowerSeries M} (hg : IsDisc 1 g) :
    Tendsto (fun n : ℕ => κ ⟨((PowerSeries.trunc n g : Polynomial M) : PowerSeries M),
      l6_isDisc_poly (PowerSeries.trunc n g) zero_lt_one⟩)
      atTop (nhds (κ ⟨g, hg⟩)) := by
  have hκcont := l6_kappa_continuous (S := S) κ hκnorm
  have hcomp := (hκcont.tendsto (⟨g, hg⟩ :
    ↥(PowerSeries.IsRestricted.subring (R := M) 1))).comp (l6_trunc_tendsto g hg)
  refine hcomp.congr' ?_
  filter_upwards with n
  apply congrArg κ
  apply Subtype.ext
  change ((PowerSeries.trunc n g : Polynomial M) : PowerSeries M) =
    ((TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ))
      (PowerSeries.trunc n g)) : PowerSeries M)
  rw [TauCeti.PowerSeries.coe_polynomialToRestricted]

lemma l6_coeffPow_eq_coeffFrob {p k B : ℕ} [ExpChar M p] (hk : B = p ^ k)
    (f : PowerSeries M) : coeffPow B f = coeffFrob p k f := by
  ext b
  simp [coeffPow, hk, coeff_coeffFrob]

private lemma l6_finset_sum_pow_char_aux {p k : ℕ} [CharP M p] [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → M) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
      simp [zero_pow (pow_pos hp0 k).ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

private lemma l6_tsum_pow_char_pow_aux {p k : ℕ} [CharP M p] [Fact p.Prime] {f : ℕ → M}
    (hf : Summable f) (hg : Summable (fun n => (f n) ^ (p ^ k))) :
    (∑' n, f n) ^ (p ^ k) = ∑' n, (f n) ^ (p ^ k) := by
  have hcont : Continuous fun x : M => x ^ (p ^ k) := continuous_id.pow _
  have h1 : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ (p ^ k))
      Filter.atTop (nhds ((∑' n, f n) ^ (p ^ k))) :=
    (hcont.tendsto (∑' n, f n)).comp hf.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (f n) ^ (p ^ k))
      Filter.atTop (nhds (∑' n, (f n) ^ (p ^ k))) := hg.hasSum.tendsto_sum_nat
  have hfun : (fun N : ℕ => (∑ n ∈ Finset.range N, f n) ^ (p ^ k)) =
      fun N : ℕ => ∑ n ∈ Finset.range N, (f n) ^ (p ^ k) := by
    funext N
    exact l6_finset_sum_pow_char_aux (Finset.range N) f
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

lemma l6_psEval_coeffPow_root {p k B : ℕ} [CharP M p] [Fact p.Prime] (hk : B = p ^ k)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 1 ≤ ρ) {f : PowerSeries M} (hf : IsDisc ρ f)
    {τ τN : M} (hτ : ‖τ‖ = ρ) (hτN_le : ‖τN‖ ≤ ρ) (hroot : τN ^ B = τ) :
    psEval (coeffPow B f) τ = (psEval f τN) ^ B := by
  rw [hk] at hroot ⊢
  haveI : ExpChar M p := inferInstance
  have hfrob : IsDisc ρ (coeffPow (p ^ k) f) := by
    rw [l6_coeffPow_eq_coeffFrob (M := M) rfl]
    exact isDisc_coeffFrob p k hρ1 hf
  have hsum_fN : Summable (fun i => PowerSeries.coeff i f * τN ^ i) :=
    (summable_eval_of_isDisc hρ hf hτN_le).1
  have hsum_frob : Summable (fun i => PowerSeries.coeff i (coeffPow (p ^ k) f) * τ ^ i) :=
    (summable_eval_of_isDisc hρ hfrob (by rw [hτ])).1
  have hterm : ∀ i : ℕ, (PowerSeries.coeff i f * τN ^ i) ^ (p ^ k) =
      PowerSeries.coeff i (coeffPow (p ^ k) f) * τ ^ i := by
    intro i
    rw [mul_pow]
    congr 1
    · simp [coeffPow]
    · rw [← pow_mul, mul_comm i (p ^ k), pow_mul, hroot]
  have hsum_fB : Summable (fun i => (PowerSeries.coeff i f * τN ^ i) ^ (p ^ k)) :=
    hsum_frob.congr fun i => (hterm i).symm
  have hpow := l6_tsum_pow_char_pow_aux (p := p) (k := k) hsum_fN hsum_fB
  unfold psEval
  calc (∑' i, PowerSeries.coeff i (coeffPow (p ^ k) f) * τ ^ i)
      = ∑' i, (PowerSeries.coeff i f * τN ^ i) ^ (p ^ k) := by
          refine tsum_congr fun i => (hterm i).symm
    _ = (∑' i, PowerSeries.coeff i f * τN ^ i) ^ (p ^ k) := hpow.symm

lemma l6_psEval_X (τ : M) : psEval (PowerSeries.X : PowerSeries M) τ = τ := by
  unfold psEval
  rw [tsum_eq_single 1]
  · simp
  · intro b hb
    have hb1 : b ≠ 1 := hb
    simp [PowerSeries.coeff_X, hb1]

private lemma l6_psPoint_ix (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ) (x : Fin S.m → M)
    (g : Fin S.D → PowerSeries M) (j : Fin S.m) :
    l6_psPoint S Gf amb J x g (S.ix j) = PowerSeries.C (x j) := by
  dsimp only [l6_psPoint, FrobSystem.ix]
  rw [Fin.addCases_left, Fin.addCases_left]

private lemma l6_psPoint_itz0 (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ) (x : Fin S.m → M)
    (g : Fin S.D → PowerSeries M) :
    l6_psPoint S Gf amb J x g (S.itz 0) = PowerSeries.X := by
  dsimp only [l6_psPoint, FrobSystem.itz]
  rw [Fin.addCases_left, Fin.addCases_right]
  change Fin.cases (PowerSeries.X : PowerSeries M)
    (fun j : Fin S.h => PowerSeries.C (amb.ι (Gf.ζ j))) 0 = PowerSeries.X
  rw [Fin.cases_zero]

private lemma l6_psPoint_itz_succ (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ) (x : Fin S.m → M)
    (g : Fin S.D → PowerSeries M) (j : Fin S.h) :
    l6_psPoint S Gf amb J x g (S.itz (Fin.succ j)) =
      PowerSeries.C (amb.ι (Gf.ζ j)) := by
  dsimp only [l6_psPoint, FrobSystem.itz]
  rw [Fin.addCases_left, Fin.addCases_right]
  change Fin.cases (PowerSeries.X : PowerSeries M)
    (fun i : Fin S.h => PowerSeries.C (amb.ι (Gf.ζ i))) (Fin.succ j) =
    PowerSeries.C (amb.ι (Gf.ζ j))
  rw [Fin.cases_succ]

private lemma l6_psPoint_iY (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ) (x : Fin S.m → M)
    (g : Fin S.D → PowerSeries M) (k : Fin S.D) :
    l6_psPoint S Gf amb J x g (S.iY k) = (g k) ^ J := by
  dsimp only [l6_psPoint, FrobSystem.iY]
  rw [Fin.addCases_right]

private lemma l6_psEval_aeval_psPoint (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ) (x : Fin S.m → M)
    (g : Fin S.D → PowerSeries M) (hρ : 0 < ‖Gf.θ‖)
    (hgdisc : ∀ k, IsDisc ‖Gf.θ‖ (g k)) (P : MvPolynomial (Fin S.NN) 𝔽) :
    psEval (MvPolynomial.aeval (R := 𝔽)
        (l6_psPoint S Gf amb J x g) P) (amb.ι Gf.θ) =
      MvPolynomial.aeval (R := 𝔽)
        (l6_pt x (fun j => amb.ι (Gf.marking j))
          (fun k => (psEval (g k) (amb.ι Gf.θ)) ^ J)) P := by
  classical
  let ptPS : Fin S.NN → PowerSeries M := l6_psPoint S Gf amb J x g
  let ptM : Fin S.NN → M := l6_pt x (fun j => amb.ι (Gf.marking j))
    (fun k => (psEval (g k) (amb.ι Gf.θ)) ^ J)
  have hpt_disc_Y : ∀ k, IsDisc ‖Gf.θ‖ (ptPS (S.iY k)) := by
    intro k
    change IsDisc ‖Gf.θ‖ (l6_psPoint S Gf amb J x g (S.iY k))
    rw [l6_psPoint_iY]
    exact l6_isDisc_pow hρ (hgdisc k) J
  have hpt_disc : ∀ i, IsDisc ‖Gf.θ‖ (ptPS i) := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change IsDisc ‖Gf.θ‖ (l6_psPoint S Gf amb J x g (S.ix j))
        rw [l6_psPoint_ix]
        exact l6_isDisc_C (x j) hρ
      · change IsDisc ‖Gf.θ‖ (l6_psPoint S Gf amb J x g (S.itz t))
        refine Fin.cases ?_ (fun j => ?_) t
        · rw [l6_psPoint_itz0]
          exact l6_isDisc_X hρ
        · rw [l6_psPoint_itz_succ]
          exact l6_isDisc_C (amb.ι (Gf.ζ j)) hρ
    · exact hpt_disc_Y k
  have haeval_disc : ∀ Q : MvPolynomial (Fin S.NN) 𝔽,
      IsDisc ‖Gf.θ‖ (MvPolynomial.aeval (R := 𝔽) ptPS Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
        rw [MvPolynomial.aeval_C]
        rw [PowerSeries.algebraMap_apply]
        exact l6_isDisc_C (algebraMap 𝔽 M a) hρ
    | add P Q ihP ihQ =>
        rw [map_add]
        exact (PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖).add_mem ihP ihQ
    | mul_X P i ih =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact (PowerSeries.IsRestricted.subring (R := M) ‖Gf.θ‖).mul_mem ih (hpt_disc i)
  have hpt_eval : ∀ i : Fin S.NN, psEval (ptPS i) (amb.ι Gf.θ) = ptM i := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change psEval (l6_psPoint S Gf amb J x g (S.ix j)) (amb.ι Gf.θ) =
          l6_pt x (fun j => amb.ι (Gf.marking j)) (fun k => (psEval (g k) (amb.ι Gf.θ)) ^ J) (S.ix j)
        rw [l6_psPoint_ix, l6_psEval_C, l6_pt_ix]
      · change psEval (l6_psPoint S Gf amb J x g (S.itz t)) (amb.ι Gf.θ) =
          l6_pt x (fun j => amb.ι (Gf.marking j)) (fun k => (psEval (g k) (amb.ι Gf.θ)) ^ J) (S.itz t)
        refine Fin.cases ?_ (fun j => ?_) t
        · rw [l6_psPoint_itz0, l6_psEval_X, l6_pt_itz]
          change amb.ι Gf.θ = amb.ι (Gf.marking 0)
          rfl
        · rw [l6_psPoint_itz_succ, l6_psEval_C, l6_pt_itz]
          change amb.ι (Gf.ζ j) = amb.ι (Gf.marking (Fin.succ j))
          rfl
    · change psEval (l6_psPoint S Gf amb J x g (S.iY k)) (amb.ι Gf.θ) =
        l6_pt x (fun j => amb.ι (Gf.marking j)) (fun k => (psEval (g k) (amb.ι Gf.θ)) ^ J) (S.iY k)
      rw [l6_psPoint_iY, l6_psEval_pow hρ (hgdisc k) (le_of_eq (amb.isometry Gf.θ)) J, l6_pt_iY]
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      rw [PowerSeries.algebraMap_apply]
      exact l6_psEval_C (algebraMap 𝔽 M a) (amb.ι Gf.θ)
  | add P Q ihP ihQ =>
      rw [map_add, map_add]
      rw [l6_psEval_add hρ (haeval_disc P) (haeval_disc Q) (le_of_eq (amb.isometry Gf.θ)), ihP, ihQ]
  | mul_X P i ih =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [l6_psEval_mul hρ (haeval_disc P) (hpt_disc i) (le_of_eq (amb.isometry Gf.θ)), ih, hpt_eval i]

private lemma l6_coeff_evalTZ_le (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (Q : MvPolynomial (Fin (S.h + 1)) M) (a : ℕ) :
    ‖(l6_evalTZ S Gf amb Q).coeff a‖ ≤ gaussNormMv Q := by
  classical
  have hgn := gaussNormMv_nonneg Q
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum, ← Polynomial.lcoeff_apply (R := M) a, map_sum]
  simp only [Polynomial.lcoeff_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hgn ?_
  intro μ hμ
  rw [l6_evalTZ_monomial]
  have hprodnorm : ‖∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)‖ ≤ 1 := by
    rw [norm_prod]
    have hprod1 : ∀ s : Finset (Fin S.h),
        ∏ j ∈ s, ‖(amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h0 : 0 ≤ ‖(amb.ι (Gf.ζ a)) ^ μ (Fin.succ a)‖ := norm_nonneg _
          have h1 : ‖(amb.ι (Gf.ζ a)) ^ μ (Fin.succ a)‖ ≤ 1 := by
            rw [norm_pow, amb.isometry, Gf.norm_zeta a, one_pow]
          have hs : 0 ≤ ∏ j ∈ s, ‖(amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)‖ :=
            Finset.prod_nonneg fun j _ => norm_nonneg _
          nlinarith
    exact hprod1 Finset.univ
  have hmono : Polynomial.C (Q.coeff μ) * Polynomial.X ^ μ 0 *
      Polynomial.C (∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)) =
      Polynomial.monomial (μ 0) (Q.coeff μ *
        ∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)) := by
    rw [show Polynomial.C (Q.coeff μ) * Polynomial.X ^ μ 0 *
        Polynomial.C (∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)) =
        (Polynomial.C (Q.coeff μ) * Polynomial.C
          (∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j))) *
          Polynomial.X ^ μ 0 by ring]
    rw [← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [hmono, Polynomial.coeff_monomial_apply]
  by_cases h : μ 0 = a
  · rw [if_pos h, norm_mul]
    have hc : ‖Q.coeff μ‖ ≤ gaussNormMv Q := norm_coeff_le_gaussNormMv Q μ
    calc ‖Q.coeff μ‖ * ‖∏ j : Fin S.h, (amb.ι (Gf.ζ j)) ^ μ (Fin.succ j)‖
        ≤ gaussNormMv Q * 1 :=
          mul_le_mul hc hprodnorm (norm_nonneg _) hgn
      _ = gaussNormMv Q := mul_one _
  · rw [if_neg h, norm_zero]
    exact hgn

private lemma l6_evalTZ_Qpoly_cast (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ)
    (x : Fin S.m → M) (p : Fin S.D → Polynomial M)
    (P : MvPolynomial (Fin S.NN) 𝔽) :
    ((l6_evalTZ S Gf amb (l6_Qpoly S J x p P) : Polynomial M) : PowerSeries M) =
      MvPolynomial.aeval (R := 𝔽)
        (l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M))) P := by
  classical
  let r : Fin S.NN → MvPolynomial (Fin (S.h + 1)) M := fun i =>
    Fin.addCases
      (fun v : Fin (S.m + (S.h + 1)) =>
        Fin.addCases (fun j : Fin S.m => MvPolynomial.C (x j))
          (fun t : Fin (S.h + 1) => MvPolynomial.X t) v)
      (fun k : Fin S.D => (l6_polyToMv S (p k)) ^ J) i
  have hQ : l6_Qpoly S J x p P = MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (algebraMap 𝔽 M)) r P := rfl
  rw [hQ]
  have hcomp : ((Polynomial.coeToPowerSeries.ringHom (R := M)).comp
      (l6_evalTZ S Gf amb)).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r) =
      (MvPolynomial.aeval (R := 𝔽)
        (l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ((Polynomial.coeToPowerSeries.ringHom (R := M)).comp
          (l6_evalTZ S Gf amb))
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r (MvPolynomial.C c)) =
        MvPolynomial.aeval (R := 𝔽)
          (l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M))) (MvPolynomial.C c)
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, l6_evalTZ_C, MvPolynomial.aeval_C]
      change (Polynomial.C (algebraMap 𝔽 M c) : PowerSeries M) =
        algebraMap 𝔽 (PowerSeries M) c
      rw [Polynomial.coe_C, PowerSeries.algebraMap_apply]
    · intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change ((Polynomial.coeToPowerSeries.ringHom (R := M)).comp
              (l6_evalTZ S Gf amb))
            (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r
              (MvPolynomial.X (S.ix j))) =
            MvPolynomial.aeval (R := 𝔽)
              (l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)))
              (MvPolynomial.X (S.ix j))
          rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
          have hr : r (S.ix j) = MvPolynomial.C (x j) := by
            dsimp only [r, FrobSystem.ix]
            rw [Fin.addCases_left, Fin.addCases_left]
          rw [hr, l6_evalTZ_C]
          change (Polynomial.C (x j) : PowerSeries M) =
            l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)) (S.ix j)
          rw [Polynomial.coe_C]
          dsimp only [l6_psPoint, FrobSystem.ix]
          rw [Fin.addCases_left, Fin.addCases_left]
        · change ((Polynomial.coeToPowerSeries.ringHom (R := M)).comp
              (l6_evalTZ S Gf amb))
            (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r
              (MvPolynomial.X (S.itz t))) =
            MvPolynomial.aeval (R := 𝔽)
              (l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)))
              (MvPolynomial.X (S.itz t))
          rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
          have hr : r (S.itz t) = MvPolynomial.X t := by
            dsimp only [r, FrobSystem.itz]
            rw [Fin.addCases_left, Fin.addCases_right]
          rw [hr]
          refine Fin.cases ?_ (fun j => ?_) t
          · rw [l6_evalTZ_X0]
            change (((Polynomial.X : Polynomial M)) : PowerSeries M) =
              l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)) (S.itz 0)
            rw [Polynomial.coe_X]
            dsimp only [l6_psPoint, FrobSystem.itz]
            rw [Fin.addCases_left, Fin.addCases_right]
            change (PowerSeries.X : PowerSeries M) = Fin.cases PowerSeries.X
              (fun j : Fin S.h => PowerSeries.C (amb.ι (Gf.ζ j))) 0
            rw [Fin.cases_zero]
          · rw [l6_evalTZ_X_succ]
            change (((Polynomial.C (amb.ι (Gf.ζ j)) : Polynomial M)) : PowerSeries M) =
              l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)) (S.itz (Fin.succ j))
            dsimp only [l6_psPoint, FrobSystem.itz]
            rw [Fin.addCases_left, Fin.addCases_right, Polynomial.coe_C]
            change (PowerSeries.C (amb.ι (Gf.ζ j)) : PowerSeries M) =
              Fin.cases PowerSeries.X
                (fun i : Fin S.h => PowerSeries.C (amb.ι (Gf.ζ i))) (Fin.succ j)
            rw [Fin.cases_succ]
      · change ((Polynomial.coeToPowerSeries.ringHom (R := M)).comp
            (l6_evalTZ S Gf amb))
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r
            (MvPolynomial.X (S.iY k))) =
          MvPolynomial.aeval (R := 𝔽)
            (l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)))
            (MvPolynomial.X (S.iY k))
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
        have hr : r (S.iY k) = (l6_polyToMv S (p k)) ^ J := by
          dsimp only [r, FrobSystem.iY]
          rw [Fin.addCases_right]
        rw [hr, (l6_evalTZ S Gf amb).map_pow, l6_evalTZ_polyToMv,
          Polynomial.coeToPowerSeries.ringHom.map_pow]
        change (((p k : Polynomial M) : PowerSeries M)) ^ J =
          l6_psPoint S Gf amb J x (fun k => (p k : PowerSeries M)) (S.iY k)
        dsimp only [l6_psPoint, FrobSystem.iY]
        rw [Fin.addCases_right]
  exact DFunLike.congr_fun hcomp P

private lemma l6_gaussPoly_Qpoly (S : FrobSystem 𝔽) (J : ℕ)
    (x : Fin S.m → M) (p : Fin S.D → Polynomial M)
    (P : MvPolynomial (Fin S.NN) 𝔽) :
    gaussPoly M (S.h + 1) (l6_Qpoly S J x p P) =
      MvPolynomial.aeval (R := 𝔽)
        (l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (p k))) ^ J)) P := by
  classical
  let r : Fin S.NN → MvPolynomial (Fin (S.h + 1)) M := fun i =>
    Fin.addCases
      (fun v : Fin (S.m + (S.h + 1)) =>
        Fin.addCases (fun j : Fin S.m => MvPolynomial.C (x j))
          (fun t : Fin (S.h + 1) => MvPolynomial.X t) v)
      (fun k : Fin S.D => (l6_polyToMv S (p k)) ^ J) i
  have hQ : l6_Qpoly S J x p P = MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (algebraMap 𝔽 M)) r P := rfl
  rw [hQ]
  have hcomp : ((gaussPoly M (S.h + 1)).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r)) =
      (MvPolynomial.aeval (R := 𝔽)
        (l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (p k))) ^ J))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change gaussPoly M (S.h + 1)
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r (MvPolynomial.C c)) =
        MvPolynomial.aeval (R := 𝔽) (l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (p k))) ^ J)) (MvPolynomial.C c)
      simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
      change gaussPoly M (S.h + 1) (MvPolynomial.C (algebraMap 𝔽 M c)) =
        algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c
      rw [show gaussPoly M (S.h + 1) (MvPolynomial.C (algebraMap 𝔽 M c)) =
        gaussC M (S.h + 1) (algebraMap 𝔽 M c) from rfl]
      rfl
    · intro i
      refine Fin.addCases (fun v => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
        · change gaussPoly M (S.h + 1)
              (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r
                (MvPolynomial.X (S.ix j))) =
            MvPolynomial.aeval (R := 𝔽) (l6_pt (fun i => gaussC M (S.h + 1) (x i))
              (fun j => gaussVar M (S.h + 1) j)
              (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (p k))) ^ J))
              (MvPolynomial.X (S.ix j))
          rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, l6_pt_ix]
          have hr : r (S.ix j) = MvPolynomial.C (x j) := by
            dsimp only [r, FrobSystem.ix]
            rw [Fin.addCases_left, Fin.addCases_left]
          rw [hr]
          rfl
        · change gaussPoly M (S.h + 1)
              (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r
                (MvPolynomial.X (S.itz t))) =
            MvPolynomial.aeval (R := 𝔽) (l6_pt (fun i => gaussC M (S.h + 1) (x i))
              (fun j => gaussVar M (S.h + 1) j)
              (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (p k))) ^ J))
              (MvPolynomial.X (S.itz t))
          rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, l6_pt_itz]
          have hr : r (S.itz t) = MvPolynomial.X t := by
            dsimp only [r, FrobSystem.itz]
            rw [Fin.addCases_left, Fin.addCases_right]
          rw [hr]
          rfl
      · change gaussPoly M (S.h + 1)
            (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap 𝔽 M)) r
              (MvPolynomial.X (S.iY k))) =
          MvPolynomial.aeval (R := 𝔽) (l6_pt (fun i => gaussC M (S.h + 1) (x i))
            (fun j => gaussVar M (S.h + 1) j)
            (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (p k))) ^ J))
            (MvPolynomial.X (S.iY k))
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, l6_pt_iY]
        have hr : r (S.iY k) = (l6_polyToMv S (p k)) ^ J := by
          dsimp only [r, FrobSystem.iY]
          rw [Fin.addCases_right]
        rw [hr, map_pow]
  exact DFunLike.congr_fun hcomp P

/-- Coefficientwise congruence for polynomial evaluation in power series: the `m`-th coefficient
for `m < N` depends only on the coefficients below `N` of the coordinates. -/
private lemma l6_coeff_eq_of_coeff_eq {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ 𝔽) (u v : σ → PowerSeries M) (N : ℕ)
    (h : ∀ i, ∀ m < N, PowerSeries.coeff m (u i) = PowerSeries.coeff m (v i)) :
    ∀ m < N, PowerSeries.coeff m (MvPolynomial.aeval (R := 𝔽) u P) =
      PowerSeries.coeff m (MvPolynomial.aeval (R := 𝔽) v P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      intro m _
      simp [MvPolynomial.aeval_C]
  | add P Q ihP ihQ =>
      intro m hm
      have hP : MvPolynomial.aeval (R := 𝔽) u (P + Q) =
          MvPolynomial.aeval (R := 𝔽) u P + MvPolynomial.aeval (R := 𝔽) u Q :=
        map_add (MvPolynomial.aeval (R := 𝔽) u) P Q
      have hQ : MvPolynomial.aeval (R := 𝔽) v (P + Q) =
          MvPolynomial.aeval (R := 𝔽) v P + MvPolynomial.aeval (R := 𝔽) v Q :=
        map_add (MvPolynomial.aeval (R := 𝔽) v) P Q
      rw [hP, hQ, map_add, map_add, ihP m hm, ihQ m hm]
  | mul_X P i ih =>
      intro m hm
      have hP : MvPolynomial.aeval (R := 𝔽) u (P * MvPolynomial.X i) =
          MvPolynomial.aeval (R := 𝔽) u P * u i := by
        rw [map_mul, MvPolynomial.aeval_X]
      have hQ : MvPolynomial.aeval (R := 𝔽) v (P * MvPolynomial.X i) =
          MvPolynomial.aeval (R := 𝔽) v P * v i := by
        rw [map_mul, MvPolynomial.aeval_X]
      rw [hP, hQ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : x.1 < N := by omega
      have h2 : x.2 < N := by omega
      rw [ih x.1 h1, h i x.2 h2]

/-- Ultrametric power difference bound. -/
private lemma l6_norm_pow_sub_pow_le {R : Type*} [NormedField R] [IsUltrametricDist R]
    {a b : R} {Rb δ : ℝ} (hR : 1 ≤ Rb)
    (ha : ‖a‖ ≤ Rb) (hb : ‖b‖ ≤ Rb) (hab : ‖a - b‖ ≤ δ) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ Rb ^ k * δ ∧ ‖b ^ k‖ ≤ Rb ^ k := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hab
  induction k with
  | zero => simp [hδ]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · have hid : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
      rw [hid]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, pow_succ]
        calc ‖a‖ * ‖a ^ k - b ^ k‖ ≤ Rb * (Rb ^ k * δ) :=
              mul_le_mul ha ih1 (norm_nonneg _) (by linarith [pow_nonneg (by linarith : (0:ℝ) ≤ Rb) k])
          _ = Rb ^ k * Rb * δ := by ring
      · rw [norm_mul, pow_succ]
        have hbk : 0 ≤ ‖b ^ k‖ := norm_nonneg _
        calc ‖a - b‖ * ‖b ^ k‖ ≤ δ * Rb ^ k := mul_le_mul hab ih2 hbk hδ
          _ ≤ Rb ^ k * Rb * δ := by
              have hpos : 0 ≤ Rb ^ k := pow_nonneg (by linarith) k
              nlinarith [mul_nonneg (mul_nonneg hpos hδ) (sub_nonneg.mpr hR)]
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hb _

/-- `κ` of a polynomial restricted series is the Gauss polynomial in `t`. -/
private lemma l6_kappa_poly (S : FrobSystem 𝔽)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (Q : Polynomial M) :
    κ ⟨(Q : PowerSeries M), l6_isDisc_poly Q zero_lt_one⟩ =
      gaussPoly M (S.h + 1) (l6_polyToMv S Q) := by
  rw [l6_kappa_poly_aux (h := S.h) κ hκC hκt Q]
  rfl

/-- `κ` of a polynomial series `atPt x P` is the corresponding Gauss polynomial. -/
private lemma l6_kappa_poly_atPt (S : FrobSystem 𝔽) (x : Fin S.m → M)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (P : Polynomial (MvPolynomial (Fin S.m) 𝔽)) :
    κ ⟨((S.atPt x P : Polynomial M) : PowerSeries M),
        l6_isDisc_poly (S.atPt x P) zero_lt_one⟩ =
      gaussPoly M (S.h + 1)
        (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
          (MvPolynomial.X (0 : Fin (S.h + 1))) P) := by
  classical
  rw [l6_kappa_poly S κ hκC hκt]
  congr 1
  dsimp only [l6_polyToMv, FrobSystem.atPt]
  rw [show Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom P =
    P.map (MvPolynomial.aeval x).toRingHom from rfl, Polynomial.eval₂_map]

/-- Helper for L1b: coefficient Frobenius of a polynomial series. -/
private lemma l6_coeffFrob_coe_poly (p s : ℕ) [ExpChar M p] (P : Polynomial M) :
    coeffFrob p s (P : PowerSeries M) =
      ((P.map (iterateFrobenius M p s) : Polynomial M) : PowerSeries M) := by
  ext b
  simp [coeff_coeffFrob, Polynomial.coeff_map, iterateFrobenius_def]

/-- Helper for L1b: `MvPolynomial.map` of a univariate polynomial embedded in `(t,z)`. -/
private lemma l6_map_iterateFrob_eval₂_C_X {h : ℕ} (p s : ℕ) [ExpChar M p]
    (P : Polynomial M) :
    MvPolynomial.map (iterateFrobenius M p s)
      (Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
        (MvPolynomial.X (0 : Fin (h + 1))) P) =
      Polynomial.eval₂ (MvPolynomial.C : M →+* MvPolynomial (Fin (h + 1)) M)
        (MvPolynomial.X (0 : Fin (h + 1)))
        (P.map (iterateFrobenius M p s)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
      rw [Polynomial.eval₂_add, map_add, Polynomial.map_add, ihP, ihQ, Polynomial.eval₂_add]
  | monomial n a =>
      simp [Polynomial.eval₂_monomial]

/-- Helper for L1b: `κ` intertwines coefficient Frobenius with the Gauss Frobenius `σ`. -/
private lemma l6_kappa_coeffFrob_eq_sigma (h p s : ℕ) [ExpChar M p] [PerfectRing M p]
    (σ : GaussCompletion M (h + 1) →+* GaussCompletion M (h + 1))
    (hσ_poly : ∀ P : MvPolynomial (Fin (h + 1)) M,
      σ (gaussPoly M (h + 1) P) =
        gaussPoly M (h + 1) (MvPolynomial.map (iterateFrobenius M p s) P))
    (hσ_norm : ∀ x, ‖σ x‖ = ‖x‖ ^ (p ^ s))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (h + 1) 0)
    (hκnorm : ∀ f, ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1) :
    ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      σ (κ f) = κ ⟨coeffFrob p s (f : PowerSeries M),
        isDisc_coeffFrob p s le_rfl f.2⟩ := by
  classical
  haveI h1pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let fr : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →
      ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun f => ⟨coeffFrob p s (f : PowerSeries M), isDisc_coeffFrob p s le_rfl f.2⟩
  have hB1 : 1 ≤ p ^ s := Nat.one_le_pow s p (expChar_pos M p)
  have hσ_cont : Continuous σ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun y hy => ?_⟩
    have hy' : ‖y - x‖ < min 1 ε := by simpa [dist_eq_norm] using hy
    have hsub : σ (y - x) = σ y - σ x := by
      apply eq_sub_of_add_eq
      have h := σ.map_add' (y - x) x
      rw [sub_add_cancel] at h
      exact h.symm
    rw [dist_eq_norm, ← hsub, hσ_norm]
    have hpow : ‖y - x‖ ^ (p ^ s) ≤ ‖y - x‖ :=
      pow_le_of_le_one (norm_nonneg _)
        (le_of_lt (lt_of_lt_of_le hy' (min_le_left _ _)))
        (pow_pos (expChar_pos M p) s).ne'
    exact lt_of_le_of_lt hpow (lt_of_lt_of_le hy' (min_le_right _ _))
  have hκ_norm_eq : ∀ f, ‖κ f‖ = ‖f‖ := by
    intro f
    exact (hκnorm f).trans
      (TauCeti.PowerSeries.norm_eq_gaussNorm (R := M) (c := (1 : ℝ)) f).symm
  have hκ_cont : Continuous κ := by
    have hiso : Isometry κ := by
      apply Isometry.of_dist_eq
      intro f g
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : κ f - κ g = κ (f - g) := by
        symm
        apply eq_sub_of_add_eq
        have h := κ.map_add' (f - g) g
        rw [sub_add_cancel] at h
        exact h.symm
      rw [hsub, hκ_norm_eq]
    exact hiso.continuous
  have hnorm_sub : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖f‖ = discNorm 1 (f : PowerSeries M) := by
    intro f
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm (R := M) (c := (1 : ℝ)) f]
    rfl
  have hfr_norm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖fr f‖ = ‖f‖ ^ (p ^ s) := by
    intro f
    have h1 : ‖fr f‖ = discNorm 1 (coeffFrob p s (f : PowerSeries M)) := by
      rw [hnorm_sub (fr f)]
    rw [h1, discNorm_one_coeffFrob p s f.2, ← hnorm_sub f]
  have hfr_cont : Continuous fr := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun g hg => ?_⟩
    have hg' : ‖g - f‖ < min 1 ε := by simpa [dist_eq_norm] using hg
    have hsub : fr g - fr f = fr (g - f) := by
      apply Subtype.ext
      change coeffFrob p s (g : PowerSeries M) - coeffFrob p s (f : PowerSeries M) =
        coeffFrob p s ((↑(g - f) : PowerSeries M))
      rw [show (↑(g - f) : PowerSeries M) =
        (g : PowerSeries M) - (f : PowerSeries M) from rfl]
      have hmap : coeffFrob p s ((g : PowerSeries M) - (f : PowerSeries M)) =
          coeffFrob p s (g : PowerSeries M) - coeffFrob p s (f : PowerSeries M) := by
        apply eq_sub_of_add_eq
        have h := (coeffFrob p s).map_add' ((g : PowerSeries M) - (f : PowerSeries M))
          (f : PowerSeries M)
        rw [sub_add_cancel] at h
        exact h.symm
      exact hmap.symm
    rw [dist_eq_norm, hsub, hfr_norm]
    have hg1 : ‖g - f‖ < 1 := lt_of_lt_of_le hg' (min_le_left _ _)
    have hpow : ‖g - f‖ ^ (p ^ s) ≤ ‖g - f‖ :=
      pow_le_of_le_one (norm_nonneg _) (le_of_lt hg1)
        (pow_pos (expChar_pos M p) s).ne'
    exact lt_of_le_of_lt hpow (lt_of_lt_of_le hg' (min_le_right _ _))
  have hpoly : ∀ P : Polynomial M,
      σ (κ (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P)) =
        κ (fr (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P)) := by
    intro P
    have hsub : (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
        ⟨(P : PowerSeries M), l6_isDisc_poly P zero_lt_one⟩ := by
      apply Subtype.ext
      exact TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) P
    rw [hsub, l6_kappa_poly_aux κ hκC hκt P, hσ_poly]
    rw [l6_map_iterateFrob_eval₂_C_X p s P]
    have hfrP : fr ⟨(P : PowerSeries M), l6_isDisc_poly P zero_lt_one⟩ =
        ⟨((P.map (iterateFrobenius M p s) : Polynomial M) : PowerSeries M),
          l6_isDisc_poly (P.map (iterateFrobenius M p s)) zero_lt_one⟩ := by
      apply Subtype.ext
      exact l6_coeffFrob_coe_poly p s P
    rw [hfrP, l6_kappa_poly_aux κ hκC hκt]
  have hclosed : IsClosed {f : ↥(PowerSeries.IsRestricted.subring (R := M) 1) |
      σ (κ f) = κ (fr f)} :=
    isClosed_eq (hσ_cont.comp hκ_cont) (hκ_cont.comp hfr_cont)
  have hrange : Set.range (fun P : Polynomial M =>
      (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1))) ⊆
      {f | σ (κ f) = κ (fr f)} := by
    rintro _ ⟨P, rfl⟩
    exact hpoly P
  intro f
  have hmem : f ∈ closure (Set.range fun P : Polynomial M =>
      (TauCeti.PowerSeries.polynomialToRestricted (R := M) (c := (1 : ℝ)) P :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1))) := by
    have htend := TauCeti.PowerSeries.tendsto_trunc_atTop (R := M) (c := (1 : ℝ)) f
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
    refine ⟨PowerSeries.trunc n (f : PowerSeries M), ?_⟩
    apply Subtype.ext
    exact TauCeti.PowerSeries.coe_polynomialToRestricted (R := M) (c := (1 : ℝ)) _
  exact hclosed.closure_subset_iff.mpr hrange hmem

set_option maxHeartbeats 1200000 in
/-- Analytic continuation step: a polynomial identity vanishing at the Gauss point evaluates to zero
at the marking in `M`. -/
private theorem l6_gauss_to_eval (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h)
    (amb : AmbientData 𝔽 L M) (J : ℕ) (P : MvPolynomial (Fin S.NN) 𝔽)
    (x : Fin S.m → M) (g : Fin S.D → PowerSeries M)
    (hdisc : ∀ k, IsDisc ‖Gf.θ‖ (g k))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+*
      GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    (hvan : MvPolynomial.aeval (R := 𝔽)
      (l6_pt (fun i => gaussC M (S.h + 1) (x i))
        (fun j => gaussVar M (S.h + 1) j)
        (fun k => (κ ⟨g k, (isDisc_mono zero_lt_one Gf.one_lt_norm_theta.le
          (hdisc k)).1⟩) ^ J)) P = 0) :
    MvPolynomial.aeval (R := 𝔽)
      (l6_pt x (fun j => amb.ι (Gf.marking j))
        (fun k => (psEval (g k) (amb.ι Gf.θ)) ^ J)) P = 0 := by
  classical
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) :=
    isUltrametricDist_gaussCompletion
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  let h1 : ∀ k, IsDisc 1 (g k) := fun k =>
    (isDisc_mono zero_lt_one hb.le (hdisc k)).1
  let f : Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun k => ⟨g k, h1 k⟩
  let f_n : ℕ → Fin S.D → ↥(PowerSeries.IsRestricted.subring (R := M) 1) :=
    fun n k => ⟨((PowerSeries.trunc n (g k) : Polynomial M) : PowerSeries M),
      l6_isDisc_poly (PowerSeries.trunc n (g k)) zero_lt_one⟩
  let gtrunc : ℕ → Fin S.D → PowerSeries M := fun n k =>
    ((PowerSeries.trunc n (g k) : Polynomial M) : PowerSeries M)
  let Q : ℕ → MvPolynomial (Fin (S.h + 1)) M :=
    fun n => l6_Qpoly S J x (fun k => PowerSeries.trunc n (g k)) P
  let ptK : Fin S.NN → GaussCompletion M (S.h + 1) :=
    l6_pt (fun i => gaussC M (S.h + 1) (x i))
      (fun j => gaussVar M (S.h + 1) j)
      (fun k => (κ (f k)) ^ J)
  let ptKn : ℕ → Fin S.NN → GaussCompletion M (S.h + 1) :=
    fun n => l6_pt (fun i => gaussC M (S.h + 1) (x i))
      (fun j => gaussVar M (S.h + 1) j)
      (fun k => (κ (f_n n k)) ^ J)
  have hfn_eq : ∀ n k, κ (f_n n k) =
      gaussPoly M (S.h + 1) (l6_polyToMv S (PowerSeries.trunc n (g k))) := by
    intro n k
    exact l6_kappa_poly S κ hκC hκt (PowerSeries.trunc n (g k))
  have hQ_eq : ∀ n, gaussPoly M (S.h + 1) (Q n) =
      MvPolynomial.aeval (R := 𝔽) (ptKn n) P := by
    intro n
    dsimp only [Q, ptKn]
    rw [l6_gaussPoly_Qpoly]
    refine congrArg (fun pt : Fin S.NN → GaussCompletion M (S.h + 1) =>
      MvPolynomial.aeval (R := 𝔽) pt P) ?_
    funext i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change l6_pt (fun i => gaussC M (S.h + 1) (x i))
            (fun j => gaussVar M (S.h + 1) j)
            (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (PowerSeries.trunc n (g k)))) ^ J)
            (S.ix j) =
          l6_pt (fun i => gaussC M (S.h + 1) (x i))
            (fun j => gaussVar M (S.h + 1) j) (fun k => κ (f_n n k) ^ J) (S.ix j)
        rw [l6_pt_ix, l6_pt_ix]
      · change l6_pt (fun i => gaussC M (S.h + 1) (x i))
            (fun j => gaussVar M (S.h + 1) j)
            (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (PowerSeries.trunc n (g k)))) ^ J)
            (S.itz t) =
          l6_pt (fun i => gaussC M (S.h + 1) (x i))
            (fun j => gaussVar M (S.h + 1) j) (fun k => κ (f_n n k) ^ J) (S.itz t)
        rw [l6_pt_itz, l6_pt_itz]
    · change l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (gaussPoly M (S.h + 1) (l6_polyToMv S (PowerSeries.trunc n (g k)))) ^ J)
          (S.iY k) =
        l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j) (fun k => κ (f_n n k) ^ J) (S.iY k)
      rw [l6_pt_iY, l6_pt_iY, hfn_eq n k]
  let Rb : ℝ := 1 + (∑ i : Fin S.m, ‖x i‖) +
    (∑ k : Fin S.D, (‖κ (f k)‖ + ‖κ (f k)‖ ^ J))
  have hsumx_nonneg : 0 ≤ ∑ i : Fin S.m, ‖x i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hsumy_nonneg : 0 ≤ ∑ k : Fin S.D, (‖κ (f k)‖ + ‖κ (f k)‖ ^ J) :=
    Finset.sum_nonneg fun k _ =>
      add_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) J)
  have hRb1 : 1 ≤ Rb := by dsimp only [Rb]; linarith
  have hx_le_Rb : ∀ i, ‖x i‖ ≤ Rb := by
    intro i
    have hmem := Finset.single_le_sum (f := fun i : Fin S.m => ‖x i‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp only [Rb]; linarith
  have hfk_base_le_Rb : ∀ k, ‖κ (f k)‖ ≤ Rb := by
    intro k
    have hmem := Finset.single_le_sum
      (f := fun k : Fin S.D => ‖κ (f k)‖ + ‖κ (f k)‖ ^ J)
      (fun k _ => add_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) J))
      (Finset.mem_univ k)
    have hle : ‖κ (f k)‖ ≤ ‖κ (f k)‖ + ‖κ (f k)‖ ^ J := by
      linarith [pow_nonneg (norm_nonneg (κ (f k))) J]
    dsimp only [Rb]; linarith
  have hfk_pow_le_Rb : ∀ k, ‖κ (f k)‖ ^ J ≤ Rb := by
    intro k
    have hmem := Finset.single_le_sum
      (f := fun k : Fin S.D => ‖κ (f k)‖ + ‖κ (f k)‖ ^ J)
      (fun k _ => add_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) J))
      (Finset.mem_univ k)
    have hle : ‖κ (f k)‖ ^ J ≤ ‖κ (f k)‖ + ‖κ (f k)‖ ^ J := by
      linarith [norm_nonneg (κ (f k))]
    dsimp only [Rb]; linarith
  have hfn_le : ∀ n k, ‖κ (f_n n k)‖ ≤ ‖κ (f k)‖ := by
    intro n k
    rw [hκnorm, hκnorm]
    change discNorm 1 (((PowerSeries.trunc n (g k) : Polynomial M)) : PowerSeries M) ≤
      discNorm 1 (g k)
    exact l6_discNorm_trunc_le (h1 k) n
  have hptK_norm : ∀ i, ‖ptK i‖ ≤ Rb := by
    intro i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f k)) ^ J) (S.ix j)‖ ≤ Rb
        rw [l6_pt_ix, norm_gaussC]
        exact hx_le_Rb j
      · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f k)) ^ J) (S.itz t)‖ ≤ Rb
        rw [l6_pt_itz, gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRb1
    · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
        (fun j => gaussVar M (S.h + 1) j)
        (fun k => (κ (f k)) ^ J) (S.iY k)‖ ≤ Rb
      rw [l6_pt_iY, norm_pow]
      exact hfk_pow_le_Rb k
  have hptKn_norm : ∀ n i, ‖ptKn n i‖ ≤ Rb := by
    intro n i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f_n n k)) ^ J) (S.ix j)‖ ≤ Rb
        rw [l6_pt_ix, norm_gaussC]
        exact hx_le_Rb j
      · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f_n n k)) ^ J) (S.itz t)‖ ≤ Rb
        rw [l6_pt_itz, gaussVar, norm_gaussPoly, gaussNormMv_X]
        exact hRb1
    · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
        (fun j => gaussVar M (S.h + 1) j)
        (fun k => (κ (f_n n k)) ^ J) (S.iY k)‖ ≤ Rb
      rw [l6_pt_iY, norm_pow]
      have hpow : ‖κ (f_n n k)‖ ^ J ≤ ‖κ (f k)‖ ^ J :=
        pow_le_pow_left₀ (norm_nonneg _) (hfn_le n k) J
      exact hpow.trans (hfk_pow_le_Rb k)
  have htrunc_tend : ∀ k, Tendsto (fun n => κ (f_n n k)) atTop (nhds (κ (f k))) := by
    intro k
    exact l6_kappa_trunc_tendsto S κ hκnorm (h1 k)
  let δ : ℕ → ℝ := fun n =>
    Rb ^ J * ∑ k : Fin S.D, ‖κ (f_n n k) - κ (f k)‖
  have hδ_nonneg : ∀ n, 0 ≤ δ n := fun n =>
    mul_nonneg (pow_nonneg (le_trans zero_le_one hRb1) J)
      (Finset.sum_nonneg fun k _ => norm_nonneg _)
  have hδ_tend : Tendsto δ atTop (nhds 0) := by
    have hper : ∀ k, Tendsto (fun n => ‖κ (f_n n k) - κ (f k)‖) atTop (nhds 0) := by
      intro k
      have hsub : Tendsto (fun n => κ (f_n n k) - κ (f k)) atTop (nhds 0) := by
        have hconst : Tendsto (fun _ : ℕ => κ (f k)) atTop (nhds (κ (f k))) :=
          tendsto_const_nhds
        have h := (htrunc_tend k).sub hconst
        simpa using h
      simpa using hsub.norm
    have hsum : ∀ s : Finset (Fin S.D),
        Tendsto (fun n => ∑ k ∈ s, ‖κ (f_n n k) - κ (f k)‖) atTop
          (nhds (∑ k ∈ s, (0 : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | insert a s ha ih =>
          have h := (hper a).add ih
          simpa [Finset.sum_insert ha] using h
    have hsum0 : Tendsto (fun n => ∑ k : Fin S.D, ‖κ (f_n n k) - κ (f k)‖)
        atTop (nhds 0) := by simpa using hsum Finset.univ
    have hconstR : Tendsto (fun _ : ℕ => Rb ^ J) atTop (nhds (Rb ^ J)) :=
      tendsto_const_nhds
    have hmul := hconstR.mul hsum0
    simpa [δ] using hmul
  have hpt_diff : ∀ n i, ‖ptKn n i - ptK i‖ ≤ δ n := by
    intro n i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f_n n k)) ^ J) (S.ix j) -
          l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f k)) ^ J) (S.ix j)‖ ≤ δ n
        rw [l6_pt_ix, l6_pt_ix, sub_self, norm_zero]
        exact hδ_nonneg n
      · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f_n n k)) ^ J) (S.itz t) -
          l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f k)) ^ J) (S.itz t)‖ ≤ δ n
        rw [l6_pt_itz, l6_pt_itz, sub_self, norm_zero]
        exact hδ_nonneg n
    · change ‖l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f_n n k)) ^ J) (S.iY k) -
          l6_pt (fun i => gaussC M (S.h + 1) (x i))
          (fun j => gaussVar M (S.h + 1) j)
          (fun k => (κ (f k)) ^ J) (S.iY k)‖ ≤ δ n
      rw [l6_pt_iY, l6_pt_iY]
      have ha : ‖κ (f_n n k)‖ ≤ Rb := (hfn_le n k).trans (hfk_base_le_Rb k)
      have hb' : ‖κ (f k)‖ ≤ Rb := hfk_base_le_Rb k
      have hpow := (l6_norm_pow_sub_pow_le (Rb := Rb)
        (δ := ‖κ (f_n n k) - κ (f k)‖) hRb1 ha hb' le_rfl J).1
      have hterm_le : ‖κ (f_n n k) - κ (f k)‖ ≤
          ∑ k : Fin S.D, ‖κ (f_n n k) - κ (f k)‖ :=
        Finset.single_le_sum (f := fun k : Fin S.D => ‖κ (f_n n k) - κ (f k)‖)
          (fun k _ => norm_nonneg _) (Finset.mem_univ k)
      have hmul := mul_le_mul_of_nonneg_left hterm_le
        (pow_nonneg (le_trans zero_le_one hRb1) J)
      exact hpow.trans (by simpa [δ] using hmul)
  have hF_M : ∀ c : 𝔽, ‖algebraMap 𝔽 M c‖ ≤ 1 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have h1' : algebraMap 𝔽 M c = amb.ι (algebraMap 𝔽 L c) := (amb.ι.commutes c).symm
      rw [h1', amb.isometry, Gf.norm_const c hc]
  have hF_K : ∀ c : 𝔽, ‖algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c‖ ≤ 1 := by
    intro c
    have h1' : algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c =
        gaussC M (S.h + 1) (algebraMap 𝔽 M c) := rfl
    rw [h1', norm_gaussC]
    exact hF_M c
  have hbound : ∀ n, gaussNormMv (Q n) ≤ Rb ^ P.totalDegree * δ n := by
    intro n
    have hlip := norm_aeval_sub_aeval_le (R := GaussCompletion M (S.h + 1)) hF_K P
      (ptKn n) ptK (Rb := Rb) (δ := δ n) hRb1 (hδ_nonneg n) (hptKn_norm n)
      hptK_norm (hpt_diff n) (le_rfl : P.totalDegree ≤ P.totalDegree)
    have hzero : MvPolynomial.aeval (R := 𝔽) ptK P = 0 := hvan
    rw [show gaussNormMv (Q n) = ‖MvPolynomial.aeval (R := 𝔽) (ptKn n) P‖ by
      rw [← norm_gaussPoly (Q n), hQ_eq n]]
    rw [show MvPolynomial.aeval (R := 𝔽) (ptKn n) P =
        MvPolynomial.aeval (R := 𝔽) (ptKn n) P - MvPolynomial.aeval (R := 𝔽) ptK P by
      rw [hzero, sub_zero]]
    exact hlip
  have hRbpow_tend : Tendsto (fun n => Rb ^ P.totalDegree * δ n) atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ => Rb ^ P.totalDegree) atTop
        (nhds (Rb ^ P.totalDegree)) := tendsto_const_nhds
    have h := hconst.mul hδ_tend
    simpa using h
  have hgn_tend : Tendsto (fun n => gaussNormMv (Q n)) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => gaussNormMv_nonneg _)
      (Eventually.of_forall fun n => hbound n) hRbpow_tend
  let F_t : PowerSeries M :=
    MvPolynomial.aeval (R := 𝔽) (l6_psPoint S Gf amb J x g) P
  have hcoord : ∀ n, ∀ i : Fin S.NN, ∀ m < n,
      PowerSeries.coeff m (l6_psPoint S Gf amb J x (gtrunc n) i) =
      PowerSeries.coeff m (l6_psPoint S Gf amb J x g i) := by
    intro n i m hm
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change PowerSeries.coeff m (l6_psPoint S Gf amb J x (gtrunc n) (S.ix j)) =
          PowerSeries.coeff m (l6_psPoint S Gf amb J x g (S.ix j))
        rw [l6_psPoint_ix, l6_psPoint_ix]
      · change PowerSeries.coeff m (l6_psPoint S Gf amb J x (gtrunc n) (S.itz t)) =
          PowerSeries.coeff m (l6_psPoint S Gf amb J x g (S.itz t))
        refine Fin.cases ?_ (fun j => ?_) t
        · rw [l6_psPoint_itz0, l6_psPoint_itz0]
        · rw [l6_psPoint_itz_succ, l6_psPoint_itz_succ]
    · change PowerSeries.coeff m (l6_psPoint S Gf amb J x (gtrunc n) (S.iY k)) =
        PowerSeries.coeff m (l6_psPoint S Gf amb J x g (S.iY k))
      rw [l6_psPoint_iY, l6_psPoint_iY]
      refine l6_pow_coeff_eq_of_coeff_eq n ?_ J m hm
      intro r hr
      change PowerSeries.coeff r (gtrunc n k) = PowerSeries.coeff r (g k)
      dsimp only [gtrunc]
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hr]
  have hcoeff_bound : ∀ n a, a < n → ‖F_t.coeff a‖ ≤ gaussNormMv (Q n) := by
    intro n a han
    have hce := l6_coeff_eq_of_coeff_eq P
      (l6_psPoint S Gf amb J x (gtrunc n)) (l6_psPoint S Gf amb J x g) n (hcoord n) a han
    have hcast := l6_evalTZ_Qpoly_cast S Gf amb J x
      (fun k => PowerSeries.trunc n (g k)) P
    have hleft : PowerSeries.coeff a (MvPolynomial.aeval (R := 𝔽)
        (l6_psPoint S Gf amb J x (gtrunc n)) P) =
        (l6_evalTZ S Gf amb (Q n)).coeff a := by
      rw [← hcast, Polynomial.coeff_coe]
    have hright : PowerSeries.coeff a (MvPolynomial.aeval (R := 𝔽)
        (l6_psPoint S Gf amb J x g) P) = F_t.coeff a := rfl
    have heq : F_t.coeff a = (l6_evalTZ S Gf amb (Q n)).coeff a := by
      rw [← hright, ← hce, hleft]
    rw [heq]
    exact l6_coeff_evalTZ_le S Gf amb (Q n) a
  have hzero_all : ∀ a, F_t.coeff a = 0 := by
    intro a
    have hnormzero : ‖F_t.coeff a‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖F_t.coeff a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hev : ∀ᶠ n in Filter.atTop, gaussNormMv (Q n) < ‖F_t.coeff a‖ :=
        hgn_tend.eventually (gt_mem_nhds hpos)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      let n := max N (a + 1)
      have hn1 : N ≤ n := le_max_left _ _
      have hn2 : a < n := lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_right _ _)
      have hle := hcoeff_bound n a hn2
      have hlt := hN n hn1
      linarith
    exact norm_eq_zero.mp hnormzero
  have hFzero : F_t = 0 := PowerSeries.ext fun a => by simp [hzero_all a]
  rw [← l6_psEval_aeval_psPoint S Gf amb J x g hb0 hdisc P]
  change psEval F_t (amb.ι Gf.θ) = 0
  rw [hFzero]
  simp [psEval]

/-- L6 helper D: specialize a `K`-vanishing identity of `P_j` (after applying `σ^N` and
evaluating at the marking roots) to the `M`-valued identity at `θ_N`, in the form required by
`contract`. -/
theorem l6_specialize
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    (hκG : ∀ k, ∃ hk : IsDisc 1 (G k), Gk k = κ ⟨G k, hk⟩) :
    ∀ᶠ ℓ in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j : Fin (n ℓ),
        MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
          (S.powY (J ℓ) (P ℓ j)) = 0) →
      ∀ (N : ℕ) (j : Fin (n ℓ)) (θN : M), θN ^ (Fintype.card 𝔽 ^ N) = amb.ι Gf.θ →
        aeval (Fin.append (Fin.append (fun i => x i ^ (Fintype.card 𝔽 ^ N))
            (fun k => amb.ι (Gf.marking k)))
          (fun k => psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N))) (S.powY (J ℓ) (P ℓ j)) = 0 := by
  classical
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one Gf.one_lt_norm_theta
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : Fintype.card 𝔽 = p ^ s := by simpa [s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  haveI : PerfectRing M p := by
    haveI : PerfectField M := IsAlgClosed.perfectField M
    infer_instance
  have hfixQN : ∀ N : ℕ, ∀ c : 𝔽,
      (algebraMap 𝔽 M c) ^ (Fintype.card 𝔽 ^ N) = algebraMap 𝔽 M c := by
    intro N c
    rw [← map_pow]
    exact congrArg (algebraMap 𝔽 M) (FiniteField.pow_card_pow N c)
  have hQpow_eq : ∀ N : ℕ, Fintype.card 𝔽 ^ N = p ^ (s * N) := by
    intro N
    rw [hqcard', ← pow_mul]
  refine Filter.Eventually.of_forall ?_
  intro ℓ x hxV hmark hball hvanAll N j θN hθN
  let B : ℕ := Fintype.card 𝔽 ^ N
  let Jℓ : ℕ := J ℓ
  have hvan := hvanAll j
  have hxmem : x ∈ S.fibreBall Gf amb η ρ₀ := ⟨hmark, hball⟩
  have hxdisc : ∀ k, IsDisc ‖Gf.θ‖ (Gx x k) := fun k => hdisc x hxmem k
  have h1x : ∀ k, IsDisc 1 (Gx x k) := fun k =>
    (isDisc_mono zero_lt_one (le_of_lt Gf.one_lt_norm_theta) (hxdisc k)).1
  have hgxK : ∀ k, l6_gxK κ (Gx x k) = κ ⟨Gx x k, h1x k⟩ := by
    intro k
    dsimp only [l6_gxK]
    rw [dif_pos (h1x k)]
  have hvan' : MvPolynomial.aeval (R := 𝔽)
      (l6_pt (fun i => gaussC M (S.h + 1) (x i))
        (fun t => gaussVar M (S.h + 1) t)
        (fun k => (κ ⟨Gx x k, h1x k⟩) ^ Jℓ)) (P ℓ j) = 0 := by
    dsimp only [l6_gaussPoint] at hvan
    rw [l6_aeval_powY] at hvan
    simp_rw [hgxK] at hvan
    exact hvan
  obtain ⟨σ, hσ_poly, hσ_norm, hσ_bij⟩ := exists_gaussFrob (K := M) p (S.h + 1) (s * N)
  have hσ_gaussC : ∀ a : M, σ (gaussC M (S.h + 1) a) =
      gaussC M (S.h + 1) (a ^ B) := by
    intro a
    change σ (gaussPoly M (S.h + 1) (MvPolynomial.C a)) =
      gaussPoly M (S.h + 1) (MvPolynomial.C (a ^ B))
    rw [hσ_poly, MvPolynomial.map_C]
    congr 1
    rw [iterateFrobenius_def]
    have hB : B = p ^ (s * N) := hQpow_eq N
    rw [hB]
  have hσ_const : ∀ c : 𝔽,
      σ (algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c) =
        algebraMap 𝔽 (GaussCompletion M (S.h + 1)) c := by
    intro c
    change σ (gaussC M (S.h + 1) (algebraMap 𝔽 M c)) =
      gaussC M (S.h + 1) (algebraMap 𝔽 M c)
    rw [hσ_gaussC]
    congr 2
    exact hfixQN N c
  have hσ_var : ∀ t : Fin (S.h + 1),
      σ (gaussVar M (S.h + 1) t) = gaussVar M (S.h + 1) t := by
    intro t
    have h := hσ_poly (MvPolynomial.X t)
    simpa [gaussVar] using h
  have hκfrob : ∀ k, σ (κ (⟨Gx x k, h1x k⟩ :
      ↥(PowerSeries.IsRestricted.subring (R := M) 1))) =
      κ (⟨coeffFrob p (s * N) (Gx x k),
        isDisc_coeffFrob p (s * N) le_rfl (h1x k)⟩ :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) := by
    intro k
    exact l6_kappa_coeffFrob_eq_sigma (S.h) p (s * N) σ hσ_poly hσ_norm
      κ hκC hκt hκnorm ⟨Gx x k, h1x k⟩
  let pt0 : Fin S.NN → GaussCompletion M (S.h + 1) :=
    l6_pt (fun i => gaussC M (S.h + 1) (x i))
      (fun t => gaussVar M (S.h + 1) t)
      (fun k => (κ ⟨Gx x k, h1x k⟩) ^ Jℓ)
  let pt1 : Fin S.NN → GaussCompletion M (S.h + 1) :=
    l6_pt (fun i => gaussC M (S.h + 1) (x i ^ B))
      (fun t => gaussVar M (S.h + 1) t)
      (fun k => (κ ⟨coeffFrob p (s * N) (Gx x k),
        isDisc_coeffFrob p (s * N) le_rfl (h1x k)⟩) ^ Jℓ)
  have hσ_aeval : ∀ (pt : Fin S.NN → GaussCompletion M (S.h + 1))
      (Q : MvPolynomial (Fin S.NN) 𝔽),
      σ (MvPolynomial.aeval (R := 𝔽) pt Q) =
        MvPolynomial.aeval (R := 𝔽) (fun i => σ (pt i)) Q := by
    intro pt Q
    let Lmap : MvPolynomial (Fin S.NN) 𝔽 →+* GaussCompletion M (S.h + 1) :=
      σ.comp (MvPolynomial.aeval (R := 𝔽) pt).toRingHom
    let Rmap : MvPolynomial (Fin S.NN) 𝔽 →+* GaussCompletion M (S.h + 1) :=
      (MvPolynomial.aeval (R := 𝔽) (fun i => σ (pt i))).toRingHom
    have hLR : Lmap = Rmap := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change σ (MvPolynomial.aeval (R := 𝔽) pt (MvPolynomial.C c)) =
          MvPolynomial.aeval (R := 𝔽) (fun i => σ (pt i)) (MvPolynomial.C c)
        simp only [MvPolynomial.aeval_C]
        exact hσ_const c
      · intro i
        change σ (MvPolynomial.aeval (R := 𝔽) pt (MvPolynomial.X i)) =
          MvPolynomial.aeval (R := 𝔽) (fun i => σ (pt i)) (MvPolynomial.X i)
        simp only [MvPolynomial.aeval_X]
    exact DFunLike.congr_fun hLR Q
  have hptσ : (fun i => σ (pt0 i)) = pt1 := by
    funext i
    refine Fin.addCases (fun v => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun t => ?_) v
      · change σ (pt0 (S.ix j)) = pt1 (S.ix j)
        dsimp only [pt0, pt1]
        rw [l6_pt_ix, l6_pt_ix, hσ_gaussC]
      · change σ (pt0 (S.itz t)) = pt1 (S.itz t)
        dsimp only [pt0, pt1]
        rw [l6_pt_itz, l6_pt_itz, hσ_var]
    · change σ (pt0 (S.iY k)) = pt1 (S.iY k)
      dsimp only [pt0, pt1]
      rw [l6_pt_iY, l6_pt_iY, map_pow, hκfrob k]
  have hσzero : MvPolynomial.aeval (R := 𝔽) pt1 (P ℓ j) = 0 := by
    have h := congrArg σ hvan'
    rw [map_zero] at h
    rw [hσ_aeval] at h
    rw [hptσ] at h
    exact h
  let g' : Fin S.D → PowerSeries M := fun k => coeffFrob p (s * N) (Gx x k)
  have hg'disc : ∀ k, IsDisc ‖Gf.θ‖ (g' k) := by
    intro k
    dsimp only [g']
    exact isDisc_coeffFrob p (s * N) (le_of_lt Gf.one_lt_norm_theta) (hxdisc k)
  have hmzero := l6_gauss_to_eval S Gf amb Jℓ (P ℓ j) (fun i => x i ^ B) g'
    hg'disc κ hκC hκt hκnorm hσzero
  have hθN_le : ‖θN‖ ≤ ‖Gf.θ‖ := by
    have hQpos : 0 < Fintype.card 𝔽 := Fintype.card_pos
    have hB1 : 1 ≤ B := Nat.one_le_pow N _ hQpos
    have hnorm : ‖θN‖ ^ B = ‖Gf.θ‖ := by
      rw [← norm_pow, hθN]
      exact amb.isometry Gf.θ
    by_cases h1 : ‖θN‖ ≤ 1
    · exact h1.trans (le_of_lt Gf.one_lt_norm_theta)
    · push_neg at h1
      have hlepow : ‖θN‖ ≤ ‖θN‖ ^ B := by
        calc ‖θN‖ = ‖θN‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖θN‖ ^ B := pow_le_pow_right₀ (le_of_lt h1) hB1
      rw [hnorm] at hlepow
      exact hlepow
  have hpseval : ∀ k, psEval (g' k) (amb.ι Gf.θ) = (psEval (Gx x k) θN) ^ B := by
    intro k
    have hroot := l6_psEval_coeffPow_root (p := p) (k := s * N) (B := B)
      (hQpow_eq N) hb0 (le_of_lt Gf.one_lt_norm_theta) (hxdisc k)
      (amb.isometry Gf.θ) hθN_le hθN
    have hgeq : g' k = coeffPow B (Gx x k) := by
      dsimp only [g']
      exact (l6_coeffPow_eq_coeffFrob (p := p) (k := s * N) (B := B)
        (hQpow_eq N) (Gx x k)).symm
    rw [hgeq]
    exact hroot
  have hgoalY : (fun k : Fin S.D => ((psEval (Gx x k) θN) ^ B) ^ Jℓ) =
      fun k : Fin S.D => (psEval (g' k) (amb.ι Gf.θ)) ^ Jℓ := by
    funext k
    rw [hpseval k]
  change MvPolynomial.aeval (R := 𝔽)
    (l6_pt (fun i => x i ^ B) (fun k => amb.ι (Gf.marking k))
      (fun k => (psEval (Gx x k) θN) ^ B)) (S.powY Jℓ (P ℓ j)) = 0
  rw [l6_aeval_powY]
  rw [hgoalY]
  exact hmzero

private lemma l6_rpow_neg_pow (b : ℝ) (hb : 0 ≤ b) (l k : ℕ) :
    b ^ (-((l : ℝ) ^ k)) = (b ^ (l ^ k))⁻¹ := by
  rw [show (l : ℝ) ^ k = ((l ^ k : ℕ) : ℝ) by rw [Nat.cast_pow]]
  rw [Real.rpow_neg hb, Real.rpow_natCast]

private lemma l6_rpow_pow (b : ℝ) (hb : 0 ≤ b) (l k : ℕ) :
    b ^ ((l : ℝ) ^ k) = b ^ (l ^ k) := by
  rw [show (l : ℝ) ^ k = ((l ^ k : ℕ) : ℝ) by rw [Nat.cast_pow]]
  rw [Real.rpow_natCast]

private lemma l6_alpha_nonneg (S : FrobSystem 𝔽)
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (x : Fin S.m → M)
    (J n : ℕ) (P : Fin n → MvPolynomial (Fin S.NN) 𝔽) :
    0 ≤ l6_alpha S κ Gx x J n P := by
  dsimp only [l6_alpha]
  exact Real.iSup_nonneg (fun Q => div_nonneg (norm_nonneg _)
    (le_trans zero_le_one (le_max_left _ _)))

private lemma l6_map_sum_ringHom {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {ι : Type*} (s : Finset ι) (g : ι → R) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_zero]
  | insert a s ha ih =>
      calc f (∑ i ∈ insert a s, g i)
          = f (g a + ∑ i ∈ s, g i) := by rw [Finset.sum_insert ha]
        _ = f (g a) + f (∑ i ∈ s, g i) := f.map_add' _ _
        _ = f (g a) + ∑ i ∈ s, f (g i) := by rw [ih]
        _ = ∑ i ∈ insert a s, f (g i) := (Finset.sum_insert (s := s) (f := fun i => f (g i)) ha).symm

private lemma l6_gauss_sum_pow_char {ι : Type*} (s : Finset ι)
    (f : ι → GaussCompletion M (S.h + 1)) {p k : ℕ} [Fact p.Prime] [CharP M p] :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, f i ^ (p ^ k) := by
  classical
  haveI : Infinite M := inferInstance
  have hgaussCinj : Function.Injective (gaussC M (S.h + 1)) :=
    l6_gaussC_injective
  letI : AddMonoidWithOne (GaussCompletion M (S.h + 1)) := inferInstance
  haveI : CharP (GaussCompletion M (S.h + 1)) p :=
    charP_of_injective_ringHom hgaussCinj p
  exact sum_pow_char_pow p k s f

private lemma l6_gauss_add_pow_char (a b : GaussCompletion M (S.h + 1)) {p k : ℕ}
    [Fact p.Prime] [CharP M p] :
    (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
  classical
  haveI : Infinite M := inferInstance
  have hgaussCinj : Function.Injective (gaussC M (S.h + 1)) :=
    l6_gaussC_injective
  letI : AddMonoidWithOne (GaussCompletion M (S.h + 1)) := inferInstance
  haveI : CharP (GaussCompletion M (S.h + 1)) p :=
    charP_of_injective_ringHom hgaussCinj p
  exact add_pow_char_pow a b p k

set_option maxHeartbeats 1200000 in
/-- L6-c helper (iv): the `σ`-semilinear substitution and contraction bound for the specialized
span of vertical relations on the small fibre ball.

The statement includes the two inputs flagged in review 1980: the L2 inverse/bounds
`hAbound` with constant `CA`, and stability of the specialized span `hstab` under the
`σ`-semilinear affine substitution. The evaluation in `l6_alpha` is the ordinary `J`-th
power (as in the preprint, where `[J]` denotes coordinatewise `J`-th power for a power `J`
of the characteristic); the contraction constant is `CA ^ (2 J H)` and the exponent on `α_x`
is `Q = |𝔽|`, as in `lem:contract`. -/
theorem l6_sigma_subst_bound
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    (hκG : ∀ k, ∃ hk : IsDisc 1 (G k), Gk k = κ ⟨G k, hk⟩)
    (CA : ℝ) (hCA : 1 ≤ CA) (Cr : ℕ)
    (σ : GaussCompletion M (S.h + 1) →+* GaussCompletion M (S.h + 1))
    (hσC : ∀ a : M, σ (gaussC M (S.h + 1) a) =
      gaussC M (S.h + 1) (a ^ Fintype.card 𝔽))
    (hσvar : ∀ t : Fin (S.h + 1), σ (gaussVar M (S.h + 1) t) =
      gaussVar M (S.h + 1) t)
    (hσnorm : ∀ y : GaussCompletion M (S.h + 1),
      ‖σ y‖ = ‖y‖ ^ Fintype.card 𝔽)
    (hσbij : Function.Bijective σ)
    (hAbound : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
      ∃ Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)),
        Ainv * l6_Ab S x = 1 ∧
        (∀ i k, ‖Ainv i k‖ ≤ CA) ∧
        (∀ i, gaussNormMv (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
          (MvPolynomial.X (0 : Fin (S.h + 1))) (S.b i)) ≤ CA))
    (hstab : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
      ∀ Q ∈ l6_relSpan S x (n ℓ) (P ℓ),
        ∃ Q' ∈ l6_relSpan S x (n ℓ) (P ℓ),
          Q = l6_affineSubst S
            (fun i k => (l6_Ab S x i k) ^ (J ℓ))
            (fun i => (l6_bvec S x i) ^ (J ℓ))
            (MvPolynomial.map σ Q')) :
    ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
      l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
        CA ^ (2 * J ℓ * Hd ℓ) * (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 := by
  classical
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  haveI : Infinite M := inferInstance
  have hgaussCinj : Function.Injective (gaussC M (S.h + 1)) :=
    l6_gaussC_injective
  haveI : IsUltrametricDist (GaussCompletion M (S.h + 1)) :=
    isUltrametricDist_gaussCompletion
  obtain ⟨p, hpcharF, ⟨sNat, hsNat⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP 𝔽 p := hpcharF
  let s : ℕ := sNat
  have hqcard' : Fintype.card 𝔽 = p ^ s := by simpa [s] using hqcard
  have hringchar : ringChar 𝔽 = p := ringChar.eq (R := 𝔽) p
  have hinjF : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinjF p
  haveI : ExpChar M p := inferInstance
  haveI : PerfectRing M p := by
    haveI : PerfectField M := IsAlgClosed.perfectField M
    infer_instance
  have hq1 : 1 ≤ Fintype.card 𝔽 := by
    have h := Fintype.one_lt_card (α := 𝔽); omega
  have hσ_poly : ∀ Q : MvPolynomial (Fin (S.h + 1)) M,
      σ (gaussPoly M (S.h + 1) Q) =
        gaussPoly M (S.h + 1) (MvPolynomial.map (iterateFrobenius M p s) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
        rw [MvPolynomial.map_C]
        change σ (gaussC M (S.h + 1) a) =
          gaussC M (S.h + 1) (iterateFrobenius M p s a)
        rw [hσC, iterateFrobenius_def, hqcard']
    | add Q1 Q2 h1 h2 =>
        calc σ (gaussPoly M (S.h + 1) (Q1 + Q2))
            = σ (gaussPoly M (S.h + 1) Q1 + gaussPoly M (S.h + 1) Q2) :=
                congrArg σ ((gaussPoly M (S.h + 1)).map_add' Q1 Q2)
          _ = σ (gaussPoly M (S.h + 1) Q1) + σ (gaussPoly M (S.h + 1) Q2) :=
                σ.map_add' _ _
          _ = gaussPoly M (S.h + 1) (MvPolynomial.map (iterateFrobenius M p s) Q1) +
                gaussPoly M (S.h + 1) (MvPolynomial.map (iterateFrobenius M p s) Q2) := by
                rw [h1, h2]
          _ = gaussPoly M (S.h + 1)
                (MvPolynomial.map (iterateFrobenius M p s) Q1 +
                  MvPolynomial.map (iterateFrobenius M p s) Q2) :=
                ((gaussPoly M (S.h + 1)).map_add' _ _).symm
          _ = gaussPoly M (S.h + 1)
                (MvPolynomial.map (iterateFrobenius M p s) (Q1 + Q2)) :=
                congrArg (gaussPoly M (S.h + 1))
                  ((MvPolynomial.map (iterateFrobenius M p s)).map_add' Q1 Q2).symm
    | mul_X Q i hQ =>
        have hX : σ (gaussPoly M (S.h + 1) (MvPolynomial.X i)) =
            gaussPoly M (S.h + 1)
              (MvPolynomial.map (iterateFrobenius M p s) (MvPolynomial.X i)) := by
          rw [MvPolynomial.map_X]
          change σ (gaussVar M (S.h + 1) i) = gaussVar M (S.h + 1) i
          exact hσvar i
        calc σ (gaussPoly M (S.h + 1) (Q * MvPolynomial.X i))
            = σ (gaussPoly M (S.h + 1) Q *
                gaussPoly M (S.h + 1) (MvPolynomial.X i)) :=
                congrArg σ ((gaussPoly M (S.h + 1)).map_mul' Q (MvPolynomial.X i))
          _ = σ (gaussPoly M (S.h + 1) Q) *
                σ (gaussPoly M (S.h + 1) (MvPolynomial.X i)) :=
                σ.map_mul' _ _
          _ = gaussPoly M (S.h + 1) (MvPolynomial.map (iterateFrobenius M p s) Q) *
                gaussPoly M (S.h + 1)
                  (MvPolynomial.map (iterateFrobenius M p s) (MvPolynomial.X i)) := by
                rw [hQ, hX]
          _ = gaussPoly M (S.h + 1)
                (MvPolynomial.map (iterateFrobenius M p s) Q *
                  MvPolynomial.map (iterateFrobenius M p s) (MvPolynomial.X i)) :=
                ((gaussPoly M (S.h + 1)).map_mul' _ _).symm
          _ = gaussPoly M (S.h + 1)
                (MvPolynomial.map (iterateFrobenius M p s) (Q * MvPolynomial.X i)) :=
                congrArg (gaussPoly M (S.h + 1))
                  ((MvPolynomial.map (iterateFrobenius M p s)).map_mul' Q
                    (MvPolynomial.X i)).symm
  have hσ_norm_q : ∀ y : GaussCompletion M (S.h + 1),
      ‖σ y‖ = ‖y‖ ^ (p ^ s) := by
    intro y; rw [hσnorm y, ← hqcard']
  have hκfrob := l6_kappa_coeffFrob_eq_sigma (S.h) p s σ hσ_poly hσ_norm_q
    κ hκC hκt hκnorm
  filter_upwards [hvert, hAbound, hstab, H'.V_loci.sub] with ℓ hvertℓ hAboundℓ hstabℓ hsubℓ
  intro x hxV hmark hball htiny
  let Jℓ : ℕ := J ℓ
  obtain ⟨kJ, hkJ⟩ := hvertℓ.powJ
  have hJp : Jℓ = p ^ kJ := by
    dsimp only [Jℓ]
    rw [hkJ, hringchar]
  have hJpos : 0 < Jℓ := by
    rw [hJp]
    exact pow_pos hp.pos kJ
  have hc1 : (1 : GaussCompletion M (S.h + 1)) = gaussC M (S.h + 1) 1 := by
    rw [map_one]
  have hxmem : x ∈ S.fibreBall Gf amb η ρ₀ := ⟨hmark, hball⟩
  have h1x : ∀ k, IsDisc 1 (Gx x k) := fun k =>
    (isDisc_mono zero_lt_one (le_of_lt hb) (hdisc x hxmem k)).1
  have hgxK : ∀ k, l6_gxK κ (Gx x k) = κ ⟨Gx x k, h1x k⟩ := by
    intro k
    dsimp only [l6_gxK]
    rw [dif_pos (h1x k)]
  let gx : Fin S.D → GaussCompletion M (S.h + 1) := fun k => l6_gxK κ (Gx x k)
  let Y : Fin S.D → GaussCompletion M (S.h + 1) := fun k => gx k ^ Jℓ
  have hσ_gx : ∀ i : Fin S.D,
      σ (gx i) = ∑ k : Fin S.D, l6_Ab S x i k * gx k + l6_bvec S x i := by
    intro i
    have hκfrob_i : σ (gx i) =
        κ ⟨coeffFrob p s (Gx x i), isDisc_coeffFrob p s le_rfl (h1x i)⟩ := by
      rw [show gx i = κ ⟨Gx x i, h1x i⟩ from hgxK i]
      exact hκfrob ⟨Gx x i, h1x i⟩
    have hFrob_i : coeffFrob p s (Gx x i) =
        coeffPow (Fintype.card 𝔽) (Gx x i) :=
      (l6_coeffPow_eq_coeffFrob (M := M) (p := p) (k := s)
        (B := Fintype.card 𝔽) hqcard' (Gx x i)).symm
    have hDisc_i : IsDisc 1 (coeffPow (Fintype.card 𝔽) (Gx x i)) := by
      rw [← hFrob_i]
      exact isDisc_coeffFrob p s le_rfl (h1x i)
    have hdiff := hDiff x hxmem (hsubℓ hxV) i
    have hsubeq : (⟨coeffPow (Fintype.card 𝔽) (Gx x i), hDisc_i⟩ :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
      (∑ k : Fin S.D,
        (⟨((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M),
            l6_isDisc_poly (S.atPt x (S.A i k)) zero_lt_one⟩ :
          ↥(PowerSeries.IsRestricted.subring (R := M) 1)) *
        ⟨Gx x k, h1x k⟩) +
        ⟨((S.atPt x (S.b i) : Polynomial M) : PowerSeries M),
          l6_isDisc_poly (S.atPt x (S.b i)) zero_lt_one⟩ := by
      apply Subtype.ext
      simpa using hdiff
    have hκA : ∀ k : Fin S.D,
        κ ⟨((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M),
            l6_isDisc_poly (S.atPt x (S.A i k)) zero_lt_one⟩ = l6_Ab S x i k := by
      intro k
      rw [l6_kappa_poly_atPt S x κ hκC hκt]
      rfl
    have hκB : κ ⟨((S.atPt x (S.b i) : Polynomial M) : PowerSeries M),
          l6_isDisc_poly (S.atPt x (S.b i)) zero_lt_one⟩ = l6_bvec S x i := by
      rw [l6_kappa_poly_atPt S x κ hκC hκt]
      rfl
    have hκeq : κ ⟨coeffPow (Fintype.card 𝔽) (Gx x i), hDisc_i⟩ =
        ∑ k : Fin S.D, l6_Ab S x i k * gx k + l6_bvec S x i := by
      calc κ ⟨coeffPow (Fintype.card 𝔽) (Gx x i), hDisc_i⟩
          = κ ((∑ k : Fin S.D,
              (⟨((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M),
                  l6_isDisc_poly (S.atPt x (S.A i k)) zero_lt_one⟩ :
                ↥(PowerSeries.IsRestricted.subring (R := M) 1)) *
              ⟨Gx x k, h1x k⟩) +
              ⟨((S.atPt x (S.b i) : Polynomial M) : PowerSeries M),
                l6_isDisc_poly (S.atPt x (S.b i)) zero_lt_one⟩) :=
              congrArg κ hsubeq
        _ = κ (∑ k : Fin S.D,
              (⟨((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M),
                  l6_isDisc_poly (S.atPt x (S.A i k)) zero_lt_one⟩ :
                ↥(PowerSeries.IsRestricted.subring (R := M) 1)) *
              ⟨Gx x k, h1x k⟩) +
              κ ⟨((S.atPt x (S.b i) : Polynomial M) : PowerSeries M),
                l6_isDisc_poly (S.atPt x (S.b i)) zero_lt_one⟩ := κ.map_add' _ _
        _ = (∑ k : Fin S.D, κ ((⟨((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M),
                  l6_isDisc_poly (S.atPt x (S.A i k)) zero_lt_one⟩ :
                ↥(PowerSeries.IsRestricted.subring (R := M) 1)) *
              ⟨Gx x k, h1x k⟩)) +
              κ ⟨((S.atPt x (S.b i) : Polynomial M) : PowerSeries M),
                l6_isDisc_poly (S.atPt x (S.b i)) zero_lt_one⟩ :=
              congrArg (fun z => z + κ ⟨((S.atPt x (S.b i) : Polynomial M) :
                PowerSeries M), l6_isDisc_poly (S.atPt x (S.b i)) zero_lt_one⟩)
                (l6_map_sum_ringHom κ _ _)
        _ = (∑ k : Fin S.D, l6_Ab S x i k * gx k) + l6_bvec S x i := by
              rw [hκB]
              congr 1
              refine Finset.sum_congr rfl (fun k _ => ?_)
              calc κ ((⟨((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M),
                    l6_isDisc_poly (S.atPt x (S.A i k)) zero_lt_one⟩ :
                  ↥(PowerSeries.IsRestricted.subring (R := M) 1)) *
                  ⟨Gx x k, h1x k⟩)
                  = κ ⟨((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M),
                      l6_isDisc_poly (S.atPt x (S.A i k)) zero_lt_one⟩ *
                      κ ⟨Gx x k, h1x k⟩ := κ.map_mul' _ _
                _ = l6_Ab S x i k * gx k := by rw [hκA k, ← hgxK k]
    have hsub_coeff : (⟨coeffFrob p s (Gx x i),
        isDisc_coeffFrob p s le_rfl (h1x i)⟩ :
        ↥(PowerSeries.IsRestricted.subring (R := M) 1)) =
        ⟨coeffPow (Fintype.card 𝔽) (Gx x i), hDisc_i⟩ := by
      apply Subtype.ext
      exact hFrob_i
    rw [hκfrob_i, hsub_coeff]
    exact hκeq
  have hσY : ∀ i : Fin S.D,
      (∑ k : Fin S.D, (l6_Ab S x i k) ^ Jℓ * Y k) + (l6_bvec S x i) ^ Jℓ =
        σ (Y i) := by
    intro i
    have hpow1 : (∑ k : Fin S.D, (l6_Ab S x i k) * gx k + l6_bvec S x i) ^ Jℓ =
        (∑ k : Fin S.D, (l6_Ab S x i k) ^ Jℓ * Y k) + (l6_bvec S x i) ^ Jℓ := by
      rw [hJp, l6_gauss_add_pow_char (k := kJ), l6_gauss_sum_pow_char (k := kJ)]
      simp only [mul_pow, Y, hJp]
    calc (∑ k : Fin S.D, (l6_Ab S x i k) ^ Jℓ * Y k) + (l6_bvec S x i) ^ Jℓ
        = (∑ k : Fin S.D, (l6_Ab S x i k) * gx k + l6_bvec S x i) ^ Jℓ := hpow1.symm
      _ = (σ (gx i)) ^ Jℓ := by rw [← hσ_gx i]
      _ = σ (gx i ^ Jℓ) := by rw [map_pow]
      _ = σ (Y i) := rfl
  obtain ⟨Ainv0, hAinvA0, hAinvnorm0, hbnorm0⟩ := hAboundℓ x hxV hmark hball htiny
  have hb_norm : ∀ i : Fin S.D, ‖l6_bvec S x i‖ ≤ CA := by
    intro i
    have h := hbnorm0 i
    simpa [l6_bvec, norm_gaussPoly] using h
  have hmap_norm : ∀ Q' : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)),
      Q' ≠ 0 →
      gaussNormMv (MvPolynomial.map σ Q') =
        (gaussNormMv Q') ^ Fintype.card 𝔽 := by
    intro Q' hQ'ne
    have hsupp_ne : Q'.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ'ne
    have hupper_nn : (MvPolynomial.map σ Q').support.sup
        (fun μ => ‖(MvPolynomial.map σ Q').coeff μ‖₊) ≤
        ⟨(gaussNormMv Q') ^ Fintype.card 𝔽,
          pow_nonneg (gaussNormMv_nonneg Q') _⟩ := by
      refine Finset.sup_le_iff.mpr ?_
      intro μ hμ
      rw [MvPolynomial.support_map_of_injective _ hσbij.1] at hμ
      rw [MvPolynomial.coeff_map]
      have hle : ‖Q'.coeff μ‖ ≤ gaussNormMv Q' := norm_coeff_le_gaussNormMv Q' μ
      have hpow : ‖σ (Q'.coeff μ)‖ ≤ (gaussNormMv Q') ^ Fintype.card 𝔽 := by
        rw [hσnorm]
        exact pow_le_pow_left₀ (norm_nonneg _) hle _
      exact_mod_cast hpow
    have hupper : gaussNormMv (MvPolynomial.map σ Q') ≤
        (gaussNormMv Q') ^ Fintype.card 𝔽 := by
      rw [gaussNormMv]
      exact_mod_cast hupper_nn
    obtain ⟨μ0, hμ0, hμ0eq⟩ := Finset.exists_mem_eq_sup' hsupp_ne
      (fun μ => ‖Q'.coeff μ‖₊)
    have hnorm_eq : ‖Q'.coeff μ0‖ = gaussNormMv Q' := by
      have hcast : gaussNormMv Q' = (‖Q'.coeff μ0‖₊ : NNReal) := by
        rw [gaussNormMv, ← Finset.sup'_eq_sup hsupp_ne, hμ0eq]
      rw [hcast]
      simp
    have hmem0 : μ0 ∈ (MvPolynomial.map σ Q').support := by
      rw [MvPolynomial.support_map_of_injective _ hσbij.1]
      exact hμ0
    have hlower : (gaussNormMv Q') ^ Fintype.card 𝔽 ≤
        gaussNormMv (MvPolynomial.map σ Q') := by
      have hc := norm_coeff_le_gaussNormMv (MvPolynomial.map σ Q') μ0
      rw [MvPolynomial.coeff_map] at hc
      rw [hσnorm, hnorm_eq] at hc
      exact hc
    exact le_antisymm hupper hlower
  have hQdeg_mem : ∀ Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)),
      Q ∈ l6_relSpan S x (n ℓ) (P ℓ) →
      ∀ ν ∈ Q.support, ∑ k : Fin S.D, ν k ≤ Hd ℓ := by
    intro Q hQmem
    exact l6_relSpan_le_zdeg S x (n ℓ) (P ℓ) hvertℓ.degZ hQmem
  have hCA0 : 0 ≤ CA := le_trans zero_le_one hCA
  have hR1 : 1 ≤ CA ^ (2 * Jℓ) := one_le_pow₀ hCA
  have hMbound : ∀ (Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1))),
      (∀ i k, ‖Ainv i k‖ ≤ CA) →
      ∀ i k, ‖(Ainv i k) ^ Jℓ‖ ≤ CA ^ (2 * Jℓ) := by
    intro Ainv hAinvnorm i k
    rw [norm_pow]
    calc ‖Ainv i k‖ ^ Jℓ ≤ CA ^ Jℓ :=
          pow_le_pow_left₀ (norm_nonneg _) (hAinvnorm i k) _
      _ ≤ CA ^ (2 * Jℓ) := pow_le_pow_right₀ hCA (by omega)
  have hCbound : ∀ (Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1))),
      (∀ i k, ‖Ainv i k‖ ≤ CA) →
      ∀ i, ‖-∑ l : Fin S.D, (Ainv i l) ^ Jℓ * (l6_bvec S x l) ^ Jℓ‖ ≤
        CA ^ (2 * Jℓ) := by
    intro Ainv hAinvnorm i
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hCA0 _) ?_
    intro l _
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖Ainv i l‖ ^ Jℓ * ‖l6_bvec S x l‖ ^ Jℓ
        ≤ CA ^ Jℓ * CA ^ Jℓ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hAinvnorm i l) _)
            (pow_le_pow_left₀ (norm_nonneg _) (hb_norm l) _)
            (pow_nonneg (norm_nonneg _) _) (pow_nonneg hCA0 _)
      _ = CA ^ (2 * Jℓ) := by
          rw [← pow_add]
          congr 1
          omega
  have hαbound : l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
      CA ^ (2 * J ℓ * Hd ℓ) * (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 := by
    have hαnonneg : 0 ≤ l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) :=
      l6_alpha_nonneg S κ Gx x (J ℓ) (n ℓ) (P ℓ)
    have hrhs_nonneg : 0 ≤ CA ^ (2 * J ℓ * Hd ℓ) *
        (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 :=
      mul_nonneg (pow_nonneg hCA0 _) (pow_nonneg hαnonneg _)
    dsimp only [l6_alpha]
    refine Real.iSup_le (fun Q => ?_) hrhs_nonneg
    obtain ⟨Q', hQ'mem, hQeq⟩ := hstabℓ x hxV hmark hball htiny Q.1 Q.2.1
    have hQ'ne : Q' ≠ 0 := by
      intro h0
      apply Q.2.2
      rw [hQeq, h0, map_zero]
      simp [l6_affineSubst]
    have hQ'deg := hQdeg_mem Q' hQ'mem
    have hQdeg := hQdeg_mem Q.1 Q.2.1
    -- eval relation
    have hevalQ : MvPolynomial.eval Y Q.1 = σ (MvPolynomial.eval Y Q') := by
      rw [hQeq]
      calc MvPolynomial.eval Y
            (l6_affineSubst S (fun i k : Fin S.D => (l6_Ab S x i k) ^ Jℓ)
              (fun i : Fin S.D => (l6_bvec S x i) ^ Jℓ)
              (MvPolynomial.map σ Q'))
          = MvPolynomial.eval
              (fun i : Fin S.D => (∑ k : Fin S.D, (l6_Ab S x i k) ^ Jℓ * Y k) +
                (l6_bvec S x i) ^ Jℓ) (MvPolynomial.map σ Q') :=
              l6_affineSubst_eval (S := S)
                (Mmat := fun i k : Fin S.D => (l6_Ab S x i k) ^ Jℓ)
                (c := fun i : Fin S.D => (l6_bvec S x i) ^ Jℓ)
                (Q := MvPolynomial.map σ Q') (y := Y)
        _ = MvPolynomial.eval (fun i : Fin S.D => σ (Y i))
              (MvPolynomial.map σ Q') := by
              rw [show (fun i : Fin S.D => (∑ k : Fin S.D,
                  (l6_Ab S x i k) ^ Jℓ * Y k) + (l6_bvec S x i) ^ Jℓ) =
                  fun i => σ (Y i) from funext hσY]
        _ = σ (MvPolynomial.eval Y Q') :=
              (MvPolynomial.map_eval (q := σ) (g := Y) (p := Q')).symm
    have hnormQ : ‖MvPolynomial.eval Y Q.1‖ =
        ‖MvPolynomial.eval Y Q'‖ ^ Fintype.card 𝔽 := by
      rw [hevalQ, hσnorm]
    -- bound eval Y Q' by alpha
    have hbdd := l6_alpha_bddAbove S κ Gx x (J ℓ) (Hd ℓ) (n ℓ) (P ℓ) hvertℓ.degZ
    have hratio : ‖MvPolynomial.eval Y Q'‖ / max 1 (gaussNormMv Q') ≤
        l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) := by
      dsimp only [l6_alpha]
      exact le_ciSup hbdd ⟨Q', hQ'mem, hQ'ne⟩
    have hdenpos' : 0 < max 1 (gaussNormMv Q') := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have heval_le : ‖MvPolynomial.eval Y Q'‖ ≤
        l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) * max 1 (gaussNormMv Q') :=
      (div_le_iff₀ hdenpos').mp hratio
    -- inverse substitution and norm bound
    obtain ⟨Ainv, hAinvA, hAinvnorm, _⟩ := hAboundℓ x hxV hmark hball htiny
    have hinv_poly : l6_affineSubst S (fun i j : Fin S.D => (Ainv i j) ^ Jℓ)
          (fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ Jℓ * (l6_bvec S x l) ^ Jℓ) Q.1 =
        MvPolynomial.map σ Q' := by
      have hinv := l6_affineSubst_inverse (S := S) (A := l6_Ab S x) (Ainv := Ainv)
        (b := l6_bvec S x) (p := p) (k := kJ) (J := Jℓ) hAinvA hJp
        (Q := MvPolynomial.map σ Q')
      calc l6_affineSubst S (fun i j : Fin S.D => (Ainv i j) ^ Jℓ)
            (fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ Jℓ * (l6_bvec S x l) ^ Jℓ) Q.1
          = l6_affineSubst S (fun i j : Fin S.D => (Ainv i j) ^ Jℓ)
              (fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ Jℓ * (l6_bvec S x l) ^ Jℓ)
              (l6_affineSubst S (fun i j : Fin S.D => (l6_Ab S x i j) ^ Jℓ)
                (fun i : Fin S.D => (l6_bvec S x i) ^ Jℓ)
                (MvPolynomial.map σ Q')) := by rw [hQeq]
        _ = MvPolynomial.map σ Q' := hinv
    have hnorm_map : gaussNormMv (MvPolynomial.map σ Q') ≤
        CA ^ (2 * Jℓ * Hd ℓ) * gaussNormMv Q.1 := by
      rw [← hinv_poly]
      have h := l6_affineSubst_norm_le (S := S)
        (Mmat := fun i j : Fin S.D => (Ainv i j) ^ Jℓ)
        (c := fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ Jℓ * (l6_bvec S x l) ^ Jℓ)
        (Q := Q.1) hQdeg hR1 (hMbound Ainv hAinvnorm) (hCbound Ainv hAinvnorm)
      calc gaussNormMv (l6_affineSubst S (fun i j : Fin S.D => (Ainv i j) ^ Jℓ)
              (fun i : Fin S.D => -∑ l : Fin S.D, (Ainv i l) ^ Jℓ * (l6_bvec S x l) ^ Jℓ) Q.1)
          ≤ (CA ^ (2 * Jℓ)) ^ Hd ℓ * gaussNormMv Q.1 := h
        _ = CA ^ (2 * Jℓ * Hd ℓ) * gaussNormMv Q.1 := by
            rw [← pow_mul]
    have hmap_norm' : gaussNormMv (MvPolynomial.map σ Q') =
        (gaussNormMv Q') ^ Fintype.card 𝔽 := hmap_norm Q' hQ'ne
    have hCge1 : 1 ≤ CA ^ (2 * J ℓ * Hd ℓ) := one_le_pow₀ hCA
    have hmaxnorm_le : max 1 (gaussNormMv (MvPolynomial.map σ Q')) ≤
        CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) := by
      by_cases hsmall : gaussNormMv Q.1 ≤ 1
      · have hmap_le : gaussNormMv (MvPolynomial.map σ Q') ≤ CA ^ (2 * Jℓ * Hd ℓ) := by
          calc gaussNormMv (MvPolynomial.map σ Q')
              ≤ CA ^ (2 * Jℓ * Hd ℓ) * gaussNormMv Q.1 := hnorm_map
            _ ≤ CA ^ (2 * Jℓ * Hd ℓ) * 1 :=
                mul_le_mul_of_nonneg_left hsmall (pow_nonneg hCA0 _)
            _ = CA ^ (2 * Jℓ * Hd ℓ) := mul_one _
        have h1le : 1 ≤ CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) := by
          have hmax := le_max_left (1 : ℝ) (gaussNormMv Q.1)
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) :=
                mul_le_mul hCge1 hmax zero_le_one (pow_nonneg hCA0 _)
        refine max_le ?_ ?_
        · exact le_trans hCge1 (le_mul_of_one_le_right (pow_nonneg hCA0 _) (le_max_left _ _))
        · calc gaussNormMv (MvPolynomial.map σ Q')
              ≤ CA ^ (2 * Jℓ * Hd ℓ) := hmap_le
            _ = CA ^ (2 * Jℓ * Hd ℓ) * 1 := (mul_one _).symm
            _ ≤ CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hCA0 _)
      · push_neg at hsmall
        have h1le : 1 ≤ CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) := by
          calc (1 : ℝ) ≤ CA ^ (2 * Jℓ * Hd ℓ) := hCge1
            _ = CA ^ (2 * Jℓ * Hd ℓ) * 1 := (mul_one _).symm
            _ ≤ CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hCA0 _)
        have hmap_le : gaussNormMv (MvPolynomial.map σ Q') ≤
            CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) := by
          calc gaussNormMv (MvPolynomial.map σ Q')
              ≤ CA ^ (2 * Jℓ * Hd ℓ) * gaussNormMv Q.1 := hnorm_map
            _ ≤ CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hCA0 _)
        exact max_le h1le hmap_le
    have hmaxQ'_pow : (max 1 (gaussNormMv Q')) ^ Fintype.card 𝔽 ≤
        CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1) := by
      have hpowmax : (max 1 (gaussNormMv Q')) ^ Fintype.card 𝔽 =
          max 1 ((gaussNormMv Q') ^ Fintype.card 𝔽) := by
        rcases le_total (1 : ℝ) (gaussNormMv Q') with h | h
        · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
        · rw [max_eq_left h, max_eq_left (pow_le_one₀ (gaussNormMv_nonneg Q') h), one_pow]
      rw [hpowmax, ← hmap_norm']
      exact hmaxnorm_le
    have hnum_le : ‖MvPolynomial.eval Y Q.1‖ ≤
        (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 *
          (max 1 (gaussNormMv Q')) ^ Fintype.card 𝔽 := by
      rw [hnormQ]
      calc ‖MvPolynomial.eval Y Q'‖ ^ Fintype.card 𝔽
          ≤ (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) * max 1 (gaussNormMv Q')) ^
              Fintype.card 𝔽 :=
              pow_le_pow_left₀ (norm_nonneg _) heval_le _
        _ = (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 *
              (max 1 (gaussNormMv Q')) ^ Fintype.card 𝔽 := by rw [mul_pow]
    have hdenpos : 0 < max 1 (gaussNormMv Q.1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [div_le_iff₀ hdenpos]
    calc ‖MvPolynomial.eval Y Q.1‖
        ≤ (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 *
            (max 1 (gaussNormMv Q')) ^ Fintype.card 𝔽 := hnum_le
      _ ≤ (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 *
            (CA ^ (2 * Jℓ * Hd ℓ) * max 1 (gaussNormMv Q.1)) :=
            mul_le_mul_of_nonneg_left hmaxQ'_pow (pow_nonneg hαnonneg _)
      _ = (CA ^ (2 * J ℓ * Hd ℓ) *
            (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽) *
            max 1 (gaussNormMv Q.1) := by ring
  exact hαbound


/-- L6 helper C: contraction for the σ-semilinear operator on the span of the vertical
relations on the small fibre ball; returns the L2 bound constant `CA` and the small-ball
exponent `Cr` at which the pivot minor has a moderate inverse. -/
theorem l6_contract_poly
    (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ ℓ in (𝒰 : Filter ℕ),
      IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
    (κ : ↥(PowerSeries.IsRestricted.subring (R := M) 1) →+* GaussCompletion M (S.h + 1))
    (hκC : ∀ a : M, κ ⟨PowerSeries.C a, PowerSeries.isRestricted_C (c := 1) a⟩ =
      gaussC M (S.h + 1) a)
    (hκt : κ ⟨PowerSeries.monomial 1 1,
      PowerSeries.isRestricted_monomial (c := 1) 1 1⟩ = gaussVar M (S.h + 1) 0)
    (hκnorm : ∀ f : ↥(PowerSeries.IsRestricted.subring (R := M) 1),
      ‖κ f‖ = (f : PowerSeries M).gaussNorm (fun x => ‖x‖) 1)
    (hκG : ∀ k, ∃ hk : IsDisc 1 (G k), Gk k = κ ⟨G k, hk⟩) :
    ∃ (CA : ℝ) (Cr : ℕ), 1 ≤ CA ∧
      ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
        (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ Cr))) →
        l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
          CA ^ (2 * J ℓ * Hd ℓ) * (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 := by
  classical
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt hb
  let b : ℝ := ‖Gf.θ‖
  have hb_eq : b = ‖Gf.θ‖ := rfl
  have hbpos : 0 < b := by rw [hb_eq]; exact hb0
  have hbgt : 1 < b := by rw [hb_eq]; exact hb
  have hb1' : 1 ≤ b := le_of_lt hbgt
  obtain ⟨φ, cols, hφdeg, hφdet, hφV⟩ :=
    l6_pivot_minor H' J Hd n P hJ hH hn hP hvert
  obtain ⟨hφetaC, hφeta⟩ := l6_pivot_eta_lower_bound H' φ hφdeg hφV
  obtain ⟨Cinv, hφinv_point⟩ :=
    l6_pivot_inverse_moderate H' J Hd n P hJ hH hn hP hvert
      φ hφdeg ⟨hφetaC, hφeta⟩ ρ₀ hρ₀
  let Cr : ℕ := max Cinv 1
  have hCr1 : 1 ≤ Cr := le_max_right _ _
  have hCinv_le : Cinv ≤ Cr := le_max_left _ _
  have hge2 : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), 2 ≤ ℓ := by
    apply H'.free
    rw [Nat.cofinite_eq_atTop]
    exact Filter.eventually_ge_atTop 2
  have hmono_rpow : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      ∀ x ∈ V ℓ,
        (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
        (∀ j, ‖x j - amb.ι (η j)‖ ≤ b ^ (-((ℓ : ℝ) ^ Cr))) →
        ∀ j, ‖x j - amb.ι (η j)‖ ≤ b ^ (-((ℓ : ℝ) ^ Cinv)) := by
    filter_upwards [hge2] with ℓ hℓ2
    intro x _ _ _ htiny j
    have hpowle : ℓ ^ Cinv ≤ ℓ ^ Cr :=
      Nat.pow_le_pow_right (by omega) hCinv_le
    have hleReal : ((ℓ ^ Cinv : ℕ) : ℝ) ≤ ((ℓ ^ Cr : ℕ) : ℝ) := by exact_mod_cast hpowle
    have hpowC : (ℓ : ℝ) ^ Cinv = ((ℓ ^ Cinv : ℕ) : ℝ) := by rw [Nat.cast_pow]
    have hpowCr : (ℓ : ℝ) ^ Cr = ((ℓ ^ Cr : ℕ) : ℝ) := by rw [Nat.cast_pow]
    have hexp : -((ℓ : ℝ) ^ Cr) ≤ -((ℓ : ℝ) ^ Cinv) := by
      rw [hpowC, hpowCr]; linarith
    exact (htiny j).trans (Real.rpow_le_rpow_of_exponent_le hb1' hexp)
  have hφinv_cr : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ b ^ (-((ℓ : ℝ) ^ Cr))) →
      b ^ (-((ℓ : ℝ) ^ Cr)) ≤ ‖l6_baseToK S x (φ ℓ)‖ := by
    filter_upwards [hφinv_point, hge2, hmono_rpow] with ℓ hℓ hℓ2 hmono
    intro x hxV hmark hball htiny
    have hlow := hℓ x hxV hmark hball (hmono x hxV hmark hball htiny)
    have hpowle : ℓ ^ Cinv ≤ ℓ ^ Cr :=
      Nat.pow_le_pow_right (by omega) hCinv_le
    have hleReal : ((ℓ ^ Cinv : ℕ) : ℝ) ≤ ((ℓ ^ Cr : ℕ) : ℝ) := by exact_mod_cast hpowle
    have hpowC : (ℓ : ℝ) ^ Cinv = ((ℓ ^ Cinv : ℕ) : ℝ) := by rw [Nat.cast_pow]
    have hpowCr : (ℓ : ℝ) ^ Cr = ((ℓ ^ Cr : ℕ) : ℝ) := by rw [Nat.cast_pow]
    have hexp : -((ℓ : ℝ) ^ Cr) ≤ -((ℓ : ℝ) ^ Cinv) := by
      rw [hpowC, hpowCr]; linarith
    have hmon : b ^ (-((ℓ : ℝ) ^ Cr)) ≤ b ^ (-((ℓ : ℝ) ^ Cinv)) :=
      Real.rpow_le_rpow_of_exponent_le hb1' hexp
    exact hmon.trans hlow
  obtain ⟨ρL, CL, GxL, ϖL, hρLpos, hρLle1, hϖL, hCL1, hGxLη, hGxLdisc,
    hGxLlip, hGxLdiff, hGxLInv, hGxLTate⟩ := H'.adm.L2
  let CA : ℝ := max 1 CL
  have hCA1 : 1 ≤ CA := le_max_left _ _
  have hCLleCA : CL ≤ CA := le_max_right _ _
  have hradL : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), b ^ (-((ℓ : ℝ) ^ Cr)) ≤ ρL := by
    obtain ⟨ML, hML⟩ : ∃ ML : ℕ, (1 : ℝ) / ρL ≤ b ^ ML := by
      have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hbgt
      obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp
        (htend.eventually_ge_atTop ((1 : ℝ) / ρL))
      exact ⟨k0, hk0 k0 le_rfl⟩
    have hgeML : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), max 2 ML ≤ ℓ := by
      apply H'.free
      rw [Nat.cofinite_eq_atTop]
      exact Filter.eventually_ge_atTop _
    filter_upwards [hgeML] with ℓ hℓ
    have hℓ2 : 2 ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hℓML : ML ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have hpowNat : ML ≤ ℓ ^ Cr := by
      have h1 : ℓ ^ 1 ≤ ℓ ^ Cr := Nat.pow_le_pow_right (by omega) hCr1
      have h1' : ℓ ≤ ℓ ^ Cr := by simpa using h1
      exact hℓML.trans h1'
    have hpowb : b ^ ML ≤ b ^ (ℓ ^ Cr) :=
      pow_le_pow_right₀ hb1' (by exact_mod_cast hpowNat)
    have hδeq : b ^ (-((ℓ : ℝ) ^ Cr)) = (b ^ (ℓ ^ Cr))⁻¹ := by
      rw [show (ℓ : ℝ) ^ Cr = ((ℓ ^ Cr : ℕ) : ℝ) by rw [Nat.cast_pow]]
      rw [Real.rpow_neg hbpos.le, Real.rpow_natCast]
    rw [hδeq, inv_le_iff_one_le_mul₀ (pow_pos hbpos _)]
    calc (1 : ℝ) = ρL * ((1 : ℝ) / ρL) := by field_simp [ne_of_gt hρLpos]
      _ ≤ ρL * b ^ ML := mul_le_mul_of_nonneg_left hML hρLpos.le
      _ ≤ ρL * b ^ (ℓ ^ Cr) := mul_le_mul_of_nonneg_left hpowb hρLpos.le
  have hAbound : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ b ^ (-((ℓ : ℝ) ^ Cr))) →
      ∃ Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)),
        Ainv * l6_Ab S x = 1 ∧
        (∀ i k, ‖Ainv i k‖ ≤ CA) ∧
        (∀ i, gaussNormMv (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
          (MvPolynomial.X (0 : Fin (S.h + 1))) (S.b i)) ≤ CA) := by
    filter_upwards [hradL] with ℓ hradℓ
    intro x hxV hmark hball htiny
    have hxL : x ∈ S.fibreBall Gf amb η ρL :=
      ⟨hmark, fun j => (htiny j).trans hradℓ⟩
    obtain ⟨Ainv, hAinv, hAinvle, hble⟩ := hGxLInv x hxL
    refine ⟨Ainv, ?_, fun i k => (hAinvle i k).trans hCLleCA,
      fun i => (hble i).trans hCLleCA⟩
    have hmat : l6_Ab S x = S.A.map (fun a =>
        gaussPoly M (S.h + 1) (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
          (MvPolynomial.X (0 : Fin (S.h + 1))) a)) := by
      ext i k
      rfl
    rw [hmat]
    exact hAinv
  -- choose the coefficient Frobenius sigma
  obtain ⟨p, hpcharF, ⟨npos, hnpos⟩, hp, hqcard⟩ := FiniteField.card' 𝔽
  haveI : Fact p.Prime := ⟨hp⟩
  let s : ℕ := npos
  have hqcard' : Fintype.card 𝔽 = p ^ s := by simpa [s] using hqcard
  have hinj : Function.Injective (algebraMap 𝔽 M) := RingHom.injective _
  haveI : CharP M p := charP_of_injective_algebraMap hinj p
  haveI : ExpChar M p := inferInstance
  haveI : PerfectRing M p := by
    haveI : PerfectField M := IsAlgClosed.perfectField M
    infer_instance
  obtain ⟨σ, hσ_poly, hσ_norm_p, hσ_bij⟩ := exists_gaussFrob (K := M) p (S.h + 1) s
  have hσC : ∀ a : M, σ (gaussC M (S.h + 1) a) =
      gaussC M (S.h + 1) (a ^ Fintype.card 𝔽) := by
    intro a
    change σ (gaussPoly M (S.h + 1) (MvPolynomial.C a)) =
      gaussPoly M (S.h + 1) (MvPolynomial.C (a ^ Fintype.card 𝔽))
    rw [hσ_poly, MvPolynomial.map_C]
    congr 2
    rw [iterateFrobenius_def, ← hqcard']
  have hσvar : ∀ t : Fin (S.h + 1), σ (gaussVar M (S.h + 1) t) =
      gaussVar M (S.h + 1) t := by
    intro t
    have h := hσ_poly (MvPolynomial.X t)
    simpa [gaussVar] using h
  have hσnorm : ∀ y : GaussCompletion M (S.h + 1),
      ‖σ y‖ = ‖y‖ ^ Fintype.card 𝔽 := by
    intro y
    have h := hσ_norm_p y
    rw [hqcard']
    exact h
  have hstab := l6_span_stable H' J Hd n P hJ hH hn hP hvert Gx hGη ρ₀ C₀ hρ₀
    hdisc hLip hDiff φ cols hφdet Cr hCr1 hφinv_cr σ hσC hσvar hσnorm hσ_bij
  refine ⟨CA, Cr, hCA1, ?_⟩
  have hsigma := l6_sigma_subst_bound H' J Hd n P hJ hH hn hP hvert Gx hGη
    ρ₀ C₀ hρ₀ hdisc hLip hDiff κ hκC hκt hκnorm hκG CA hCA1 Cr σ hσC hσvar
    hσnorm hσ_bij hAbound hstab
  filter_upwards [hsigma] with ℓ hℓ
  exact hℓ

/-- L6 (`lem:contract`). For vertical data and any analytic family `Gx` as in (L2) (its image
`Gxk x` in `𝒦` through the embedding of `LiftChainHyp.Gk_spec`), there is `C₂` such that
eventually, for `x ∈ V ℓ` with `δ(x) = δ₀` and `‖x - η‖ ≤ q^{-ℓ^{C₂}}`, the identities
`P_j(x, t, z, G_x^{[J]}) = 0` hold in `𝒦`. -/
theorem contract (H' : LiftChainHyp S Gf amb η G 𝒰 Gk V W) {μ : ℕ} (J Hd n : ℕ → ℕ)
    (P : ∀ ℓ, Fin (n ℓ) → MvPolynomial (Fin S.NN) 𝔽)
    (hJ : PolyBounded 𝒰 J) (hH : PolyBounded 𝒰 Hd) (hn : PolyBounded 𝒰 n)
    (hP : PolyBounded 𝒰 (fun ℓ => (Finset.univ.sup fun j => (P ℓ j).totalDegree)))
    (hvert : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), IsVerticalData S (V ℓ) (W ℓ) μ (J ℓ) (Hd ℓ) (n ℓ) (P ℓ))
    (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (hGη : Gx (fun j => amb.ι (η j)) = G)
    (ρ₀ C₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hdisc : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i))
    (hLip : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖)
    (hDiff : ∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M))
 :
    ∃ C₂ : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), ∀ x ∈ V ℓ,
      (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) →
      (∀ j, ‖x j - amb.ι (η j)‖ ≤ ‖Gf.θ‖ ^ (-((ℓ : ℝ) ^ C₂))) →
      ∀ (N : ℕ) (j : Fin (n ℓ)) (θN : M), θN ^ (Fintype.card 𝔽 ^ N) = amb.ι Gf.θ →
        aeval (Fin.append (Fin.append (fun i => x i ^ (Fintype.card 𝔽 ^ N))
            (fun k => amb.ι (Gf.marking k)))
          (fun k => psEval (Gx x k) θN ^ (Fintype.card 𝔽 ^ N))) (S.powY (J ℓ) (P ℓ j)) = 0 := by
  classical
  have hev_ge : ∀ D : ℕ, ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), D ≤ ℓ := by
    intro D
    apply H'.free
    simpa [Nat.cofinite_eq_atTop] using Filter.eventually_ge_atTop D
  have hb : 1 < ‖Gf.θ‖ := Gf.one_lt_norm_theta
  have hb0 : 0 < ‖Gf.θ‖ := lt_trans zero_lt_one hb
  have hb1 : 1 ≤ ‖Gf.θ‖ := le_of_lt hb
  let b : ℝ := ‖Gf.θ‖
  have hb_eq : b = ‖Gf.θ‖ := rfl
  obtain ⟨κ, hκC, hκt, hκnorm, hκG⟩ := H'.Gk_spec
  let C1 : ℝ := max 1 C₀
  have hC1 : 1 ≤ C1 := le_max_left _ _
  have hC0le : C₀ ≤ C1 := le_max_right _ _
  have hC1pos : 0 < C1 := lt_of_lt_of_le zero_lt_one hC1
  have hmpos : 0 < S.m := by have := S.hm; omega
  have hsup_nonneg : ∀ x x' : Fin S.m → M, 0 ≤ ⨆ j, ‖x j - x' j‖ := by
    intro x x'
    exact Real.iSup_nonneg (fun j => norm_nonneg _)
  have hLip1 : ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C1 * ⨆ j, ‖x j - x' j‖ := by
    intro x hx x' hx' i
    exact (hLip x hx x' hx' i).trans
      (mul_le_mul_of_nonneg_right hC0le (hsup_nonneg x x'))
  obtain ⟨ε, K, hεneg, hKmod, hsmall⟩ :=
    l6_alpha_small H' J Hd n P hJ hH hn hP hvert Gx hGη ρ₀ C1 hρ₀ hdisc hLip1 hDiff
      κ hκC hκt hκnorm hκG
  obtain ⟨CA, Cr, hCA1, hcontr⟩ :=
    l6_contract_poly H' J Hd n P hJ hH hn hP hvert Gx hGη ρ₀ C1 hρ₀
      hdisc hLip1 hDiff κ hκC hκt hκnorm hκG
  let Cmax : ℝ := max C1 CA
  have hCmax1 : 1 ≤ Cmax := le_trans hC1 (le_max_left _ _)
  have hCmaxpos : 0 < Cmax := lt_of_lt_of_le zero_lt_one hCmax1
  have hC1leCmax : C1 ≤ Cmax := le_max_left _ _
  have hCAleCmax : CA ≤ Cmax := le_max_right _ _
  have hspec := l6_specialize H' J Hd n P hvert Gx hGη ρ₀ C1 hρ₀ hdisc hLip1 hDiff
    κ hκC hκt hκnorm hκG
  obtain ⟨CJ, hJb⟩ := hJ
  obtain ⟨CH, hHb⟩ := hH
  obtain ⟨CK, hCK⟩ := hKmod
  have hJprod : PolyBounded 𝒰 (fun ℓ => J ℓ * Hd ℓ) := by
    refine ⟨CJ + CH, ?_⟩
    filter_upwards [hJb, hHb] with ℓ hJℓ hHℓ
    rw [pow_add]
    exact Nat.mul_le_mul hJℓ hHℓ
  obtain ⟨CJH, hCJH⟩ := hJprod
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, max 3 Cmax ≤ b ^ M0 := by
    have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hb
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp
      (htend.eventually_ge_atTop (max 3 Cmax))
    exact ⟨k0, hk0 k0 le_rfl⟩
  have hM0b : Cmax ≤ b ^ M0 := le_trans (le_max_right _ _) hM0
  have hM0three : (3 : ℝ) ≤ b ^ M0 := le_trans (le_max_left _ _) hM0
  have hM0two : (2 : ℝ) ≤ b ^ M0 := by linarith
  let C4 : ℕ := CJH + 2
  have hM0N_bound : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), M0 * (2 * J ℓ * Hd ℓ) ≤ ℓ ^ C4 := by
    filter_upwards [hCJH, hev_ge 2, hev_ge M0] with ℓ hPℓ hℓ2 hℓM0
    have hN : 2 * (J ℓ * Hd ℓ) ≤ ℓ ^ (CJH + 1) := by
      calc 2 * (J ℓ * Hd ℓ) ≤ ℓ * ℓ ^ CJH := Nat.mul_le_mul hℓ2 hPℓ
        _ = ℓ ^ (CJH + 1) := by rw [pow_succ']
    have hN' : 2 * J ℓ * Hd ℓ = 2 * (J ℓ * Hd ℓ) := by ring
    rw [hN']
    calc M0 * (2 * (J ℓ * Hd ℓ)) ≤ ℓ * ℓ ^ (CJH + 1) :=
          Nat.mul_le_mul hℓM0 hN
      _ = ℓ ^ (CJH + 2) := by rw [pow_succ']; ring
  let Qc : ℕ := Fintype.card 𝔽
  have hQ2 : 2 ≤ Qc := Fintype.one_lt_card
  have hQ1posR : (0 : ℝ) < (Qc : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Qc : ℝ) := by exact_mod_cast hQ2
    linarith
  have hthresh : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      b ^ (-((ℓ : ℝ) ^ C4)) ≤ (Cmax ^ (2 * J ℓ * Hd ℓ)) ^
        (-((1 : ℝ) / ((Qc : ℝ) - 1))) := by
    filter_upwards [hM0N_bound] with ℓ hM0N
    let Nℓ : ℕ := 2 * J ℓ * Hd ℓ
    have hNnonneg : (0 : ℝ) ≤ (Nℓ : ℝ) := by positivity
    have hAnonneg : 0 ≤ (Nℓ : ℝ) / ((Qc : ℝ) - 1) := div_nonneg hNnonneg hQ1posR.le
    have hval_eq : (Cmax ^ Nℓ) ^ (-((1 : ℝ) / ((Qc : ℝ) - 1))) =
        Cmax ^ (-((Nℓ : ℝ) / ((Qc : ℝ) - 1))) := by
      rw [show Cmax ^ Nℓ = Cmax ^ (Nℓ : ℝ) from (Real.rpow_natCast Cmax Nℓ).symm]
      rw [← Real.rpow_mul hCmaxpos.le]
      congr 1
      ring
    rw [hval_eq]
    have hM0A : (M0 : ℝ) * ((Nℓ : ℝ) / ((Qc : ℝ) - 1)) ≤ (ℓ : ℝ) ^ C4 := by
      have hratio : (Nℓ : ℝ) / ((Qc : ℝ) - 1) ≤ (Nℓ : ℝ) := by
        rw [div_le_iff₀ hQ1posR]
        have hQ2R : (2 : ℝ) ≤ (Qc : ℝ) := by exact_mod_cast hQ2
        have hQ1 : (1 : ℝ) ≤ (Qc : ℝ) - 1 := by linarith
        simpa using mul_le_mul_of_nonneg_left hQ1 hNnonneg
      have h1 : (M0 : ℝ) * ((Nℓ : ℝ) / ((Qc : ℝ) - 1)) ≤ (M0 : ℝ) * (Nℓ : ℝ) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h2 : (M0 : ℝ) * (Nℓ : ℝ) ≤ ((M0 * Nℓ : ℕ) : ℝ) := by
        have h2eq : ((M0 * Nℓ : ℕ) : ℝ) = (M0 : ℝ) * (Nℓ : ℝ) := by push_cast; ring
        exact le_of_eq h2eq.symm
      have h3 : ((M0 * Nℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ C4 := by
        have hcast : (ℓ : ℝ) ^ C4 = ((ℓ ^ C4 : ℕ) : ℝ) := by rw [Nat.cast_pow]
        rw [hcast]
        exact_mod_cast (by simpa [Nℓ] using hM0N)
      exact h1.trans (h2.trans h3)
    have hub : (b ^ M0) ^ (-((Nℓ : ℝ) / ((Qc : ℝ) - 1))) ≤
        Cmax ^ (-((Nℓ : ℝ) / ((Qc : ℝ) - 1))) :=
      Real.rpow_le_rpow_of_nonpos hCmaxpos hM0b (neg_nonpos.mpr hAnonneg)
    have hub2 : (b ^ M0) ^ (-((Nℓ : ℝ) / ((Qc : ℝ) - 1))) =
        b ^ (-((M0 : ℝ) * ((Nℓ : ℝ) / ((Qc : ℝ) - 1)))) := by
      rw [show b ^ M0 = b ^ ((M0 : ℝ)) from (Real.rpow_natCast b M0).symm]
      rw [← Real.rpow_mul hb0.le]
      congr 1
      ring
    have hge : b ^ (-((ℓ : ℝ) ^ C4)) ≤
        (b ^ M0) ^ (-((Nℓ : ℝ) / ((Qc : ℝ) - 1))) := by
      rw [hub2]
      apply Real.rpow_le_rpow_of_exponent_le hb1
      linarith
    exact hge.trans hub
  have h2le : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ),
      2 * b ^ (-((ℓ : ℝ) ^ (C4 + 2))) < b ^ (-((ℓ : ℝ) ^ C4)) := by
    filter_upwards [hev_ge 2, hev_ge (M0 + 2)] with ℓ hℓ2 hℓM
    have hℓ2' : 2 ≤ ℓ := hℓ2
    have hM0le : M0 ≤ ℓ := by omega
    have hnat : ℓ ^ C4 + M0 ≤ ℓ ^ (C4 + 2) := by
      have hC4geM0 : M0 ≤ ℓ ^ C4 := by
        have h1 : ℓ ^ 1 ≤ ℓ ^ C4 :=
          Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ C4)
        have h1' : ℓ ≤ ℓ ^ C4 := by simpa using h1
        exact ((by omega : M0 ≤ M0 + 2).trans hℓM).trans h1'
      have hsq2 : 2 ≤ ℓ ^ 2 := by
        have : ℓ ≤ ℓ ^ 2 := by
          calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
            _ ≤ ℓ ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have htwo : ℓ ^ C4 + M0 ≤ 2 * ℓ ^ C4 := by omega
      have hmul := Nat.mul_le_mul_right (ℓ ^ C4) hsq2
      calc ℓ ^ C4 + M0 ≤ 2 * ℓ ^ C4 := htwo
        _ ≤ ℓ ^ 2 * ℓ ^ C4 := hmul
        _ = ℓ ^ C4 * ℓ ^ 2 := by ring
        _ = ℓ ^ (C4 + 2) := by rw [pow_add ℓ C4 2]
    have hpow2 : 2 * b ^ (ℓ ^ C4) < b ^ (ℓ ^ C4 + M0) := by
      rw [pow_add b (ℓ ^ C4) M0]
      have hptwo : (2 : ℝ) < b ^ M0 := by linarith
      calc 2 * b ^ (ℓ ^ C4) < b ^ M0 * b ^ (ℓ ^ C4) :=
            mul_lt_mul_of_pos_right hptwo (pow_pos hb0 _)
        _ = b ^ (ℓ ^ C4) * b ^ M0 := by ring
    have hpowle : b ^ (ℓ ^ C4 + M0) ≤ b ^ (ℓ ^ (C4 + 2)) :=
      pow_le_pow_right₀ hb1 hnat
    have hmain : 2 * b ^ (ℓ ^ C4) < b ^ (ℓ ^ (C4 + 2)) := hpow2.trans_le hpowle
    rw [l6_rpow_neg_pow b hb0.le ℓ (C4 + 2), l6_rpow_neg_pow b hb0.le ℓ C4]
    have hApos : 0 < b ^ (ℓ ^ C4) := pow_pos hb0 _
    have hCpos : 0 < b ^ (ℓ ^ (C4 + 2)) := pow_pos hb0 _
    have hmain' : 2 * (b ^ (ℓ ^ (C4 + 2)))⁻¹ < (b ^ (ℓ ^ C4))⁻¹ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hCpos]
      have h1 : (b ^ (ℓ ^ C4))⁻¹ * b ^ (ℓ ^ (C4 + 2)) =
          b ^ (ℓ ^ (C4 + 2)) / b ^ (ℓ ^ C4) := by ring
      rw [h1, lt_div_iff₀ hApos]
      linarith
    exact hmain'
  let C2 : ℕ := max (max CK (C4 + 2)) Cr + 2
  have hC2_gtCK : CK < C2 := by dsimp only [C2]; omega
  have hC2_gt2 : C4 + 2 < C2 := by dsimp only [C2]; omega
  have hC2_ge2 : 2 ≤ C2 := by dsimp only [C2]; omega
  have hC2_geCr : Cr ≤ C2 := by dsimp only [C2]; omega
  have hKexp_bound : ∀ (ℓ : ℕ), 2 ≤ ℓ →
      b ^ (ℓ ^ CK) / b ^ (ℓ ^ C2) ≤ (b ^ (ℓ ^ (C4 + 2)))⁻¹ := by
    intro ℓ hℓ2
    have hexp : ℓ ^ CK + ℓ ^ (C4 + 2) ≤ ℓ ^ C2 := by
      have h1 : CK ≤ C2 - 1 := by omega
      have h2 : C4 + 2 ≤ C2 - 1 := by omega
      have hp1 : ℓ ^ CK ≤ ℓ ^ (C2 - 1) := Nat.pow_le_pow_right (by omega) h1
      have hp2 : ℓ ^ (C4 + 2) ≤ ℓ ^ (C2 - 1) := Nat.pow_le_pow_right (by omega) h2
      have hsub : C2 = (C2 - 1) + 1 := by omega
      have htwo : ℓ ^ (C2 - 1) + ℓ ^ (C2 - 1) ≤ ℓ ^ C2 := by
        conv_rhs => rw [hsub, pow_succ']
        have h2a : ℓ ^ (C2 - 1) + ℓ ^ (C2 - 1) = 2 * ℓ ^ (C2 - 1) := by ring
        rw [h2a]
        exact Nat.mul_le_mul_right _ hℓ2
      omega
    have hprod : b ^ (ℓ ^ CK) * b ^ (ℓ ^ (C4 + 2)) ≤ b ^ (ℓ ^ C2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hb1 hexp
    have hposA : 0 < b ^ (ℓ ^ C2) := pow_pos hb0 _
    have hposB : 0 < b ^ (ℓ ^ (C4 + 2)) := pow_pos hb0 _
    rw [div_le_iff₀ hposA]
    have h1 : (b ^ (ℓ ^ (C4 + 2)))⁻¹ * b ^ (ℓ ^ C2) =
        b ^ (ℓ ^ C2) / b ^ (ℓ ^ (C4 + 2)) := by ring
    rw [h1, le_div_iff₀ hposB]
    linarith
  have hrad_le : ∀ᶠ (ℓ : ℕ) in (𝒰 : Filter ℕ), b ^ (-((ℓ : ℝ) ^ C2)) ≤ ρ₀ := by
    obtain ⟨Mρ, hMρ⟩ : ∃ Mρ : ℕ, (1 : ℝ) / ρ₀ ≤ b ^ Mρ := by
      have htend : Filter.Tendsto (fun k : ℕ => b ^ k) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hb
      obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop ((1 : ℝ) / ρ₀))
      exact ⟨k0, hk0 k0 le_rfl⟩
    filter_upwards [hev_ge (max 2 Mρ)] with ℓ hℓ
    have hℓ2 : 2 ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hℓM : Mρ ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have hpowNat : ℓ ^ C2 ≥ Mρ := by
      have h1 : ℓ ^ C2 ≥ ℓ ^ 1 := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ C2)
      have h1' : ℓ ≤ ℓ ^ C2 := by simpa using h1
      exact hℓM.trans h1'
    have hpowb : b ^ Mρ ≤ b ^ (ℓ ^ C2) := pow_le_pow_right₀ hb1 (by exact_mod_cast hpowNat)
    rw [l6_rpow_neg_pow b hb0.le ℓ C2]
    have hpos : 0 < b ^ (ℓ ^ C2) := pow_pos hb0 _
    have hρpos : 0 < ρ₀ := hρ₀
    rw [inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ) = ρ₀ * ((1 : ℝ) / ρ₀) := by field_simp [ne_of_gt hρ₀]
      _ ≤ ρ₀ * b ^ Mρ := mul_le_mul_of_nonneg_left hMρ hρ₀.le
      _ ≤ ρ₀ * b ^ (ℓ ^ C2) := mul_le_mul_of_nonneg_left hpowb hρ₀.le
  have hεbound := hεneg (C4 + 2)
  refine ⟨C2, ?_⟩
  filter_upwards [hεbound, hCK, hsmall, hcontr, hspec, h2le, hthresh, hrad_le,
    hev_ge 2] with ℓ hεℓ hCKℓ hsmallℓ hcontrℓ hspecℓ h2ℓ hthrℓ hradℓ hℓ2
  intro x hxV hmark hclose
  have hball' : ∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ₀ := fun j => (hclose j).trans hradℓ
  have hαsmall := (hsmallℓ x hxV hmark hball').1
  have hbdd := (hsmallℓ x hxV hmark hball').2
  have hcloseCr : ∀ j, ‖x j - amb.ι (η j)‖ ≤ b ^ (-((ℓ : ℝ) ^ Cr)) := by
    intro j
    have hpowle : ℓ ^ Cr ≤ ℓ ^ C2 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hcastle : ((ℓ ^ Cr : ℕ) : ℝ) ≤ ((ℓ ^ C2 : ℕ) : ℝ) := by
      exact_mod_cast hpowle
    have hneg : -((ℓ : ℝ) ^ C2) ≤ -((ℓ : ℝ) ^ Cr) := by
      have h1 : (ℓ : ℝ) ^ Cr = ((ℓ ^ Cr : ℕ) : ℝ) := by rw [Nat.cast_pow]
      have h2 : (ℓ : ℝ) ^ C2 = ((ℓ ^ C2 : ℕ) : ℝ) := by rw [Nat.cast_pow]
      rw [h1, h2]; linarith
    have hle : b ^ (-((ℓ : ℝ) ^ C2)) ≤ b ^ (-((ℓ : ℝ) ^ Cr)) :=
      Real.rpow_le_rpow_of_exponent_le hb1 hneg
    exact (hclose j).trans hle
  have hcontrℓx0 := hcontrℓ x hxV hmark hball' hcloseCr
  have hαnonneg : 0 ≤ l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) :=
    l6_alpha_nonneg S κ Gx x (J ℓ) (n ℓ) (P ℓ)
  have hcontrℓx : l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
      Cmax ^ (2 * J ℓ * Hd ℓ) *
        (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 := by
    refine hcontrℓx0.trans ?_
    have hpowle : CA ^ (2 * J ℓ * Hd ℓ) ≤ Cmax ^ (2 * J ℓ * Hd ℓ) :=
      pow_le_pow_left₀ (le_trans zero_le_one hCA1) hCAleCmax _
    have hαQ : 0 ≤ (l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ)) ^ Fintype.card 𝔽 :=
      pow_nonneg hαnonneg _
    exact mul_le_mul_of_nonneg_right hpowle hαQ
  let Kp : ℝ := max (K ℓ) 0
  have hKp_le : Kp ≤ b ^ (ℓ ^ CK) := by
    have hbCK : 0 ≤ b ^ (ℓ ^ CK) := pow_nonneg hb0.le _
    have hKle : K ℓ ≤ b ^ ((ℓ : ℝ) ^ CK) := hCKℓ
    have hKleNat : K ℓ ≤ b ^ (ℓ ^ CK) := by
      rw [l6_rpow_pow b hb0.le ℓ CK] at hKle
      exact hKle
    exact max_le hKleNat hbCK
  have hdelta_le : (⨆ j, ‖x j - amb.ι (η j)‖) ≤ b ^ (-((ℓ : ℝ) ^ C2)) := by
    exact Real.iSup_le (fun j => hclose j) (by rw [l6_rpow_neg_pow b hb0.le ℓ C2]; positivity)
  have hKdelta_le : Kp * (⨆ j, ‖x j - amb.ι (η j)‖) ≤
      b ^ (ℓ ^ CK) / b ^ (ℓ ^ C2) := by
    have hδnonneg : 0 ≤ ⨆ j, ‖x j - amb.ι (η j)‖ := hsup_nonneg x (fun j => amb.ι (η j))
    have hmul := mul_le_mul hKp_le hdelta_le hδnonneg (pow_nonneg hb0.le _)
    have hright : b ^ (-((ℓ : ℝ) ^ C2)) = (b ^ (ℓ ^ C2))⁻¹ := l6_rpow_neg_pow b hb0.le ℓ C2
    rw [hright] at hmul
    rw [div_eq_mul_inv]
    exact hmul
  have hα_le_epsK : l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
      ε ℓ + Kp * (⨆ j, ‖x j - amb.ι (η j)‖) := by
    have hKleKp : K ℓ ≤ Kp := le_max_left _ _
    have hδnonneg : 0 ≤ ⨆ j, ‖x j - amb.ι (η j)‖ := hsup_nonneg x (fun j => amb.ι (η j))
    have hm := mul_le_mul_of_nonneg_right hKleKp hδnonneg
    linarith [hαsmall, hm]
  have hKδ_le : Kp * (⨆ j, ‖x j - amb.ι (η j)‖) ≤
      b ^ (-((ℓ : ℝ) ^ (C4 + 2))) := by
    refine hKdelta_le.trans ?_
    have hkexp := hKexp_bound ℓ hℓ2
    have hright : b ^ (-((ℓ : ℝ) ^ (C4 + 2))) = (b ^ (ℓ ^ (C4 + 2)))⁻¹ :=
      l6_rpow_neg_pow b hb0.le ℓ (C4 + 2)
    rw [hright]
    exact hkexp
  have hα_lt_threshold : l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) <
      (Cmax ^ (2 * J ℓ * Hd ℓ)) ^ (-((1 : ℝ) / ((Qc : ℝ) - 1))) := by
    have hsum : l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) ≤
        2 * b ^ (-((ℓ : ℝ) ^ (C4 + 2))) := by
      have hεℓ' : ε ℓ ≤ b ^ (-((ℓ : ℝ) ^ (C4 + 2))) := hεℓ
      linarith [hα_le_epsK, hεℓ', hKδ_le]
    exact hsum.trans_lt (h2ℓ.trans_le hthrℓ)
  have hQ2' : 2 ≤ Fintype.card 𝔽 := hQ2
  rcases l6_dichotomy (one_le_pow₀ hCmax1) hQ2' hαnonneg hcontrℓx with hα0 | hle
  · have hKzero : ∀ j : Fin (n ℓ),
        MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
          (S.powY (J ℓ) (P ℓ j)) = 0 := by
      intro j
      let Y : Fin S.D → GaussCompletion M (S.h + 1) :=
        fun k => (l6_gxK κ (Gx x k)) ^ (J ℓ)
      let xk : Fin S.m → GaussCompletion M (S.h + 1) :=
        fun i => gaussC M (S.h + 1) (x i)
      let tzk : Fin (S.h + 1) → GaussCompletion M (S.h + 1) :=
        fun t => gaussVar M (S.h + 1) t
      let Qj : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) :=
        l6_specPoly S xk tzk (P ℓ j)
      have hQjmem : Qj ∈ l6_relSpan S x (n ℓ) (P ℓ) := Submodule.subset_span ⟨j, rfl⟩
      have hsp := l6_eval_specPoly_eq S xk tzk (P ℓ j) Y
      have hsp2 := l6_aeval_powY S xk tzk (fun k => l6_gxK κ (Gx x k)) (J ℓ) (P ℓ j)
      have hspecPoly_eq : MvPolynomial.eval Y Qj =
          MvPolynomial.aeval (R := 𝔽) (l6_gaussPoint κ Gx x)
            (S.powY (J ℓ) (P ℓ j)) := by
        rw [hsp, ← hsp2]
        rfl
      have h_eval0 : MvPolynomial.eval Y Qj = 0 := by
        by_cases hQj0 : Qj = 0
        · rw [hQj0]; simp
        · let idx : {Q : MvPolynomial (Fin S.D) (GaussCompletion M (S.h + 1)) //
              Q ∈ l6_relSpan S x (n ℓ) (P ℓ) ∧ Q ≠ 0} := ⟨Qj, hQjmem, hQj0⟩
          have hdenpos : 0 < max 1 (gaussNormMv Qj) :=
            lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hterm_nonneg : 0 ≤ ‖MvPolynomial.eval Y Qj‖ / max 1 (gaussNormMv Qj) :=
            div_nonneg (norm_nonneg _) (le_of_lt hdenpos)
          have hle_alpha : ‖MvPolynomial.eval Y Qj‖ / max 1 (gaussNormMv Qj) ≤ 0 := by
            have hle : ‖MvPolynomial.eval Y Qj‖ / max 1 (gaussNormMv Qj) ≤
                l6_alpha S κ Gx x (J ℓ) (n ℓ) (P ℓ) := le_ciSup hbdd idx
            exact hle.trans_eq hα0
          have hratio0 : ‖MvPolynomial.eval Y Qj‖ / max 1 (gaussNormMv Qj) = 0 :=
            le_antisymm hle_alpha hterm_nonneg
          rw [div_eq_zero_iff] at hratio0
          rcases hratio0 with hnum | hden
          · exact norm_eq_zero.mp hnum
          · exact absurd hden (ne_of_gt hdenpos)
      rw [← hspecPoly_eq, h_eval0]
    exact hspecℓ x hxV hmark hball' hKzero
  · exact absurd hα_lt_threshold (not_lt_of_ge hle)

end DenisAxSchanuel
