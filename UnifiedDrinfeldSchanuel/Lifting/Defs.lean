module

public import UnifiedDrinfeldSchanuel.Approx.GaussField
public import UnifiedDrinfeldSchanuel.Foundations.SeriesOps
public import UnifiedDrinfeldSchanuel.Foundations.KinfAlg
public import UnifiedDrinfeldSchanuel.Varieties.Basic
public import UnifiedDrinfeldSchanuel.Tate.Bridge

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Frobenius systems and the lifting theorem: frozen definitions and statement (owner task S1)

Preprint `body.tex`, §`sec:lifting`: Definitions `def:system`, `def:point`, Theorem
`thm:lifting`.

Conventions. `𝔽 = 𝔽_Q` (finite, `Q = |𝔽|`), `L` a Gauss field of dimension `h` with marking
`δ₀ = (θ, ζ)`, `M` complete algebraically closed ultrametric with an isometry `ι : L → M`
compatible with `𝔽`. Polynomials in `(x, t)` are `Polynomial (MvPolynomial (Fin m) 𝔽)`
(outer variable `t`). Closed sets are taken in `M^m` (`Ω = M`). `σ = σ_Q` is `coeffPow Q`.
`q` is `‖θ‖`.
-/

namespace DenisAxSchanuel

open MvPolynomial
open scoped RatFunc

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- `def:system`: `h`, `m ≥ h+1`, `D`, `A ∈ Mat_D(𝔽[x,t])`, `b ∈ 𝔽[x,t]^D`, `y ∈ 𝔽[x]^D`. -/
structure FrobSystem (𝔽 : Type*) [Field 𝔽] where
  h : ℕ
  m : ℕ
  D : ℕ
  hm : h + 1 ≤ m
  A : Matrix (Fin D) (Fin D) (Polynomial (MvPolynomial (Fin m) 𝔽))
  b : Fin D → Polynomial (MvPolynomial (Fin m) 𝔽)
  y : Fin D → MvPolynomial (Fin m) 𝔽

namespace FrobSystem

variable (S : FrobSystem 𝔽)

/-- Marking coordinates `δ(x) = (x_0,…,x_h)`. -/
def mark : Fin (S.h + 1) → Fin S.m := Fin.castLE S.hm

/-- The substitution `x ↦ x^{[B]}` on `𝔽[x]`. -/
noncomputable def powSubst (B : ℕ) : MvPolynomial (Fin S.m) 𝔽 →ₐ[𝔽] MvPolynomial (Fin S.m) 𝔽 :=
  aeval fun i => X i ^ B

/-- `A_N(x,t) = A(x^{[Q^{N-1}]},t) ⋯ A(x,t)` (`A_0 = 1`). -/
noncomputable def AN (Q : ℕ) : ℕ → Matrix (Fin S.D) (Fin S.D) (Polynomial (MvPolynomial (Fin S.m) 𝔽))
  | 0 => 1
  | N + 1 => S.A.map (Polynomial.map (S.powSubst (Q ^ N)).toRingHom) * AN Q N

/-- `det A_N(x, x_0)` (substitute `t = x_0`). -/
noncomputable def detANx0 (Q N : ℕ) : MvPolynomial (Fin S.m) 𝔽 :=
  (S.AN Q N).det.eval (X (S.mark 0))

/-- Coefficient maps at a point `x ∈ R^m`. -/
noncomputable def atPt {R : Type*} [CommRing R] [Algebra 𝔽 R] (x : Fin S.m → R) :
    Polynomial (MvPolynomial (Fin S.m) 𝔽) →+* Polynomial R :=
  Polynomial.mapRingHom (aeval x).toRingHom

end FrobSystem

variable {L : Type*} [NormedField L] [Algebra 𝔽 L]
variable {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
  [IsAlgClosed M] [Algebra 𝔽 M]

/-- Ambient analytic data: an isometric `𝔽`-algebra map `ι : L → M` (the instances on `M`, complete,
algebraically closed, ultrametric, are section variables). -/
structure AmbientData (𝔽 : Type*) [Field 𝔽] (L M : Type*) [NormedField L] [Algebra 𝔽 L]
    [NormedField M] [Algebra 𝔽 M] where
  ι : L →ₐ[𝔽] M
  isometry : ∀ x, ‖ι x‖ = ‖x‖

/-- Evaluate a power series at `τ` (as a `tsum`). -/
noncomputable def psEval (f : PowerSeries M) (τ : M) : M := ∑' i, PowerSeries.coeff i f * τ ^ i

/-- `def:point`: `η ∈ L^m` with `δ(η) = δ₀`, `G ∈ 𝒜_q(M)^D`, `σG = A(η,t)G + b(η,t)`,
`G(θ) = y(η)`. -/
structure IsFrobPoint (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (G : Fin S.D → PowerSeries M) : Prop where
  marking : ∀ i, η (S.mark i) = Gf.marking i
  disc : ∀ i, IsDisc ‖Gf.θ‖ (G i)
  diff : ∀ i, coeffPow (Fintype.card 𝔽) (G i) =
    ∑ k, ((S.atPt (fun j => amb.ι (η j)) (S.A i k) : Polynomial M) : PowerSeries M) * G k +
      ((S.atPt (fun j => amb.ι (η j)) (S.b i) : Polynomial M) : PowerSeries M)
  init : ∀ i, psEval (G i) (amb.ι Gf.θ) = amb.ι (aeval η (S.y i))

/-- The closed set `X = locus of η over 𝔽` (points in `M^m`). -/
noncomputable def FrobSystem.X (S : FrobSystem 𝔽) (amb : AmbientData 𝔽 L M) (η : Fin S.m → L) :
    Set (Fin S.m → M) :=
  Var.locus 𝔽 M (fun j => amb.ι (η j))

/-- `δ(V)` dominant: no nonzero polynomial in the marking variables vanishes on `V`. -/
def FrobSystem.MarkDominant (S : FrobSystem 𝔽) (V : Set (Fin S.m → M)) : Prop :=
  ∀ P : MvPolynomial (Fin (S.h + 1)) 𝔽, (∀ x ∈ V, aeval (fun i => x (S.mark i)) P = 0) → P = 0

/-- The fibre ball `{x ∈ M^m : δ(x) = δ₀, ‖x - η‖ ≤ ρ}`. -/
def FrobSystem.fibreBall (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (ρ : ℝ) : Set (Fin S.m → M) :=
  {x | (∀ i, x (S.mark i) = amb.ι (Gf.marking i)) ∧ ∀ j, ‖x j - amb.ι (η j)‖ ≤ ρ}

/-- Admissibility conditions (L1)–(L4) of `def:point`. `Gx` is the analytic family of (L2);
`Ainv x` is an inverse of `A(x,t)` over `𝒦` given through its entries in the Gauss completion
`GaussCompletion M (h+1)` (variable `0` is `t`, variables `1..h` are `z`). -/
structure IsAdmissible (S : FrobSystem 𝔽) (Gf : GaussField 𝔽 L S.h) (amb : AmbientData 𝔽 L M)
    (η : Fin S.m → L) (G : Fin S.D → PowerSeries M) : Prop where
  /-- (L1) -/
  L1 : ∀ N, 1 ≤ N → ∀ V : Set (Fin S.m → M), V ⊆ S.X amb η → Var.IsIrredOver 𝔽 M V →
    S.MarkDominant V → ∃ x ∈ V, aeval x (S.detANx0 (Fintype.card 𝔽) N) ≠ 0
  /-- (L2): analytic family, bounds, Lipschitz, difference equation on `X`, inverse bounds,
  Tate-analytic evaluation at `θ`. -/
  L2 : ∃ (ρ₀ C₀ : ℝ) (Gx : (Fin S.m → M) → Fin S.D → PowerSeries M) (ϖ₀ : M),
    0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ‖ϖ₀‖ = ρ₀ ∧ 1 ≤ C₀ ∧
    Gx (fun j => amb.ι (η j)) = G ∧
    (∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i) ∧
      discNorm ‖Gf.θ‖ (Gx x i) ≤ C₀) ∧
    (∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖) ∧
    (∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M)) ∧
    (∀ x ∈ S.fibreBall Gf amb η ρ₀, ∃ Ainv : Matrix (Fin S.D) (Fin S.D) (GaussCompletion M (S.h + 1)),
      (Ainv * (S.A.map fun a => gaussPoly M (S.h + 1)
          (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom) (X 0) a)) = 1) ∧
      (∀ i k, ‖Ainv i k‖ ≤ C₀) ∧
      (∀ i, gaussNormMv (Polynomial.eval₂ (MvPolynomial.C.comp (aeval x).toRingHom)
        (X (0 : Fin (S.h + 1))) (S.b i)) ≤ C₀)) ∧
    (∃ g : Fin S.D → TateAlg M (S.m - (S.h + 1)), ∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      ∃ hy : ∀ k : Fin (S.m - (S.h + 1)),
          ‖(x (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)) -
            amb.ι (η (Fin.cast (by have := S.hm; omega) (Fin.natAdd (S.h + 1) k)))) / ϖ₀‖ ≤ 1,
        tateEval _ hy (g i) = psEval (Gx x i) (amb.ι Gf.θ))
  /-- (L3): rational approximants with coefficients in `L`. -/
  L3 : ∃ (lam cA : ℝ), 1 < lam ∧ 1 ≤ cA ∧ ∀ j : ℕ,
    ∃ (Aj : Fin S.D → Polynomial L) (βj : Polynomial L) (γj : PowerSeries M),
      (∀ i, ((Aj i).natDegree : ℝ) ≤ cA * (j + 1)) ∧ ((βj.natDegree : ℝ) ≤ cA * (j + 1)) ∧
      (βj.support.sup fun n => ‖βj.coeff n‖₊) = 1 ∧
      (∀ τ : M, ‖τ‖ ≤ ‖Gf.θ‖ → ‖(βj.map amb.ι.toRingHom).eval τ‖ = 1) ∧
      ((βj.map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γj = 1 ∧
      ∀ i, discNorm ‖Gf.θ‖ ((((Aj i).map amb.ι.toRingHom : Polynomial M) : PowerSeries M) * γj - G i) ≤
        ‖Gf.θ‖ ^ (-(lam ^ j))
  /-- (L4): isolation of `η` among zeros of `E(x) = y(x) - G_x(θ)` in the fibre ball, for any
  family `Gx` with `Gx η = G` that is Lipschitz and satisfies the difference equation of (L2)
  near `η` (review 2026-12-22: without these hypotheses L4 is unsatisfiable, take
  `Gx x = G + C(y(x) - y(η))`). -/
  L4 : ∀ Gx : (Fin S.m → M) → Fin S.D → PowerSeries M, Gx (fun j => amb.ι (η j)) = G →
    ∀ (ρ₀ C₀ : ℝ), 0 < ρ₀ →
    (∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ i, IsDisc ‖Gf.θ‖ (Gx x i)) →
    (∀ x ∈ S.fibreBall Gf amb η ρ₀, ∀ x' ∈ S.fibreBall Gf amb η ρ₀, ∀ i,
      discNorm ‖Gf.θ‖ (Gx x i - Gx x' i) ≤ C₀ * ⨆ j, ‖x j - x' j‖) →
    (∀ x ∈ S.fibreBall Gf amb η ρ₀, x ∈ S.X amb η → ∀ i,
      coeffPow (Fintype.card 𝔽) (Gx x i) =
        ∑ k, ((S.atPt x (S.A i k) : Polynomial M) : PowerSeries M) * Gx x k +
          ((S.atPt x (S.b i) : Polynomial M) : PowerSeries M)) →
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ x ∈ S.fibreBall Gf amb η ρ₁, x ∈ S.X amb η →
      (∀ i, aeval x (S.y i) = psEval (Gx x i) (amb.ι Gf.θ)) → x = fun j => amb.ι (η j)

end DenisAxSchanuel
