module

public import UnifiedDrinfeldSchanuel.Foundations.Setup
public import UnifiedDrinfeldSchanuel.Drinfeld.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

/-!
# Definitions for the Phase C statement (`thm:main`(a))

The definitions used by the frozen statements `mainA_drinfeld_arith` and `mainA_drinfeld_rel` of
`StatementC.lean` (the hypotheses `H_Pink`, `H_Tate`, normalization data, isogeny classes and the
counting terms), split off so that proofs can import them without importing the sorried statement
file. The formalization choices are documented in `StatementC.lean`.
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

/-! ### Generic algebra over a field `C ⊇ k` -/

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- Composition of additive series `(a ∘ b)_n = ∑_{i ≤ n} a_i b_{n-i}^{Q^i}` over any field. -/
def addCompG (Q : ℕ) (a b : ℕ → C) : ℕ → C := fun n =>
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i) ^ (Q ^ i)

/-- The identity series `Z`. -/
def addIdG : ℕ → C := fun n => if n = 0 then 1 else 0

/-- The `m`-fold composite `D ∘ ⋯ ∘ D` (`m = 0` gives `Z`). -/
def addCompPowG (Q : ℕ) (D : ℕ → C) : ℕ → ℕ → C
  | 0 => addIdG
  | m + 1 => addCompG Q D (addCompPowG Q D m)

/-- Coefficients of `φ_T = θ Z + ∑ κ_j Z^{Q₀^j}`. -/
def DrinfeldData.phiCoeffsG (φ : DrinfeldData Fq C) : ℕ → C :=
  fun j => if j = 0 then theta Fq C else φ.κ j

/-- `b` intertwines the coefficient sequences `c` and `c'`: finite support and `b ∘ c = c' ∘ b`. -/
def IsInterSeq (Q : ℕ) (c c' b : ℕ → C) : Prop :=
  (∃ N, ∀ i, N < i → b i = 0) ∧ addCompG Q b c = addCompG Q c' b

/-- Morphism `φ → ψ` of Drinfeld modules over `𝔽_q[T]` (`P ∘ φ_T = ψ_T ∘ P`), over any field. -/
def IsMorphG (φ ψ : DrinfeldData Fq C) (b : ℕ → C) : Prop :=
  φ.s = 1 ∧ ψ.s = 1 ∧ IsInterSeq (Fintype.card Fq) φ.phiCoeffsG ψ.phiCoeffsG b

/-- Set of differentials `dP = b 0` of endomorphisms (the ring `R_φ` of `sec:norm`). -/
def endDiffs (φ : DrinfeldData Fq C) : Set C := {d | ∃ b, IsMorphG φ φ b ∧ b 0 = d}

/-- The endomorphism field `E_φ = k R_φ ⊆ C`. -/
def endField (φ : DrinfeldData Fq C) : IntermediateField (RatFunc Fq) C :=
  IntermediateField.adjoin (RatFunc Fq) (endDiffs φ)

/-- Normalization of one module (`sec:norm`, "Separating the endomorphism field").
`m = m_φ` is the inseparable degree of `E_φ/k`; `φ'` is isogenous to `φ` by an isogeny `P` with
differential one, and has an endomorphism `D` whose `m`-fold composite is `φ'_T`
(hence `D 0 ^ m = θ`); `φnat = φ^♮` has `φ^♮_T = D^{(m)}` (coefficients raised to the `m`-th power),
so rank `r/m`. -/
structure NormData (φ : DrinfeldData Fq C) where
  m : ℕ
  m_eq : m = Field.finInsepDegree (RatFunc Fq) (endField φ)
  φ' : DrinfeldData Fq C
  P : ℕ → C
  P_morph : IsMorphG φ φ' P
  P_zero : P 0 = 1
  D : ℕ → C
  D_morph : IsMorphG φ' φ' D
  D_pow : addCompPowG (Fintype.card Fq) D m = φ'.phiCoeffsG
  φnat : DrinfeldData Fq C
  φnat_s : φnat.s = 1
  φnat_coeff : ∀ j, φnat.phiCoeffsG j = D j ^ m

/-- The generic definitions agree with those of `Drinfeld/Basic.lean` over a normed field. -/
theorem isMorphG_iff {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (φ ψ : DrinfeldData Fq K) (b : ℕ → K) : IsMorphG φ ψ b ↔ IsMorphism φ ψ b := Iff.rfl

end Generic

/-! ### The two deep external inputs: Pink's open image theorem and the Tate conjecture -/

section Galois

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Value at `x ∈ Ω` of the additive polynomial `∑ a_i Z^{Q^i}` (finite support) with coefficients
in `K₀ ⊆ Ω`. -/
def evalAdd {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω] (Q : ℕ) (a : ℕ → K₀) (x : Ω) : Ω :=
  ∑ᶠ i, algebraMap K₀ Ω (a i) * x ^ (Q ^ i)

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω]

/-- Componentwise action of an additive polynomial `a` with coefficients in `K₀` on sequences
in `Ω`. -/
def mapPoly (a : ℕ → K₀) (x : ℕ → Ω) : ℕ → Ω := fun b => evalAdd (Fintype.card Fq) a (x b)

/-- The `T`-adic Tate module `T_T ψ ⊆ ∏_b Ω` of `ψ` (with `s = 1`) as the set of compatible towers
`x = (x_b)` with `ψ_T(x_0) = 0` and `ψ_T(x_{b+1}) = x_b`. Thus `x_b ∈ ker ψ_{T^{b+1}}` and
`ψ[T^b]` is the set of `x_{b-1}`. It is an additive group, an `𝔽_q[T]`-module via `ψ` and a
module over `𝔽_q⟦T⟧` (`actPS`), with the profinite topology of the product of finite sets. -/
def TateTower (ψ : DrinfeldData Fq K₀) : Set (ℕ → Ω) :=
  {x | evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x 0) = (0 : Ω) ∧
    ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x (b + 1)) = x b}

/-- `g` is an automorphism of the `𝔽_q[T]`-module `T_T ψ` commuting with every endomorphism of
`ψ` defined over `K₀`, i.e. an element of the centralizer of `End_{K₀}(ψ)` in `Aut(T_T ψ)`.
(`T` and the scalars `𝔽_q` are among the endomorphisms, so `g` is `𝔽_q[T]`-linear; it is then
automatically `𝔽_q⟦T⟧`-linear and continuous, since it preserves `T^b T_T ψ`.) -/
structure IsTowerAut (ψ : DrinfeldData Fq K₀) (g : (ℕ → Ω) → (ℕ → Ω)) : Prop where
  bij : Set.BijOn g (TateTower Ω ψ) (TateTower Ω ψ)
  add : ∀ x ∈ TateTower Ω ψ, ∀ y ∈ TateTower Ω ψ, g (x + y) = g x + g y
  comm : ∀ e : ℕ → K₀, IsMorphG ψ ψ e → ∀ x ∈ TateTower Ω ψ,
    g (mapPoly (Fq := Fq) Ω e x) = mapPoly (Fq := Fq) Ω e (g x)

end Galois

/-- **`H_Pink`: Pink's open image theorem** (R. Pink, *The Mumford-Tate conjecture for
Drinfeld-modules*, Publ. RIMS Kyoto Univ. 33 (1997), no. 3, 393-425, **Theorem 0.2**; used in
the preprint, §`sec:galois`, item 1). Pink's statement: let `K₀` be a finitely generated extension
of `F = k` (so the Drinfeld module `ψ` has generic characteristic) and suppose
`End_{K̄₀}(ψ) = End_{K₀}(ψ)`; then for every finite set `Λ` of finite places the image of
`Gal(K₀^sep/K₀) → ∏_{λ ∈ Λ} Cent_{GL_n(F_λ)}(End_{K₀}(ψ))` is open. We use `Λ = {(T)}`,
`A = 𝔽_q[T]` acting through `T ↦ θ`.

Formalization. We use the integral Tate module `T_T ψ` (`TateTower`) instead of `V = T_T ψ ⊗ K_T`:
`Aut(T_T ψ)` is open in `GL(V)` and contains the Galois image, so openness of the image in the
centralizer inside `GL(V)` is equivalent to openness in the centralizer inside `Aut(T_T ψ)`.
An additive bijection of the towers commuting with all endomorphisms (`IsTowerAut`) is
`𝔽_q[T]`-linear (the scalars `c Z` and `ψ_T` are endomorphisms), hence preserves
`T^b T_T ψ = {x | x_c = 0, c < b}`, hence is continuous and `𝔽_q⟦T⟧`-linear: the `IsTowerAut` maps
are exactly `Cent_{Aut(T_T ψ)}(End_{K₀}(ψ))`. Its neighbourhood basis of `1` is the family of
subgroups `{g | g ≡ 1 mod T^b}` = pointwise stabilizers of the first `b` tower levels. Since the
image is a subgroup, "open" is equivalent to "contains one of these" (`∃ b, ...`). The Galois group
is `Ω ≃ₐ[K₀] Ω` for `Ω = AlgebraicClosure K₀` (it surjects onto `Gal(K₀^sep/K₀)`, and the tower
points are separable: `ψ_T' = θ ≠ 0`). The hypothesis `hEnd` (every endomorphism over `Ω` has
coefficients in `K₀`) is Pink's hypothesis `End_{K̄₀} = End_{K₀}`; generic characteristic is
automatic since `k → K₀` is a field map. Review: `goals/denis-ax-schanuel/reviews/phaseC-statements.md`.
Universe-polymorphic in the universe `w` of `K₀`. -/
def H_Pink (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ ψ : DrinfeldData Fq K₀, ψ.s = 1 →
      (∀ e : ℕ → AlgebraicClosure K₀,
        IsInterSeq (Fintype.card Fq)
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
        ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))) →
      ∃ b : ℕ, ∀ g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        IsTowerAut (AlgebraicClosure K₀) ψ g →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ c < b, g x c = x c) →
        ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, g x = fun c => σ (x c)

section Galois2

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

/-- The `𝔽_q⟦T⟧`-module structure of `T_T ψ`: `(α · y)_b = ∑_{j ≤ b} α_j ψ_T^j(y_b)`
(well defined since `ψ_T^{b+1} y_b = 0`). -/
def actPS (ψ : DrinfeldData Fq K₀) (α : PowerSeries Fq) (y : ℕ → Ω) : ℕ → Ω := fun b =>
  ∑ j ∈ Finset.range (b + 1),
    algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (PowerSeries.coeff j α)) *
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (y b)

/-- Multiplication of a tower by a constant `c ∈ 𝔽_q`. -/
def towerConst (c : Fq) (x : ℕ → Ω) : ℕ → Ω := fun b =>
  algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) * x b

end Galois2

/-- **`H_Tate`: the Tate conjecture for Drinfeld modules** (surjectivity half). Taguchi (1995,
1996) and Tamagawa (1994), in the form of R. Pink and E. Rütsche, *Image of the group ring of the
Galois representation associated to Drinfeld modules*, J. Number Theory 129 (2009), no. 4,
866-881, **Theorem 1.1**: for Drinfeld modules `φ, ψ` of the same characteristic over a finitely
generated field `K₀` and a prime `𝔭` different from the characteristic, the natural map
`Hom_{K₀}(φ, ψ) ⊗_A A_𝔭 → Hom_{A_𝔭[Gal]}(T_𝔭 φ, T_𝔭 ψ)` is bijective. Used in §`sec:galois`,
item 2, only in Lemma `twistsep`.

Formalization. `𝔭 = (T)`, `A = 𝔽_q[T]`, `A_𝔭 = 𝔽_q⟦T⟧` (`PowerSeries Fq`). Every map
`f : T_T φ → T_T ψ` that is additive, `𝔽_q`-linear, commutes with `φ_T`/`ψ_T` (hence is
`𝔽_q⟦T⟧`-linear and continuous) and with the Galois group `Ω ≃ₐ[K₀] Ω` is an `𝔽_q⟦T⟧`-linear
combination `∑ α_i · e_i` of (the actions of) finitely many morphisms `e_i : φ → ψ` over `K₀`.
We state only surjectivity, which is all the preprint uses (`H_Tate.nonzero_morphism`: a nonzero
equivariant map gives a nonzero morphism, i.e. an isogeny); injectivity is not needed. -/
def H_Tate (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ φ ψ : DrinfeldData Fq K₀, φ.s = 1 → ψ.s = 1 →
      ∀ f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        Set.MapsTo f (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
          f (x + y) = f x + f y) →
        (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (towerConst _ c x) = towerConst _ c (f x)) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffsG x) =
            mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG (f x)) →
        (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, f (fun b => σ (x b)) = fun b => σ (f x b)) →
        ∃ (k : ℕ) (e : Fin k → ℕ → K₀) (α : Fin k → PowerSeries Fq),
          (∀ i, IsMorphG φ ψ (e i)) ∧
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
            f x = ∑ i, actPS (AlgebraicClosure K₀) ψ (α i)
              (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e i) x)

/-! ### Formal arguments, observations and columns at a general argument -/

section Args

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `S = C⟦X_1..X_n⟧ / 𝔭`. (Definitionally `Family.S`.) -/
abbrev SS (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  MvPowerSeries (Fin n) C ⧸ 𝔭

/-- `L = Frac S`. (Definitionally `Family.L`.) -/
abbrev LL (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  FractionRing (SS C n 𝔭)

/-- Formal substitution of a series `f` without constant term into the additive series
`∑ a_m Z^{Q^m}`, coefficient by coefficient (a finite sum since `Q^m > deg μ` kills the term). -/
def addSubst {σ : Type*} (Q : ℕ) (a : ℕ → C) (f : MvPowerSeries σ C) : MvPowerSeries σ C :=
  fun μ => ∑ m ∈ Finset.range (μ.degree + 1), a m * MvPowerSeries.coeff μ (f ^ (Q ^ m))

/-- An argument `ξ = c + x`: a centre `c ∈ C` and a formal part `x = f mod 𝔭` with `f(0) = 0`. -/
structure FormalArg (C : Type*) [Field C] (n : ℕ) where
  c : C
  f : MvPowerSeries (Fin n) C
  f_zero : MvPowerSeries.constantCoeff f = 0

namespace FormalArg

variable {n : ℕ}

/-- `e · ξ` for `e ∈ C`. -/
def smul (e : C) (x : FormalArg C n) : FormalArg C n :=
  ⟨e * x.c, algebraMap C (MvPowerSeries (Fin n) C) e * x.f, by simp [x.f_zero]⟩

/-- `ξ^m` for a power `m` of the characteristic (so that `(c + x)^m = c^m + x^m`). -/
def pow (x : FormalArg C n) (m : ℕ) (hm : m ≠ 0) : FormalArg C n :=
  ⟨x.c ^ m, x.f ^ m, by simp [x.f_zero, hm]⟩

/-- `∑ e_i ξ_i`. -/
def lin {k : ℕ} (e : Fin k → C) (x : Fin k → FormalArg C n) : FormalArg C n :=
  ⟨∑ i, e i * (x i).c, ∑ i, algebraMap C (MvPowerSeries (Fin n) C) (e i) * (x i).f,
    by simp [map_sum, (x _).f_zero]⟩

/-- The element `c + f mod 𝔭` of `S`. -/
def toS (x : FormalArg C n) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) : SS C n 𝔭 :=
  algebraMap C (SS C n 𝔭) x.c + Ideal.Quotient.mk 𝔭 x.f

end FormalArg

variable (ev1 : ℕ → (ℕ → C) → C → C)

/-- Value in `L` of the additive series `∑ a_m Z^{Q^m}` at `ξ = c + x`: the constant part
`ev1 Q a c` (`= ∑' a_m c^{Q^m}` in setting (N), `0` in setting (F)) plus the formal part. -/
def valAt {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (Q : ℕ) (a : ℕ → C)
    (x : FormalArg C n) : LL C n 𝔭 :=
  algebraMap (SS C n 𝔭) (LL C n 𝔭)
    (algebraMap C (SS C n 𝔭) (ev1 Q a x.c) + Ideal.Quotient.mk 𝔭 (addSubst Q a x.f))

/-- Observation indices of one module at length `len` (same shape as `Family.ObsIdx`, one `i`). -/
abbrev ObsIdxAt (φ : DrinfeldData Fq C) (len : ℕ) := Unit ⊕ (Unit ⊕ (Fin len × Fin φ.r))

/-- `𝒴_{φ,len}(ξ)` at a general formal argument (`ξ`, `e_φ(ξ)`, `γ_{φ,j,a}(ξ)`). -/
def obsAt {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (φ : DrinfeldData Fq C) (len : ℕ)
    (x : FormalArg C n) : ObsIdxAt φ len → LL C n 𝔭
  | Sum.inl _ => valAt ev1 𝔭 φ.Q0 DrinfeldData.inputCoeff x
  | Sum.inr (Sum.inl _) => valAt ev1 𝔭 φ.Q0 φ.expCoeff x
  | Sum.inr (Sum.inr (a, j)) => valAt ev1 𝔭 φ.Q0 (φ.colCoeff a.1 j.1) x

/-- The functional columns `𝒢_{φ,len}(ξ)` at a general formal argument, as power series in `t`. -/
def funColAt {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (φ : DrinfeldData Fq C) (len : ℕ)
    (x : FormalArg C n) : Fin len × Fin φ.r → PowerSeries (LL C n 𝔭)
  | (a, j) => PowerSeries.mk fun b =>
      ((b + a).choose a : LL C n 𝔭) * valAt ev1 𝔭 φ.Q0 (φ.funCoeff (b + a)) x ^ (φ.Q0 ^ (j.1 + 1))

/-- Algebraic equivalence of two families inside a common field: each element of one is
algebraic over the field generated by the other (so the fields generated have equal
transcendence degree over `F`). -/
def AlgEquivalent (F : Type*) {E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    (A : ι → E) (B : κ → E) : Prop :=
  (∀ i, IsAlgebraic (IntermediateField.adjoin F (Set.range B)) (A i)) ∧
  (∀ k, IsAlgebraic (IntermediateField.adjoin F (Set.range A)) (B k))

end Args

/-! ### The classes, the vectors `u_i`, the spaces `W_{λj}` and the counts `d_{λj}` -/

section Counting

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The argument `ξ_i = c_i + x_i` of the `i`-th input of a family, `x_i = X_i mod 𝔭`
(`c = 0` in setting (F)). -/
def Family.arg (F : Family Fq C) (c : Fin F.n → C) (i : Fin F.n) : FormalArg C F.n :=
  ⟨c i, MvPowerSeries.X i, by simp⟩

/-- The same as an element of `S`. -/
def Family.xi (F : Family Fq C) (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))
    (i : Fin F.n) : F.S 𝔭 := (F.arg c i).toS 𝔭

/-- Choice of isogeny classes (`ssec:intro-main`): `ℓ` classes `λ ∈ Fin ℓ`, `cls i` the class of
the normalized module `φ_i^♮`, a representative `ψ_λ` of each class (pairwise non-isogenous), and
for each `i` an isogeny `iso i : φ_i^♮ → ψ_{cls i}`. `β_i = iso i 0`. -/
structure ClassData (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) where
  ℓ : ℕ
  cls : Fin F.n → Fin ℓ
  cls_surj : Function.Surjective cls
  ψ : Fin ℓ → DrinfeldData Fq C
  ψ_s : ∀ lam, (ψ lam).s = 1
  iso : ∀ i, ℕ → C
  iso_morph : ∀ i, IsMorphG (N i).φnat (ψ (cls i)) (iso i)
  iso_ne : ∀ i, iso i ≠ 0
  sep : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0

namespace ClassData

variable {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
variable (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))

/-- `b_i = m_i l_i`. -/
def b (_cd : ClassData F N) (i : Fin F.n) : ℕ := (N i).m * F.l i

/-- `u_i = β_i ξ_i^{m_i} ∈ S`. -/
def u (i : Fin F.n) : F.S 𝔭 :=
  algebraMap C (F.S 𝔭) (cd.iso i 0) * (F.xi c 𝔭 i) ^ (N i).m

/-- `W_{λj}`: the `E_λ`-span in `S` of the `u_i` with `i` in class `λ` and `b_i ≥ j`. -/
def W (lam : Fin cd.ℓ) (j : ℕ) : Submodule (endField (cd.ψ lam)) (F.S 𝔭) :=
  Submodule.span (endField (cd.ψ lam))
    {y | ∃ i, cd.cls i = lam ∧ j ≤ cd.b i ∧ y = cd.u c 𝔭 i}

end ClassData

/-- `d = dim_E (W / (W ∩ P))`, `Module.finrank` of the quotient of `W` by `W ∩ P`. -/
def dCount {E M : Type*} [Field E] [AddCommGroup M] [Module E M] (W P : Submodule E M) : ℕ :=
  Module.finrank E (↥W ⧸ P.comap W.subtype)

/-- `∑_λ n_λ ∑_{j ≥ 1} d_{λj}` for given period spaces `P_λ ⊆ S` (`n_λ = (ψ_λ).r`). -/
def sumD {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))
    (P : ∀ lam : Fin cd.ℓ, Submodule (endField (cd.ψ lam)) (F.S 𝔭)) : ℕ :=
  ∑ lam, (cd.ψ lam).r *
    ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b), dCount (cd.W c 𝔭 lam j) (P lam)

/-- `Δ` in setting (F): `g = 0` and `P_λ = 0`. -/
def ClassData.DeltaF {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : ℕ :=
  sumD cd c 𝔭 (fun _ => ⊥)

end Counting

section Arith

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- `𝒴_{ψ,len}(x)` at a constant `x ∈ K` (setting (N)). -/
def obsConst (ψ : DrinfeldData Fq K) (len : ℕ) (x : K) : ObsIdxAt ψ len → K
  | Sum.inl _ => addConst ψ.Q0 DrinfeldData.inputCoeff x
  | Sum.inr (Sum.inl _) => addConst ψ.Q0 ψ.expCoeff x
  | Sum.inr (Sum.inr (a, j)) => addConst ψ.Q0 (ψ.colCoeff a.1 j.1) x

variable {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
variable (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K))

/-- `P_λ = k Λ_{ψ_λ}`, as the `E_λ`-span in `S` of the period lattice. -/
def ClassData.periodSpace (lam : Fin cd.ℓ) : Submodule (endField (cd.ψ lam)) (F.S 𝔭) :=
  Submodule.span (endField (cd.ψ lam)) (algebraMap K (F.S 𝔭) '' (cd.ψ lam).kerExp)

/-- The constants `c ∈ K` with `c ∈ C_{λj} = W_{λj} ∩ P_λ` (viewed in `S`). -/
def ClassData.periodConsts (lam : Fin cd.ℓ) (j : ℕ) : Set K :=
  {x | x ∈ Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp ∧
    algebraMap K (F.S 𝔭) x ∈ cd.W c 𝔭 lam j}

/-- The field generated over `k` by the observations `𝒴_{ψ_λ,j}(c)`, `c ∈ C_{λj}`, `j ≥ 1`. -/
def ClassData.periodField : IntermediateField (RatFunc Fq) K :=
  IntermediateField.adjoin (RatFunc Fq)
    {y | ∃ (lam : Fin cd.ℓ) (j : ℕ) (x : K), 1 ≤ j ∧ x ∈ cd.periodConsts c 𝔭 lam j ∧
      ∃ idx, y = obsConst (cd.ψ lam) j x idx}

/-- `g = trdeg_{k̄} (that field)` (equal to the degree over `k`). Finite by `g_finite`. -/
def ClassData.gPeriod : ℕ := (Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭)).toNat

/-- `Δ = g + ∑_λ n_λ ∑_j d_{λj}` in setting (N). -/
def ClassData.DeltaN : ℕ := cd.gPeriod c 𝔭 + sumD cd c 𝔭 (cd.periodSpace 𝔭)

end Arith

end

end DenisAxSchanuel
