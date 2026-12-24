module

public import UnifiedDrinfeldSchanuel.Foundations.DefsC
public import UnifiedDrinfeldSchanuel.Denis.PhaseB

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase C wave 3: split of `columns_core` (Galois core of Proposition `columns`)

Preprint `main.tex`, §`sec:galois`: Taylor density, Proposition `translate`, Lemma `twistsep`,
proof of Proposition `columns` (paragraphs "We detail the descent", "Embed `Ω`").

Notation. `K₀` is finitely generated over `k = 𝔽_q(θ)`, `L̄ = AlgebraicClosure K₀`,
`M = L̄((t))` (`LaurentSeries L̄`), `O = 𝔽_q⟦t⟧`, `K_T = 𝔽_q((t))` (`LaurentSeries Fq`), embedded in
`M` by `ktEmb`. For a sequence `x : ℕ → L̄` the column series are
`colSer q len r x (a, i) = 𝒟_t^{[a]} (∑_b x_b^{q^{i+1}} t^b)` (`colSer_eq_hasse`).

## Route (formalization of the last two paragraphs of the proof of Proposition `columns`)

Fix Tate bases `ω_λ` (an `O`-basis of `T_T ψ_λ`, `tate_repr`) and division towers `x_{λk}`.
For `σ ∈ Aut(L̄/K₀)` write `σ ω_{λj} = ∑_{j'} ρ_λ(σ)_{j'j} ω_{λj'}` and
`σ x_{λk} - x_{λk} = ∑_j c_{λk}(σ)_j ω_{λj}` with `ρ, c` over `O` (`rhoG`, `cocG`). The *Galois
point* `galPt σ` collects the Taylor coordinates `𝒟^{[a]}`, `a < l`, of all entries of `ρ_λ(σ)` and
`c_{λk}(σ)` (coordinates in `K_T`). The *identity points* `idPt v` have linear part the identity and
arbitrary translation part `v`.

1. `relation_to_galois` (descent + Galois identities + translations fill the columns): a relation
   among the argument columns over `L̄(t)(period columns)` gives a polynomial `Ψ` over `M` in the
   Taylor coordinates that vanishes at all Galois points of `Aut(L̄/K₁)` for a finite extension
   `K₁/K₀`, but not at some identity point. (`Ψ(A, v) = Φ(t, J(U)·A, J(G) + J(U)·v)`.)
2. `translate_core` (Pink, Lemma `kum`, Lemma `twistsep`, Proposition `translate`): every
   polynomial over `K_T` vanishing at the Galois points of `Aut(L̄/K₁)` vanishes at the identity
   points whose translation part is the Taylor image of a deep enough lattice `t^b O^N`.
3. `taylor_density`: a polynomial over `K_T` vanishing on the Taylor images of `t^b O^N` vanishes
   identically.
4. `zariski_extend`: vanishing on `K_T`-points passes from `K_T`-polynomials to `M`-polynomials
   (expand the coefficients in a `K_T`-basis).

`columns_core` (in `PhaseCMain.lean`) is assembled from 1-4; the proof of 2 is
`translate_core_proof` in `PhaseCZariski.lean`.
-/

universe w

namespace DenisAxSchanuel

namespace Columns

open Classical
open scoped RatFunc

noncomputable section

/-! ### Power series framework: Hasse derivatives, Frobenius twists, column series -/

/-- Hasse derivative `𝒟_t^{[a]}` on power series: `∑ x_b t^b ↦ ∑ binom(b+a, a) x_{b+a} t^b`. -/
def hasse {R : Type*} [CommRing R] (a : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun b => ((b + a).choose a : R) * PowerSeries.coeff (b + a) f

/-- Coefficientwise Frobenius twist `∑ x_b t^b ↦ ∑ x_b^{Q^i} t^b` of a sequence. -/
def twistSer {R : Type*} [CommRing R] (Q i : ℕ) (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun b => x b ^ (Q ^ i)

/-- Column series (same as `colSeq` of `PhaseCJoint.lean`, which imports this file):
entry `(a, j)` is `𝒟_t^{[a]} σ^{j+1}` of `∑_b x_b t^b`. -/
def colSer {R : Type*} [CommRing R] (Q len r : ℕ) (x : ℕ → R) :
    Fin len × Fin r → PowerSeries R
  | (a, j) => PowerSeries.mk fun b => ((b + a).choose a : R) * x (b + a) ^ (Q ^ (j.1 + 1))

theorem colSer_eq_hasse {R : Type*} [CommRing R] (Q len r : ℕ) (x : ℕ → R) (a : Fin len)
    (j : Fin r) : colSer Q len r x (a, j) = hasse a.1 (twistSer Q (j.1 + 1) x) := by
  ext b
  simp [colSer, hasse, twistSer, PowerSeries.coeff_mk]

/-- **C-H1 (S). Leibniz rule for Hasse derivatives** (preprint §2, "the truncated Taylor map is a
ring homomorphism"). Route: `coeff` of a product, Vandermonde `choose_mul`-type identity
`binom(n, a) = ∑ binom(i, a') binom(n - i, a - a')` regrouped, or via `f(t + ε)` in
`R⟦t⟧[ε]/(ε^{a+1})`. -/
theorem hasse_mul {R : Type*} [CommRing R] (a : ℕ) (f g : PowerSeries R) :
    hasse a (f * g) = ∑ i ∈ Finset.range (a + 1), hasse i f * hasse (a - i) g := by
  have coeff_hasse : ∀ (a b : ℕ) (h : PowerSeries R),
      PowerSeries.coeff b (hasse a h) = ((b + a).choose a : R) * PowerSeries.coeff (b + a) h :=
    fun a b h => PowerSeries.coeff_mk _ _
  have hasse_coe : ∀ (a : ℕ) (p : Polynomial R),
      hasse a (p : PowerSeries R) = ((Polynomial.hasseDeriv a p : Polynomial R) : PowerSeries R) := by
    intro a p
    ext b
    rw [coeff_hasse, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.hasseDeriv_coeff]
  ext b
  set N := b + a + 1
  have e1 : PowerSeries.coeff b (hasse a (f * g)) = PowerSeries.coeff b
      (hasse a ((PowerSeries.trunc N f : PowerSeries R) * (PowerSeries.trunc N g : PowerSeries R))) := by
    rw [coeff_hasse, coeff_hasse, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc (n := N) f g (by omega)]
  have htr : ∀ i ≤ a, ∀ (h : PowerSeries R),
      PowerSeries.trunc (b + 1)
        ((Polynomial.hasseDeriv i (PowerSeries.trunc N h) : Polynomial R) : PowerSeries R) =
      PowerSeries.trunc (b + 1) (hasse i h) := by
    intro i hi h
    ext u
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split_ifs with hu
    · rw [Polynomial.coeff_coe, Polynomial.hasseDeriv_coeff, coeff_hasse, PowerSeries.coeff_trunc,
        ite_cond_eq_true _ _ (eq_true (by omega))]
    · rfl
  rw [e1, ← Polynomial.coe_mul, hasse_coe, Polynomial.hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := by simp at hi; omega
  simp only [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self b),
    PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc (hasse i f) _ (Nat.lt_succ_self b),
    htr i hi' f, htr (a - i) (by omega) g]

/-- Hasse derivatives commute with coefficient maps. -/
theorem hasse_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : ℕ)
    (f : PowerSeries R) : hasse a (PowerSeries.map φ f) = PowerSeries.map φ (hasse a f) := by
  ext b
  simp [hasse, PowerSeries.coeff_mk, PowerSeries.coeff_map]

/-! ### Embeddings `𝔽_q → L̄` and `K_T → M` -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The structure map `𝔽_q → L̄` (through `k = 𝔽_q(θ)`), as in `towerConst` and `actPS`. -/
def fqMap (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] : Fq →+* AlgebraicClosure K₀ :=
  (algebraMap (RatFunc Fq) (AlgebraicClosure K₀)).comp (algebraMap Fq (RatFunc Fq))

theorem fqMap_injective (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] :
    Function.Injective (fqMap (Fq := Fq) K₀) :=
  (fqMap (Fq := Fq) K₀).injective

/-- `O = 𝔽_q⟦t⟧ → M = L̄((t))`, coefficientwise. -/
def oEmb (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] :
    PowerSeries Fq →+* LaurentSeries (AlgebraicClosure K₀) :=
  (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)).comp (PowerSeries.map (fqMap K₀))

theorem oEmb_injective (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] :
    Function.Injective (oEmb (Fq := Fq) K₀) := by
  intro f g h
  apply PowerSeries.map_injective _ (fqMap_injective (Fq := Fq) K₀)
  exact HahnSeries.ofPowerSeries_injective h

/-- `K_T = 𝔽_q((t)) → M = L̄((t))`, the extension of `oEmb` to the fraction field. -/
def ktEmb (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] :
    LaurentSeries Fq →+* LaurentSeries (AlgebraicClosure K₀) :=
  IsFractionRing.lift (A := PowerSeries Fq) (oEmb_injective (Fq := Fq) K₀)

theorem ktEmb_ofPowerSeries (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀]
    (f : PowerSeries Fq) :
    ktEmb K₀ (HahnSeries.ofPowerSeries ℤ Fq f) = oEmb K₀ f :=
  IsFractionRing.lift_algebraMap (oEmb_injective (Fq := Fq) K₀) f

/-! ### Coordinates of the Galois action on Tate towers -/

section Coords

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- The `O`-linear combination `∑_j α_j · ω_j` of towers (`actPS`). -/
def tateComb (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (α : Fin r → PowerSeries Fq) : ℕ → AlgebraicClosure K₀ :=
  ∑ j, actPS (AlgebraicClosure K₀) ψ (α j) (ω j)

/-- Coordinates of a tower `y` in the system `ω` (chosen; `0` if `y` is not a combination). -/
def tateCoord (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (y : ℕ → AlgebraicClosure K₀) : Fin r → PowerSeries Fq :=
  if h : ∃ α, tateComb ψ ω α = y then h.choose else 0

/-- Matrix of `σ` on the Tate basis: `σ ω_j = ∑_{j'} ρ_{j'j} ω_{j'}`. -/
def rhoG (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (j' j : Fin r) : PowerSeries Fq :=
  tateCoord ψ ω (fun b => σ (ω j b)) j'

/-- Cocycle `c(σ)`: coordinates of `σx - x` in the Tate basis. -/
def cocG (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (x : ℕ → AlgebraicClosure K₀) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :
    Fin r → PowerSeries Fq :=
  tateCoord ψ ω (fun b => σ (x b) - x b)

variable {ℓ : ℕ}

/-- Index of the linear coordinates: entries `(λ, j', j)` of the matrices `ρ_λ`. -/
abbrev LinIdx (ψ : Fin ℓ → DrinfeldData Fq K₀) : Type := Σ lam : Fin ℓ, Fin (ψ lam).r × Fin (ψ lam).r

/-- Index of the translation coordinates: entries `(λ, k, j)` of the cocycles `c_{λk}`. -/
abbrev CIdx (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) : Type :=
  Σ lam : Fin ℓ, Fin (nL lam) × Fin (ψ lam).r

/-- Variables: Taylor coordinates `𝒟^{[a]}`, `a < l`, of all linear and translation entries. -/
abbrev GVar (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ) : Type :=
  (LinIdx ψ × Fin l) ⊕ (CIdx ψ nL × Fin l)

/-- The Galois point of `σ`: Taylor coordinates of `ρ_λ(σ)` and `c_{λk}(σ)`. -/
def galPt (ψ : Fin ℓ → DrinfeldData Fq K₀) (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (nL : Fin ℓ → ℕ) (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀) (l : ℕ)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) : GVar ψ nL l → LaurentSeries Fq
  | .inl (⟨lam, j', j⟩, a) => HahnSeries.ofPowerSeries ℤ Fq (hasse a.1 (rhoG (ψ lam) (ω lam) σ j' j))
  | .inr (⟨lam, k, j⟩, a) =>
      HahnSeries.ofPowerSeries ℤ Fq (hasse a.1 (cocG (ψ lam) (ω lam) (x lam k) σ j))

/-- Identity linear part (Taylor coordinates of the identity matrices) and translation part `v`. -/
def idPt (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ)
    (v : CIdx ψ nL × Fin l → LaurentSeries Fq) : GVar ψ nL l → LaurentSeries Fq
  | .inl (⟨_, j', j⟩, a) => if j' = j ∧ a.1 = 0 then 1 else 0
  | .inr i => v i

/-- Taylor image `J_{l-1}(c)` of a translation vector over `O`. -/
def taylorPt {ι : Type*} (l : ℕ) (c : ι → PowerSeries Fq) : ι × Fin l → LaurentSeries Fq :=
  fun p => HahnSeries.ofPowerSeries ℤ Fq (hasse p.2.1 (c p.1))

end Coords

/-! ### Pure algebra leaves -/

/-- **C-Z1 (M). Coefficient extension of vanishing** (proof of Proposition `columns`, "It holds
on their Zariski closure, also after this field extension, by expanding the finitely many
coefficients in a basis"). If every `F`-polynomial vanishing on `S` vanishes on `T`, the same
holds for `E`-polynomials at the image points. Route: choose an `F`-basis `β_s` of the `F`-span of
the (finitely many) coefficients of `Ψ` (`E` as `F`-module via `f`), write `Ψ = ∑ β_s · map f Ψ_s`
with `Ψ_s` over `F`; at an `F`-point `eval (f ∘ s) Ψ = ∑ β_s f(eval s Ψ_s)`, so linear
independence gives `eval s Ψ_s = 0` on `S`, hence on `T`. -/
theorem zariski_extend {F E V : Type*} [Field F] [Field E] (f : F →+* E) (S T : Set (V → F))
    (h : ∀ Φ : MvPolynomial V F, (∀ s ∈ S, MvPolynomial.eval s Φ = 0) →
      ∀ p ∈ T, MvPolynomial.eval p Φ = 0)
    (Ψ : MvPolynomial V E) (hΨ : ∀ s ∈ S, MvPolynomial.eval (f ∘ s) Ψ = 0) :
    ∀ p ∈ T, MvPolynomial.eval (f ∘ p) Ψ = 0 := by
  classical
  letI : Algebra F E := f.toAlgebra
  let b := Module.Basis.ofVectorSpace F E
  let Ψi : Module.Basis.ofVectorSpaceIndex F E → MvPolynomial V F := fun i =>
    ∑ m ∈ Ψ.support, MvPolynomial.monomial m (b.repr (Ψ.coeff m) i)
  have key : ∀ (p : V → F) i, b.repr (MvPolynomial.eval (f ∘ p) Ψ) i =
      MvPolynomial.eval p (Ψi i) := by
    intro p i
    have h1 : MvPolynomial.eval (f ∘ p) Ψ =
        ∑ m ∈ Ψ.support, (m.prod fun n e => p n ^ e) • Ψ.coeff m := by
      rw [MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, mul_comm]
      congr 1
      simp only [Finsupp.prod, map_prod, map_pow, Function.comp]
      rfl
    rw [h1, map_sum]
    simp only [map_smul, Finset.sum_apply', Finsupp.smul_apply,
      smul_eq_mul, Ψi, map_sum, MvPolynomial.eval_monomial]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hS : ∀ i, ∀ s ∈ S, MvPolynomial.eval s (Ψi i) = 0 := by
    intro i s hs
    rw [← key, hΨ s hs, map_zero, Finsupp.zero_apply]
  intro p hp
  apply b.repr.injective
  ext i
  rw [key, map_zero, Finsupp.zero_apply]
  exact h (Ψi i) (hS i) p hp

/-- **C-Z2 (S).** A polynomial over `E` vanishing at all points with coordinates in the image of
an infinite field `F` is zero (`MvPolynomial.funext_set`). -/
theorem eq_zero_of_eval_range {F E V : Type*} [Field F] [Infinite F] [Field E] (f : F →+* E)
    (Ψ : MvPolynomial V E) (h : ∀ v : V → F, MvPolynomial.eval (f ∘ v) Ψ = 0) : Ψ = 0 := by
  have hinf : ∀ _ : V, (Set.range f).Infinite := fun _ => Set.infinite_range_of_injective f.injective
  refine MvPolynomial.funext_set (fun _ => Set.range f) hinf fun x hx => ?_
  have hx' : ∀ i, ∃ y, f y = x i := fun i => hx i (Set.mem_univ i)
  choose y hy using hx'
  have : x = f ∘ y := funext fun i => (hy i).symm
  rw [this, h y, map_zero]

/-- **C-D1 (S-M). Translations fill the columns** (proof of Proposition `columns`, "Since `J(U_ψ)`
is invertible, these translations fill all argument columns"). An invertible affine substitution
of a nonzero polynomial is nonzero. Route: compose with the inverse substitution
(`MvPolynomial.bind₁` is functorial, `bind₁_bind₁`); the composite is the identity. -/
theorem affine_subst_ne_zero {E κ : Type*} [Field E] [Fintype κ] [DecidableEq κ]
    (Φ : MvPolynomial κ E) (hΦ : Φ ≠ 0) (X0 : κ → E) (L : Matrix κ κ E) (hL : IsUnit L.det) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (X0 i) +
      ∑ j, MvPolynomial.C (L i j) * MvPolynomial.X j) Φ ≠ 0 := by
  classical
  intro h
  apply hΦ
  set Linv := L⁻¹
  let g : κ → MvPolynomial κ E := fun i =>
    ∑ j, MvPolynomial.C (Linv i j) * (MvPolynomial.X j - MvPolynomial.C (X0 j))
  have key : ∀ i, MvPolynomial.bind₁ g (MvPolynomial.C (X0 i) +
      ∑ j, MvPolynomial.C (L i j) * MvPolynomial.X j) = MvPolynomial.X i := by
    intro i
    simp only [map_add, map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
      g]
    have h2 : ∑ j, MvPolynomial.C (L i j) * ∑ k, MvPolynomial.C (Linv j k) *
        (MvPolynomial.X k - MvPolynomial.C (X0 k)) =
        ∑ k, MvPolynomial.C ((L * Linv) i k) * (MvPolynomial.X k - MvPolynomial.C (X0 k)) := by
      simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc,
        ← map_mul]
      rw [Finset.sum_comm]
    rw [h2, Matrix.mul_nonsing_inv L hL]
    simp [Matrix.one_apply]
  have h3 := congrArg (MvPolynomial.bind₁ g) h
  rw [map_zero, MvPolynomial.bind₁_bind₁] at h3
  rwa [show (fun i => MvPolynomial.bind₁ g (MvPolynomial.C (X0 i) +
      ∑ j, MvPolynomial.C (L i j) * MvPolynomial.X j)) = MvPolynomial.X from funext key,
    MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h3

/-- Hasse derivatives are additive over finite sums. -/
theorem hasse_sum {R ι : Type*} [CommRing R] (a : ℕ) (s : Finset ι) (f : ι → PowerSeries R) :
    hasse a (∑ e ∈ s, f e) = ∑ e ∈ s, hasse a (f e) := by
  ext n
  simp [hasse, PowerSeries.coeff_mk, map_sum, Finset.mul_sum]

theorem hasse_zero' {R : Type*} [CommRing R] (f : PowerSeries R) : hasse 0 f = f := by
  ext n
  simp [hasse, PowerSeries.coeff_mk]

theorem hasse_X_pow_of_lt {R : Type*} [CommRing R] {a e : ℕ} (h : e < a) :
    hasse a (PowerSeries.X ^ e : PowerSeries R) = 0 := by
  ext n
  simp only [hasse, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_zero]
  rw [if_neg (by omega), mul_zero]

theorem hasse_X_pow_self {R : Type*} [CommRing R] (a : ℕ) :
    hasse a (PowerSeries.X ^ a : PowerSeries R) = 1 := by
  ext n
  simp only [hasse, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg (by omega), if_neg hn, mul_zero]

/-- In characteristic `p`, `binom(m, j) = 0` for `P = p^k ∣ m` and `0 < j < P`. -/
theorem choose_mul_pow_char_eq_zero {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k s j : ℕ) (hj0 : 0 < j) (hjP : j < p ^ k) : ((s * p ^ k).choose j : R) = 0 := by
  have hP : 0 < p ^ k := pos_of_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [← Polynomial.coeff_X_add_one_pow R, mul_comm, pow_mul, add_pow_char_pow, one_pow,
    show ((Polynomial.X : Polynomial R) ^ p ^ k + 1) ^ s =
      Polynomial.expand R (p ^ k) ((Polynomial.X + 1) ^ s) by simp,
    Polynomial.coeff_expand hP, if_neg]
  exact Nat.not_dvd_of_pos_of_lt hj0 hjP

/-- Series supported on multiples of `P = p^k` have vanishing Hasse derivatives of orders
`0 < j < P`. -/
theorem hasse_eq_zero_of_supp {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (f : PowerSeries R) (hf : ∀ n, ¬ p ^ k ∣ n → PowerSeries.coeff n f = 0)
    (j : ℕ) (hj0 : 0 < j) (hjP : j < p ^ k) : hasse j f = 0 := by
  ext n
  simp only [hasse, PowerSeries.coeff_mk, map_zero]
  by_cases hd : p ^ k ∣ n + j
  · obtain ⟨s, hs⟩ := hd
    rw [hs, mul_comm (p ^ k) s, choose_mul_pow_char_eq_zero p k s j hj0 hjP, zero_mul]
  · rw [hf _ hd, mul_zero]

theorem hasse_X_pow_mul_of_supp {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (f : PowerSeries R) (hf : ∀ n, ¬ p ^ k ∣ n → PowerSeries.coeff n f = 0)
    (a e : ℕ) (ha : a < p ^ k) :
    hasse a (PowerSeries.X ^ e * f) = hasse a (PowerSeries.X ^ e) * f := by
  rw [hasse_mul, Finset.sum_range_succ, Nat.sub_self, hasse_zero', Finset.sum_eq_zero, zero_add]
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hasse_eq_zero_of_supp p k f hf (a - i) (by omega) (by omega), mul_zero]

/-- **C-T (M). Taylor density** (§`sec:galois`, "Taylor expansions of Galois matrices", first
paragraph). A polynomial over `K_T` in the Taylor coordinates `𝒟^{[a]} c_i`, `a < l`, vanishing on
the Taylor images of `t^b O^ι` vanishes identically. Route (preprint): choose a power `P ≥ l` of
`p`; for `c_i = ∑_{e<l} t^e u_{ie}` with `u_{ie} ∈ t^{bP} 𝔽_q⟦t^P⟧` one has `𝒟^{[a]} u = 0` for
`0 < a < P`, so the coordinates are `∑_e binom(e, a) t^{e-a} u_{ie}`, an invertible triangular
change of the `u_{ie}` over `K_T`; a polynomial vanishing on a product of infinite sets is zero
(`MvPolynomial.funext_set`). -/
theorem taylor_density {ι : Type*} [Finite ι] (l b : ℕ)
    (Ψ : MvPolynomial (ι × Fin l) (LaurentSeries Fq))
    (h : ∀ c : ι → PowerSeries Fq, (∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0) →
      MvPolynomial.eval (taylorPt l c) Ψ = 0) :
    ∀ v, MvPolynomial.eval v Ψ = 0 := by
  classical
  have := Fintype.ofFinite ι
  set p := ringChar Fq
  haveI : CharP Fq p := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) p
  haveI : Fact p.Prime := ⟨hp⟩
  set P := p ^ l with hPdef
  have hlP : l < P := Nat.lt_pow_self hp.one_lt
  have hP0 : 0 < P := by omega
  -- the infinite set of admissible coordinates
  let S : Set (PowerSeries Fq) := {f | (∀ n, ¬ P ∣ n → PowerSeries.coeff n f = 0) ∧
    ∀ m < b * P, PowerSeries.coeff m f = 0}
  let T : Set (LaurentSeries Fq) := HahnSeries.ofPowerSeries ℤ Fq '' S
  have hT : T.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ =>
      HahnSeries.ofPowerSeries ℤ Fq (PowerSeries.X ^ ((b + m) * P))) ?_ ?_
    · intro m m' hmm
      have h1 := HahnSeries.ofPowerSeries_injective hmm
      have h2 := congrArg (PowerSeries.coeff ((b + m) * P)) h1
      simp only [PowerSeries.coeff_X_pow, if_true] at h2
      by_contra hne
      rw [if_neg] at h2
      · exact one_ne_zero h2
      · intro h3
        exact hne (by have := Nat.eq_of_mul_eq_mul_right hP0 h3; omega)
    · intro m
      refine ⟨_, ⟨fun n hn => ?_, fun n hn => ?_⟩, rfl⟩
      · rw [PowerSeries.coeff_X_pow, if_neg]
        rintro rfl; exact hn (Dvd.intro_left _ rfl)
      · rw [PowerSeries.coeff_X_pow, if_neg]
        intro h3; subst h3
        have : b * P ≤ (b + m) * P := Nat.mul_le_mul_right _ (by omega)
        omega
  -- the triangular matrix
  let L : Matrix (ι × Fin l) (ι × Fin l) (LaurentSeries Fq) := fun j j' =>
    if j.1 = j'.1 then HahnSeries.ofPowerSeries ℤ Fq (hasse j.2.1 (PowerSeries.X ^ j'.2.1)) else 0
  have hL : IsUnit L.det := by
    have htri : L.BlockTriangular (fun j => j.2) := by
      intro j j' hlt
      simp only [L]
      split_ifs
      · rw [hasse_X_pow_of_lt hlt, map_zero]
      · rfl
    rw [htri.det_fintype]
    have hblk : ∀ a : Fin l, L.toSquareBlock (fun j => j.2) a = 1 := by
      intro a
      refine Matrix.ext fun ⟨j, hj⟩ ⟨j', hj'⟩ => ?_
      rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
      simp only [Subtype.mk.injEq] at hj hj' ⊢
      show (if j.1 = j'.1 then HahnSeries.ofPowerSeries ℤ Fq (hasse j.2.1 (PowerSeries.X ^ j'.2.1))
        else 0) = _
      rw [hj, hj', hasse_X_pow_self]
      by_cases hjj : j.1 = j'.1
      · rw [if_pos hjj, if_pos (Prod.ext hjj (hj.trans hj'.symm)), map_one]
      · rw [if_neg hjj, if_neg (fun h' => hjj (congrArg Prod.fst h'))]
    simp [hblk]
  by_contra hne
  push Not at hne
  obtain ⟨v, hv⟩ := hne
  have hΨ : Ψ ≠ 0 := by rintro rfl; simp at hv
  apply affine_subst_ne_zero Ψ hΨ 0 L hL
  refine MvPolynomial.funext_set (fun _ => T) (fun _ => hT) fun u hu => ?_
  have hu' : ∀ j, ∃ f ∈ S, HahnSeries.ofPowerSeries ℤ Fq f = u j := fun j => hu j (Set.mem_univ j)
  choose f hfS hfu using hu'
  let c : ι → PowerSeries Fq := fun i => ∑ e : Fin l, PowerSeries.X ^ e.1 * f (i, e)
  have hc : ∀ i, ∀ m < b, PowerSeries.coeff m (c i) = 0 := by
    intro i m hm
    simp only [c, map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · have : b ≤ b * P := Nat.le_mul_of_pos_right _ hP0
      exact (hfS (i, e)).2 _ (by omega)
    · rfl
  have key : taylorPt l c = fun j => ∑ j', L j j' * u j' := by
    funext ⟨i, a⟩
    simp only [taylorPt, c, hasse_sum]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [L, if_true, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hasse_X_pow_mul_of_supp p l _ (hfS (i, e)).1 a e (by omega), map_mul, hfu]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun e _ => ?_
      simp only [L, if_neg (Ne.symm hi'), zero_mul]
    · simp
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, map_zero]
  have := h c hc
  rw [key] at this
  show MvPolynomial.eval _ Ψ = 0
  convert this using 3
  funext j
  simp [MvPolynomial.eval_X]

/-- **C-B (M). Descent of a linear relation** (proof of Proposition `columns`, "We detail the
descent"). A vector `y` over `L̄` in the kernel of a system of linear equations (any number of rows)
on which a linear map `φ` does not vanish can be replaced by such a vector with coordinates in a
finite extension `K₁ ⊆ L̄` of `K₀`. Route: finitely many rows span the row space
(`Module.Finite`/Noetherian `L̄^n`); their entries generate a finite extension `K₁` (`L̄/K₀`
algebraic); the solution space of the finite system over `L̄` is spanned by vectors over `K₁`
(row reduction commutes with the field extension: `LinearMap.ker` and base change); if `φ`
vanished on all of them it would vanish on `y`. -/
theorem descent_kernel {K₀ Lb E : Type*} [Field K₀] [Field Lb] [Algebra K₀ Lb]
    [Algebra.IsAlgebraic K₀ Lb] [AddCommGroup E] [Module Lb E] {n : ℕ} {ρ : Type*}
    (A : ρ → Fin n → Lb) (φ : (Fin n → Lb) →ₗ[Lb] E) (y : Fin n → Lb)
    (hy : ∀ m, ∑ i, A m i * y i = 0) (hφ : φ y ≠ 0) :
    ∃ K₁ : IntermediateField K₀ Lb, FiniteDimensional K₀ K₁ ∧
      ∃ y' : Fin n → Lb, (∀ i, y' i ∈ K₁) ∧ (∀ m, ∑ i, A m i * y' i = 0) ∧ φ y' ≠ 0 := by
  classical
  obtain ⟨s', hs'sub, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := Lb) (Set.range A)).1 (IsNoetherian.noetherian _)
  let S : Set Lb := ⋃ v ∈ (s' : Set (Fin n → Lb)), Set.range v
  have hSfin : S.Finite := Set.Finite.biUnion s'.finite_toSet fun v _ => Set.finite_range v
  haveI : Finite S := hSfin.to_subtype
  let K₁ := IntermediateField.adjoin K₀ S
  have hfd : FiniteDimensional K₀ K₁ := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hrowK : ∀ v ∈ s', ∀ i, v i ∈ K₁ := fun v hv i =>
    IntermediateField.subset_adjoin K₀ S (Set.mem_biUnion hv ⟨i, rfl⟩)
  -- the evaluation functional `r ↦ ∑ r_i z_i`
  let ev : (Fin n → Lb) → (Fin n → Lb) →ₗ[Lb] Lb := fun z =>
    ∑ i, z i • LinearMap.proj (R := Lb) (φ := fun _ : Fin n => Lb) i
  have hev : ∀ z r, ev z r = ∑ i, r i * z i := by
    intro z r
    simp [ev, mul_comm]
  have hall : ∀ z : Fin n → Lb, (∀ v ∈ s', ∑ i, v i * z i = 0) → ∀ m, ∑ i, A m i * z i = 0 := by
    intro z hz m
    have hle : Submodule.span Lb (s' : Set (Fin n → Lb)) ≤ LinearMap.ker (ev z) :=
      Submodule.span_le.2 fun v hv => by
        rw [SetLike.mem_coe, LinearMap.mem_ker, hev]; exact hz v hv
    have hm : A m ∈ Submodule.span Lb (s' : Set (Fin n → Lb)) :=
      hspan ▸ Submodule.subset_span ⟨m, rfl⟩
    have := hle hm
    rwa [LinearMap.mem_ker, hev] at this
  let b := Module.Basis.ofVectorSpace K₁ Lb
  let yk : Module.Basis.ofVectorSpaceIndex K₁ Lb → Fin n → Lb := fun k i => (b.repr (y i) k : Lb)
  have hyk : ∀ k, ∀ v ∈ s', ∑ i, v i * yk k i = 0 := by
    intro k v hv
    obtain ⟨m, rfl⟩ := hs'sub hv
    let v' : Fin n → K₁ := fun i => ⟨A m i, hrowK _ hv i⟩
    have h1 : ∑ i, A m i * y i = ∑ i, v' i • y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]; rfl
    have h2 := congrArg (fun z => b.repr z k) ((hy m).symm.trans h1)
    simp only [map_zero, Finsupp.zero_apply, map_sum, map_smul, Finset.sum_apply',
      Finsupp.smul_apply, smul_eq_mul] at h2
    have h3 : ∑ i, A m i * yk k i = ((∑ i, v' i * b.repr (y i) k : K₁) : Lb) := by
      push_cast; rfl
    rw [h3, ← h2]; rfl
  have hyeq : ∀ i, y i = ∑ k ∈ Finset.univ.biUnion (fun i => (b.repr (y i)).support),
      b k * yk k i := by
    intro i
    conv_lhs => rw [← b.linearCombination_repr (y i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (y i))
      (s := Finset.univ.biUnion fun i => (b.repr (y i)).support)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hk⟩)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, mul_comm]; rfl
    · intro k _; exact zero_smul _ _
  have hyeq' : y = ∑ k ∈ Finset.univ.biUnion (fun i => (b.repr (y i)).support), b k • yk k := by
    funext i
    rw [hyeq i, Finset.sum_apply]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, φ (yk k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hφ
    rw [hyeq', map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hcon k, smul_zero]
  exact ⟨K₁, hfd, yk k, fun i => (b.repr (y i) k).2, hall _ (hyk k), hk⟩

/-- "Zero or of total degree `< M`" is closed under addition. -/
theorem amv_bound_add {Ω κ : Type*} [Field Ω] {a b : MvPolynomial κ Ω} {M : ℕ}
    (ha : a = 0 ∨ a.totalDegree + 1 ≤ M) (hb : b = 0 ∨ b.totalDegree + 1 ≤ M) :
    a + b = 0 ∨ (a + b).totalDegree + 1 ≤ M := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · simpa using Or.inr ha
  right
  have := MvPolynomial.totalDegree_add a b
  have := max_le_iff.2 ⟨ha, hb⟩
  omega

theorem amv_bound_mul {Ω κ : Type*} [Field Ω] {a b : MvPolynomial κ Ω} {M M' : ℕ}
    (ha : a = 0 ∨ a.totalDegree + 1 ≤ M) (hb : b.totalDegree ≤ M') :
    a * b = 0 ∨ (a * b).totalDegree + 1 ≤ M + M' := by
  rcases ha with rfl | ha
  · simp
  right
  have := MvPolynomial.totalDegree_mul a b
  omega

theorem amv_bound_mono {Ω κ : Type*} [Field Ω] {a : MvPolynomial κ Ω} {M M' : ℕ}
    (ha : a = 0 ∨ a.totalDegree + 1 ≤ M) (h : M ≤ M') : a = 0 ∨ a.totalDegree + 1 ≤ M' :=
  ha.imp id fun h' => h'.trans h

theorem amv_totalDegree_X_add_C {Ω κ : Type*} [Field Ω] (i : κ) (c : Ω) :
    (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial κ Ω).totalDegree ≤ 1 := by
  have := MvPolynomial.totalDegree_add (MvPolynomial.X i : MvPolynomial κ Ω) (MvPolynomial.C c)
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at this
  omega

theorem amv_pow {Ω κ : Type*} [Field Ω] (i : κ) (c : Ω) (n : ℕ) :
    ((MvPolynomial.X i + MvPolynomial.C c) ^ n - MvPolynomial.X i ^ n : MvPolynomial κ Ω) = 0 ∨
      ((MvPolynomial.X i + MvPolynomial.C c) ^ n - MvPolynomial.X i ^ n :
        MvPolynomial κ Ω).totalDegree + 1 ≤ n := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    have e : ((MvPolynomial.X i + MvPolynomial.C c) ^ (n + 1) - MvPolynomial.X i ^ (n + 1) :
        MvPolynomial κ Ω) = ((MvPolynomial.X i + MvPolynomial.C c) ^ n - MvPolynomial.X i ^ n) *
          (MvPolynomial.X i + MvPolynomial.C c) + MvPolynomial.C c * MvPolynomial.X i ^ n := by
      ring
    rw [e]
    refine amv_bound_add (amv_bound_mul ih (amv_totalDegree_X_add_C i c)) (Or.inr ?_)
    have := MvPolynomial.totalDegree_mul (MvPolynomial.C c : MvPolynomial κ Ω) (MvPolynomial.X i ^ n)
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow] at this
    omega

theorem amv_prod {Ω κ : Type*} [Field Ω] (u : κ → Ω) (m : κ → ℕ) (s : Finset κ) :
    (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (u i)) ^ m i -
      ∏ i ∈ s, MvPolynomial.X i ^ m i : MvPolynomial κ Ω) = 0 ∨
    (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (u i)) ^ m i -
      ∏ i ∈ s, MvPolynomial.X i ^ m i : MvPolynomial κ Ω).totalDegree + 1 ≤ ∑ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    set F := ∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (u i) : MvPolynomial κ Ω) ^ m i
    set G := ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial κ Ω) ^ m i
    have hF : F.totalDegree ≤ ∑ i ∈ s, m i := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have := amv_totalDegree_X_add_C (Ω := Ω) i (u i)
      nlinarith
    have e : (MvPolynomial.X j + MvPolynomial.C (u j)) ^ m j * F - MvPolynomial.X j ^ m j * G =
        ((MvPolynomial.X j + MvPolynomial.C (u j)) ^ m j - MvPolynomial.X j ^ m j) * F +
          (F - G) * MvPolynomial.X j ^ m j := by ring
    rw [e]
    refine amv_bound_add (amv_bound_mul (amv_pow j (u j) (m j)) hF)
      (amv_bound_mono (amv_bound_mul ih (MvPolynomial.totalDegree_X_pow j (m j)).le) (by omega))

/-- Shifting the variables lowers the total degree of `P(X + u) - P(X)`. -/
theorem amv_shift {Ω κ : Type*} [Field Ω] (P : MvPolynomial κ Ω) (u : κ → Ω) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) P - P = 0 ∨
      (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) P - P).totalDegree + 1
        ≤ P.totalDegree := by
  classical
  have hsum : MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) P - P =
      ∑ m ∈ P.support, (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (u i))
        (MvPolynomial.monomial m (P.coeff m)) - MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_sub_distrib]
  rw [hsum]
  refine Finset.sum_induction _ (fun x : MvPolynomial κ Ω => x = 0 ∨ x.totalDegree + 1 ≤ P.totalDegree)
    (fun a b ha hb => amv_bound_add ha hb) (Or.inl rfl) fun m hm => ?_
  rw [MvPolynomial.bind₁_monomial, MvPolynomial.monomial_eq, Finsupp.prod, ← mul_sub, mul_comm]
  refine amv_bound_mono (amv_bound_mul (amv_prod u m m.support) (MvPolynomial.totalDegree_C _).le) ?_
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum] using this

/-- **C-P1 (M). Minimal vanishing polynomials of additive subgroups are additive** (proof of
Proposition `translate`, third paragraph). Route: `P(X + u) - P(X)` has smaller degree and
vanishes on `U` for `u ∈ U`, hence is `0`; each coefficient (in `X`) of a positive-degree monomial
of `P(X + Y) - P(X) - P(Y)` is a polynomial in `Y` of smaller degree vanishing on `U`, hence `0`;
the constant term is `-P(0) = 0`. (Formalized: for fixed `z`, `P(Y + z) - P(Y) - P(z)` has degree
`< deg P` and vanishes on `U`.) -/
theorem additive_of_min_vanish {Ω κ : Type*} [Field Ω] (U : AddSubgroup (κ → Ω))
    (P : MvPolynomial κ Ω) (hP : P ≠ 0) (hvan : ∀ u ∈ U, MvPolynomial.eval u P = 0)
    (hmin : ∀ Q : MvPolynomial κ Ω, Q ≠ 0 → (∀ u ∈ U, MvPolynomial.eval u Q = 0) →
      P.totalDegree ≤ Q.totalDegree) :
    ∀ y z : κ → Ω, MvPolynomial.eval (y + z) P = MvPolynomial.eval y P + MvPolynomial.eval z P := by
  classical
  have hd : 1 ≤ P.totalDegree := by
    by_contra h0
    have h1 : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega)
    have h2 := hvan 0 U.zero_mem
    rw [h1, MvPolynomial.eval_C] at h2
    exact hP (by rw [h1, h2, map_zero])
  have hmin' : ∀ Q : MvPolynomial κ Ω, (∀ u ∈ U, MvPolynomial.eval u Q = 0) →
      (Q = 0 ∨ Q.totalDegree + 1 ≤ P.totalDegree) → Q = 0 := by
    intro Q hQ h
    rcases h with h | h
    · exact h
    · by_contra hne
      have := hmin Q hne hQ
      omega
  have heval : ∀ x y : κ → Ω, MvPolynomial.eval y
      (MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (x i)) P) =
        MvPolynomial.eval (y + x) P := by
    intro x y
    rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    show MvPolynomial.eval _ P = _
    congr 2
    funext i
    simp
  have hper : ∀ u ∈ U, ∀ x, MvPolynomial.eval (x + u) P = MvPolynomial.eval x P := by
    intro u hu x
    have h := hmin' _ (fun v hv => by
      rw [map_sub, heval, hvan _ (U.add_mem hv hu), hvan v hv, sub_zero]) (amv_shift P u)
    have := congrArg (MvPolynomial.eval x) h
    rwa [map_sub, heval, map_zero, sub_eq_zero] at this
  intro y z
  have hH : MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (z i)) P - P +
      MvPolynomial.C (-MvPolynomial.eval z P) = 0 := by
    refine hmin' _ (fun u hu => ?_) (amv_bound_add (amv_shift P z) (Or.inr ?_))
    · rw [map_add, map_sub, heval, MvPolynomial.eval_C, hvan u hu, add_comm u z, hper u hu]
      ring
    · rw [MvPolynomial.totalDegree_C]; omega
  have := congrArg (MvPolynomial.eval y) hH
  rw [map_add, map_sub, heval, MvPolynomial.eval_C, map_zero] at this
  linear_combination this

/-! ### Tate modules and the Galois identities -/

section Galois

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- **C-G1 (S).** Galois conjugates of Tate towers are Tate towers (as in `galois_tower`). -/
theorem tateTower_galois (ψ : DrinfeldData Fq K₀) (y : ℕ → AlgebraicClosure K₀)
    (hy : y ∈ TateTower (AlgebraicClosure K₀) ψ)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :
    (fun b => σ (y b)) ∈ TateTower (AlgebraicClosure K₀) ψ := by
  have hev : ∀ z : AlgebraicClosure K₀, evalAdd (Fintype.card Fq) ψ.phiCoeffsG z =
      ∑ i ∈ Finset.range (ψ.r + 1),
        algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG i) * z ^ (Fintype.card Fq ^ i) := by
    intro z
    unfold evalAdd
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hi
    have h0 : ψ.phiCoeffsG i = 0 := by
      have hi0 : i ≠ 0 := by omega
      simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
      exact ψ.κ_supp i (Or.inr (by omega))
    rw [h0, map_zero, zero_mul]
  have hσ : ∀ z, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (σ z) =
      σ (evalAdd (Fintype.card Fq) ψ.phiCoeffsG z) := by
    intro z
    rw [hev, hev, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AlgEquiv.commutes]
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd (Fintype.card Fq) ψ.phiCoeffsG (σ (y 0)) = 0
    rw [hσ, hy.1, map_zero]
  · show evalAdd (Fintype.card Fq) ψ.phiCoeffsG (σ (y (b + 1))) = σ (y b)
    rw [hσ, hy.2 b]

/-- `ψ_T(z)` on `L̄` as a finite sum (as `kum_evalAdd_eq` in `PhaseCKummer.lean`). -/
theorem tr_evalAdd_eq (ψ : DrinfeldData Fq K₀) (z : AlgebraicClosure K₀) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG z =
      ∑ i ∈ Finset.range (ψ.r + 1),
        algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG i) * z ^ (Fintype.card Fq ^ i) := by
  unfold evalAdd
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  apply hi
  have h0 : ψ.phiCoeffsG i = 0 := by
    have hi0 : i ≠ 0 := by omega
    simp only [DrinfeldData.phiCoeffsG, hi0, ite_false]
    exact ψ.κ_supp i (Or.inr (by omega))
  rw [h0, map_zero, zero_mul]

/-- `ψ_T` as an additive endomorphism of `L̄`. -/
def trHom (ψ : DrinfeldData Fq K₀) : AlgebraicClosure K₀ →+ AlgebraicClosure K₀ :=
  AddMonoidHom.mk' (fun z => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z) fun u v => by
    have : CharP Fq (ringChar Fq) := ringChar.charP Fq
    obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
    have : Fact (ringChar Fq).Prime := ⟨hp⟩
    have : CharP (AlgebraicClosure K₀) (ringChar Fq) :=
      charP_of_injective_ringHom (fqMap (Fq := Fq) K₀).injective _
    simp only [tr_evalAdd_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcard, ← pow_mul, add_pow_char_pow, mul_add]

theorem trHom_apply (ψ : DrinfeldData Fq K₀) (z : AlgebraicClosure K₀) :
    trHom ψ z = evalAdd (Fintype.card Fq) ψ.phiCoeffsG z := rfl

/-- `ψ_T` is `𝔽_q`-linear. -/
theorem tr_evalAdd_smul (ψ : DrinfeldData Fq K₀) (a : Fq) (z : AlgebraicClosure K₀) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (fqMap K₀ a * z) =
      fqMap K₀ a * evalAdd (Fintype.card Fq) ψ.phiCoeffsG z := by
  rw [tr_evalAdd_eq, tr_evalAdd_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, FiniteField.pow_card_pow]
  ring

/-- `ψ_T` of an `𝔽_q`-combination. -/
theorem tr_evalAdd_comb (ψ : DrinfeldData Fq K₀) {r : ℕ} (a : Fin r → Fq)
    (w : Fin r → AlgebraicClosure K₀) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (∑ j, fqMap K₀ (a j) * w j) =
      ∑ j, fqMap K₀ (a j) * evalAdd (Fintype.card Fq) ψ.phiCoeffsG (w j) := by
  rw [← trHom_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => tr_evalAdd_smul ψ (a j) (w j)

/-- Subtracting an `𝔽_q`-combination of towers from a tower gives a tower. -/
theorem tr_tower_sub_comb (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ) (a : Fin r → Fq)
    (y : ℕ → AlgebraicClosure K₀) (hy : y ∈ TateTower (AlgebraicClosure K₀) ψ) :
    (fun b => y b - ∑ j, fqMap K₀ (a j) * ω j b) ∈ TateTower (AlgebraicClosure K₀) ψ := by
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (y 0 - ∑ j, fqMap K₀ (a j) * ω j 0) = 0
    rw [← trHom_apply, map_sub, trHom_apply, trHom_apply, tr_evalAdd_comb, hy.1]
    simp [(hω _).1]
  · show evalAdd _ _ (y (b + 1) - ∑ j, fqMap K₀ (a j) * ω j (b + 1)) = _
    rw [← trHom_apply, map_sub, trHom_apply, trHom_apply, tr_evalAdd_comb, hy.2]
    simp [(hω _).2]

/-- The level-`0` points of an `𝔽_q`-independent system of `r` towers span `ker ψ_T`
(`ker ψ_T` has at most `q^r` elements). -/
theorem tr_ker_span (ψ : DrinfeldData Fq K₀) (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (z : AlgebraicClosure K₀) (hz : evalAdd (Fintype.card Fq) ψ.phiCoeffsG z = 0) :
    ∃ a : Fin ψ.r → Fq, z = ∑ j, fqMap K₀ (a j) * ω j 0 := by
  classical
  set q := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  let Pφ : Polynomial (AlgebraicClosure K₀) := ∑ i ∈ Finset.range (ψ.r + 1),
    Polynomial.C (algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG i)) * Polynomial.X ^ (q ^ i)
  have hPeval : ∀ w, Pφ.eval w = evalAdd q ψ.phiCoeffsG w := by
    intro w
    rw [tr_evalAdd_eq]
    simp only [Pφ, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
    simp [hqdef]
  have hP0 : Pφ ≠ 0 := by
    intro h
    have hc : Pφ.coeff (q ^ ψ.r) = algebraMap K₀ (AlgebraicClosure K₀) (ψ.κ ψ.r) := by
      simp only [Pφ, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ψ.r]
      · simp [DrinfeldData.phiCoeffsG, ψ.r_pos.ne']
      · intro i _ hi
        have hne : q ^ ψ.r ≠ q ^ i := fun h' =>
          hi (Nat.pow_right_injective (by omega : 2 ≤ q) h'.symm)
        simp [hne]
      · simp
    rw [h, Polynomial.coeff_zero] at hc
    exact ψ.κ_top ((algebraMap K₀ (AlgebraicClosure K₀)).injective (by rw [← hc, map_zero]))
  have hdeg : Pφ.natDegree ≤ q ^ ψ.r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.pow_le_pow_right (by omega) (by simp at hi; omega)
  let f : (Fin ψ.r → Fq) → AlgebraicClosure K₀ := fun a => ∑ j, fqMap K₀ (a j) * ω j 0
  have hf : Function.Injective f := by
    intro a a' h
    have h0 : ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
        (algebraMap Fq (RatFunc Fq) ((a - a') j)) * ω j 0 = 0 := by
      have : f a - f a' = 0 := sub_eq_zero.2 h
      rw [← this]
      simp only [f, ← Finset.sum_sub_distrib, Pi.sub_apply, map_sub, sub_mul]
      rfl
    exact sub_eq_zero.1 (hωb _ h0)
  let Z := Finset.univ.image f
  have hZ : Z.card = q ^ ψ.r := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hsub : Z ⊆ Pφ.roots.toFinset := by
    intro w hw
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hPeval,
      tr_evalAdd_comb]
    simp [(hω _).1]
  have heq : Z = Pφ.roots.toFinset := Finset.eq_of_subset_of_card_le hsub
    (by rw [hZ]; exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg))
  have hzZ : z ∈ Z := by
    rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hPeval]
    exact hz
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hzZ
  exact ⟨a, ha.symm⟩

/-- **C-G2 (M). Tate bases span** (§`sec:galois`, `T_T ψ` free of rank `n` over `O`). A system of
`r` Tate towers with `𝔽_q`-independent level-`0` points is an `O`-basis: every Tate tower is an
`O`-combination. Route: Nakayama level by level: `ker ψ_T` has `q^r` elements (separable), so the
`ω_j 0` are an `𝔽_q`-basis of it; for a tower `y` choose `a_0` with `y_0 = ∑ a_{0j} ω_{j0}`; then
`y - ∑ a_{0j} ω_j` vanishes at level `0`, so it is `T · y'` (shift) with `y'` a Tate tower; the
coefficients converge `t`-adically (`actPS` only uses finitely many coefficients per level). -/
theorem tate_repr (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (y : ℕ → AlgebraicClosure K₀) (hy : y ∈ TateTower (AlgebraicClosure K₀) ψ) :
    ∃ α : Fin ψ.r → PowerSeries Fq, tateComb ψ ω α = y := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : (ℕ → AlgebraicClosure K₀) → (Fin ψ.r → Fq),
      ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, z 0 = ∑ j, fqMap K₀ (A z j) * ω j 0 := by
    refine ⟨fun z => if h : ∃ a : Fin ψ.r → Fq, z 0 = ∑ j, fqMap K₀ (a j) * ω j 0
      then h.choose else 0, fun z hz => ?_⟩
    have h := tr_ker_span ψ ω hω hωb (z 0) hz.1
    simp only [dif_pos h]
    exact h.choose_spec
  obtain ⟨step, hstepdef⟩ : ∃ step : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
      ∀ z b, step z b = z (b + 1) - ∑ j, fqMap K₀ (A z j) * ω j (b + 1) :=
    ⟨fun z b => z (b + 1) - ∑ j, fqMap K₀ (A z j) * ω j (b + 1), fun _ _ => rfl⟩
  have hstep : ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, step z ∈ TateTower (AlgebraicClosure K₀) ψ := by
    intro z hz
    have hw := tr_tower_sub_comb ψ ω hω (A z) z hz
    have hfun : step z = fun b => (fun b => z b - ∑ j, fqMap K₀ (A z j) * ω j b) (b + 1) :=
      funext fun b => hstepdef z b
    rw [hfun]
    refine ⟨?_, fun b => hw.2 (b + 1)⟩
    rw [hw.2 0]
    show z 0 - _ = 0
    rw [← hA z hz, sub_self]
  obtain ⟨zs, hzs0, hzs1⟩ : ∃ zs : ℕ → ℕ → AlgebraicClosure K₀,
      zs 0 = y ∧ ∀ n, zs (n + 1) = step (zs n) :=
    ⟨fun n => step^[n] y, rfl, fun n => Function.iterate_succ_apply' _ _ _⟩
  have hzs : ∀ n, zs n ∈ TateTower (AlgebraicClosure K₀) ψ := by
    intro n
    induction n with
    | zero => rw [hzs0]; exact hy
    | succ n ih => rw [hzs1]; exact hstep _ ih
  have claim : ∀ b n, zs n b =
      ∑ j, ∑ i ∈ Finset.range (b + 1), fqMap K₀ (A (zs (n + i)) j) * ω j (b - i) := by
    intro b
    induction b with
    | zero =>
      intro n
      simpa using hA _ (hzs n)
    | succ b ih =>
      intro n
      have h1 : zs n (b + 1) = zs (n + 1) b + ∑ j, fqMap K₀ (A (zs n) j) * ω j (b + 1) := by
        rw [hzs1, hstepdef, sub_add_cancel]
      rw [h1, ih (n + 1), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ' _ (b + 1), Nat.add_zero, Nat.sub_zero]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
      rw [show n + 1 + i = n + (i + 1) by omega, show b - i = b + 1 - (i + 1) by omega]
  have hit : ∀ z ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ j b, j ≤ b →
      (fun w : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG w)^[j] (z b) =
        z (b - j) := by
    intro z hz j
    induction j with
    | zero => intro b _; rfl
    | succ j ih =>
      intro b hjb
      rw [Function.iterate_succ_apply', ih b (by omega)]
      rw [show b - j = (b - (j + 1)) + 1 by omega]
      exact hz.2 _
  refine ⟨fun j => PowerSeries.mk fun n => A (zs n) j, ?_⟩
  funext b
  rw [← hzs0, claim b 0]
  simp only [tateComb, Finset.sum_apply, actPS, PowerSeries.coeff_mk, zero_add]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [hit _ (hω j) i b (by simp at hi; omega)]
  rfl

/-- **C-G3 (M). The `O`-action on towers is multiplication of the twisted series**
(proof of Proposition `columns`, "multiplying a tower by `t` shifts its coefficients by one place
with initial zero on a torsion tower"; "the positive twists fix the entries in `O`"). Route:
`(α · y)_b = ∑_{j ≤ b} α_j ψ_T^j(y_b) = ∑_{j ≤ b} α_j y_{b-j}`; the twist is additive in
characteristic `p` (`Q = q`) and fixes `𝔽_q`. -/
theorem twistSer_tateComb (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {r : ℕ}
    (ω : Fin r → ℕ → AlgebraicClosure K₀) (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (α : Fin r → PowerSeries Fq) (i : ℕ) :
    twistSer (Fintype.card Fq) i (tateComb ψ ω α) =
      ∑ j, PowerSeries.map (fqMap K₀) (α j) * twistSer (Fintype.card Fq) i (ω j) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (AlgebraicClosure K₀) (ringChar Fq) :=
    charP_of_injective_ringHom (fqMap (Fq := Fq) K₀).injective _
  have hit : ∀ y ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ j b, j ≤ b →
      (fun z : AlgebraicClosure K₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (y b) =
        y (b - j) := by
    intro y hy j
    induction j with
    | zero => intro b _; rfl
    | succ j ih =>
      intro b hjb
      rw [Function.iterate_succ_apply', ih b (by omega)]
      have hb : b - j = (b - (j + 1)) + 1 := by omega
      rw [hb]
      exact hy.2 _
  have hfrob : ∀ z : Fq, fqMap K₀ z ^ (Fintype.card Fq ^ i) = fqMap K₀ z := by
    intro z
    rw [← map_pow, FiniteField.pow_card_pow]
  have hpow : ∀ {ι : Type _} (s : Finset ι) (f : ι → AlgebraicClosure K₀),
      (∑ x ∈ s, f x) ^ (Fintype.card Fq ^ i) = ∑ x ∈ s, f x ^ (Fintype.card Fq ^ i) := by
    intro ι s f
    rw [hcard, ← pow_mul, sum_pow_char_pow]
  ext b
  simp only [twistSer, tateComb, PowerSeries.coeff_mk, Finset.sum_apply, actPS, map_sum,
    PowerSeries.coeff_mul, PowerSeries.coeff_map]
  rw [hpow]
  refine Finset.sum_congr rfl fun jω _ => ?_
  rw [hpow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≤ b := by simp at hj; omega
  rw [mul_pow, hit _ (hω jω) j b hjb]
  exact congrArg (· * _) (hfrob _)

/-- **C-G4 (S).** The Galois action on columns is coefficientwise. -/
theorem twistSer_galois (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (Q i : ℕ)
    (x : ℕ → AlgebraicClosure K₀) :
    twistSer Q i (fun b => σ (x b)) = PowerSeries.map (σ : AlgebraicClosure K₀ →+* _)
      (twistSer Q i x) := by
  ext b
  simp [twistSer, PowerSeries.coeff_mk, PowerSeries.coeff_map]

/-- **C-G5 (M). Invertibility of the period matrix** (proof of Proposition `columns`, first
paragraph of "From towers to algebraic independence": the constant matrix of `U_ψ` is the Moore
matrix of an `𝔽_q`-basis of `ker ψ_T`). Route: a row dependence after taking `q`-th roots gives a
nonzero additive polynomial of degree `≤ q^{r-1}` vanishing on the `q^r` points of the
`𝔽_q`-span of the `ω_j 0`. -/
theorem moore_det_ne_zero (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0) :
    (Matrix.of fun i j : Fin ψ.r => ω j 0 ^ (Fintype.card Fq ^ (i.1 + 1))).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  set q := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (AlgebraicClosure K₀) (ringChar Fq) :=
    charP_of_injective_ringHom (fqMap (Fq := Fq) K₀).injective _
  have hpow : ∀ (k : ℕ) {ι : Type _} (s : Finset ι) (f : ι → AlgebraicClosure K₀),
      (∑ x ∈ s, f x) ^ (q ^ k) = ∑ x ∈ s, f x ^ (q ^ k) := by
    intro k ι s f; rw [hqdef, hcard, ← pow_mul, sum_pow_char_pow]
  have hpow1 : ∀ {ι : Type _} (s : Finset ι) (f : ι → AlgebraicClosure K₀),
      (∑ x ∈ s, f x) ^ q = ∑ x ∈ s, f x ^ q := by
    intro ι s f; rw [hqdef, hcard, sum_pow_char_pow]
  have hfrob : ∀ (k : ℕ) (z : Fq), fqMap K₀ z ^ (q ^ k) = fqMap K₀ z := by
    intro k z; rw [← map_pow, hqdef, FiniteField.pow_card_pow]
  choose e he using fun i => IsAlgClosed.exists_pow_nat_eq (v i) (by omega : 0 < q)
  let w : Fin ψ.r → AlgebraicClosure K₀ := fun j => ω j 0
  let Q : Polynomial (AlgebraicClosure K₀) :=
    ∑ i : Fin ψ.r, Polynomial.C (e i) * Polynomial.X ^ (q ^ i.1)
  have hQeval : ∀ z, Q.eval z = ∑ i : Fin ψ.r, e i * z ^ (q ^ i.1) := by
    intro z
    simp only [Q, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
    simp
  have hQw : ∀ j, Q.eval (w j) = 0 := by
    intro j
    apply (pow_eq_zero_iff (n := q) (by omega)).1
    have hj := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
    rw [hQeval, hpow1, ← hj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, he, ← pow_mul, pow_succ]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv0
  have he0 : e i0 ≠ 0 := by
    intro h; apply hi0; rw [← he, h, zero_pow (by omega)]; rfl
  have hQ0 : Q ≠ 0 := by
    intro h
    have hc : Q.coeff (q ^ i0.1) = e i0 := by
      simp only [Q, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro i _ hi
        have hne : q ^ i0.1 ≠ q ^ i.1 := fun h' =>
          hi (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ q) h'.symm))
        simp [hne]
      · simp
    rw [h, Polynomial.coeff_zero] at hc
    exact he0 hc.symm
  have hdeg : Q.natDegree ≤ q ^ (ψ.r - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let f : (Fin ψ.r → Fq) → AlgebraicClosure K₀ := fun a => ∑ j, fqMap K₀ (a j) * w j
  have hf : Function.Injective f := by
    intro a a' h
    have h0 : ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
        (algebraMap Fq (RatFunc Fq) ((a - a') j)) * ω j 0 = 0 := by
      have : f a - f a' = 0 := sub_eq_zero.2 h
      rw [← this]
      simp only [f, ← Finset.sum_sub_distrib, Pi.sub_apply, map_sub, sub_mul]
      rfl
    exact sub_eq_zero.1 (hωb _ h0)
  let Z := Finset.univ.image f
  have hZ : Z.card = q ^ ψ.r := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hroots : Z.val ⊆ Q.roots := by
    intro z hz
    rw [Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    rw [hQeval]
    have : ∀ i : Fin ψ.r, e i * f a ^ (q ^ i.1) = ∑ j, fqMap K₀ (a j) * (e i * w j ^ (q ^ i.1)) := by
      intro i
      rw [hpow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, hfrob]; ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, ← hQeval, hQw j, mul_zero]
  have hcardle := Polynomial.card_le_degree_of_subset_roots hroots
  rw [hZ] at hcardle
  have := Nat.pow_lt_pow_right hq1 (show ψ.r - 1 < ψ.r by have := ψ.r_pos; omega)
  omega

end Galois

/-! ### The two main sub-leaves of `columns_core` -/

section Main

variable {K₀ : Type w} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-! #### Galois identities for the columns (helpers for `relation_to_galois`) -/

/-- `ψ_T` commutes with `K₀`-automorphisms of `L̄`. -/
theorem rtg_evalAdd_galois (ψ : DrinfeldData Fq K₀)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (z : AlgebraicClosure K₀) :
    evalAdd (Fintype.card Fq) ψ.phiCoeffsG (σ z) = σ (evalAdd (Fintype.card Fq) ψ.phiCoeffsG z) := by
  rw [tr_evalAdd_eq, tr_evalAdd_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AlgEquiv.commutes]

/-- The cocycle tower: `σ x - x` is a Tate tower (as `galois_tower` in `PhaseCJoint.lean`). -/
theorem rtg_galois_tower (ψ : DrinfeldData Fq K₀) (a : K₀) (x : ℕ → AlgebraicClosure K₀)
    (hx0 : evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x 0) = algebraMap K₀ _ a)
    (hx : ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x (b + 1)) = x b)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :
    (fun b => σ (x b) - x b) ∈ TateTower (AlgebraicClosure K₀) ψ := by
  refine ⟨?_, fun b => ?_⟩
  · show evalAdd _ _ (σ (x 0) - x 0) = 0
    rw [← trHom_apply, map_sub, trHom_apply, trHom_apply, rtg_evalAdd_galois, hx0,
      AlgEquiv.commutes, sub_self]
  · show evalAdd _ _ (σ (x (b + 1)) - x (b + 1)) = σ (x b) - x b
    rw [← trHom_apply, map_sub, trHom_apply, trHom_apply, rtg_evalAdd_galois, hx]

/-- The chosen coordinates represent a tower that is a combination. -/
theorem rtg_tateComb_coord (ψ : DrinfeldData Fq K₀) {r : ℕ} (ω : Fin r → ℕ → AlgebraicClosure K₀)
    (y : ℕ → AlgebraicClosure K₀) (h : ∃ α, tateComb ψ ω α = y) :
    tateComb ψ ω (tateCoord ψ ω y) = y := by
  unfold tateCoord
  rw [dif_pos h]
  exact h.choose_spec

theorem hasse_add_aux {R : Type*} [CommRing R] (a : ℕ) (f g : PowerSeries R) :
    hasse a (f + g) = hasse a f + hasse a g := by
  ext n
  simp [hasse, PowerSeries.coeff_mk, mul_add]

/-- The coefficientwise Frobenius twist is additive. -/
theorem rtg_twistSer_add (i : ℕ) (f g : ℕ → AlgebraicClosure K₀) :
    twistSer (Fintype.card Fq) i (f + g) =
      twistSer (Fintype.card Fq) i f + twistSer (Fintype.card Fq) i g := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (AlgebraicClosure K₀) (ringChar Fq) :=
    charP_of_injective_ringHom (fqMap (Fq := Fq) K₀).injective _
  ext b
  simp only [twistSer, PowerSeries.coeff_mk, Pi.add_apply, map_add]
  rw [hcard, ← pow_mul, add_pow_char_pow]

/-- Taylor expansion of a twisted combination:
`𝒟^{[a]} σ^i(∑_j α_j ω_j) = ∑_j ∑_{a' ≤ a} 𝒟^{[a']} α_j · 𝒟^{[a - a']} σ^i ω_j`. -/
theorem rtg_hasse_twist_comb (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1) {r : ℕ}
    (ω : Fin r → ℕ → AlgebraicClosure K₀) (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (α : Fin r → PowerSeries Fq) (i a : ℕ) :
    hasse a (twistSer (Fintype.card Fq) i (tateComb ψ ω α)) =
      ∑ j, ∑ a' ∈ Finset.range (a + 1), PowerSeries.map (fqMap K₀) (hasse a' (α j)) *
        hasse (a - a') (twistSer (Fintype.card Fq) i (ω j)) := by
  rw [twistSer_tateComb ψ hs ω hω, hasse_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hasse_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [hasse_map]

/-- **Galois identity for the period columns** (`σ J(U) = J(U) J(ρ(σ))`, entrywise). -/
theorem rtg_galois_per (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (j : Fin ψ.r) (i a : ℕ) :
    PowerSeries.map (σ : AlgebraicClosure K₀ →+* AlgebraicClosure K₀)
        (hasse a (twistSer (Fintype.card Fq) i (ω j))) =
      ∑ j'', ∑ a' ∈ Finset.range (a + 1),
        PowerSeries.map (fqMap K₀) (hasse a' (rhoG ψ ω σ j'' j)) *
          hasse (a - a') (twistSer (Fintype.card Fq) i (ω j'')) := by
  rw [← hasse_map, ← twistSer_galois]
  have hy := tateTower_galois ψ (ω j) (hω j) σ
  rw [← rtg_tateComb_coord ψ ω _ (tate_repr ψ hs ω hω hωb _ hy)]
  exact rtg_hasse_twist_comb ψ hs ω hω _ i a

/-- **Galois identity for the argument columns** (`σ J(G) = J(G) + J(U) J(c(σ))`, entrywise). -/
theorem rtg_galois_arg (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0)
    (α0 : K₀) (x : ℕ → AlgebraicClosure K₀)
    (hx0 : evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x 0) = algebraMap K₀ _ α0)
    (hx : ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x (b + 1)) = x b)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (i a : ℕ) :
    PowerSeries.map (σ : AlgebraicClosure K₀ →+* AlgebraicClosure K₀)
        (hasse a (twistSer (Fintype.card Fq) i x)) =
      hasse a (twistSer (Fintype.card Fq) i x) +
      ∑ j'', ∑ a' ∈ Finset.range (a + 1),
        PowerSeries.map (fqMap K₀) (hasse a' (cocG ψ ω x σ j'')) *
          hasse (a - a') (twistSer (Fintype.card Fq) i (ω j'')) := by
  rw [← hasse_map, ← twistSer_galois]
  have hy := rtg_galois_tower ψ α0 x hx0 hx σ
  have hsplit : (fun b => σ (x b)) = x + fun b => σ (x b) - x b := by
    funext b; simp
  rw [hsplit, rtg_twistSer_add, hasse_add_aux,
    ← rtg_tateComb_coord ψ ω (fun b => σ (x b) - x b) (tate_repr ψ hs ω hω hωb _ hy)]
  exact congrArg _ (rtg_hasse_twist_comb ψ hs ω hω _ i a)

/-! #### Split of `relation_to_galois`

`rtgVal` lists `t`, the period entries `𝒟^{[a]} σ^{j'+1} ω_{λj}` (`a < l`) and the argument
entries `𝒟^{[a]} σ^{j'+1} x_{λk}` (`a < len λ k`) as power series over `L̄`. A relation is a
polynomial `Φ` over `L̄` in these (`rtg_relation`). `rtgSub` is the substitution
`Ψ(A, v) = Φ(t, J(U)·A, J(G) + J(U)·v)`; it vanishes at the Galois points (`rtg_galPt`, proved)
and not at some identity point (`rtg_idPt`). -/

/-- Index of the period entries `(λ, j, (a, j'))`. -/
abbrev PIdx {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (l : ℕ) : Type :=
  Σ lam : Fin ℓ, Fin (ψ lam).r × (Fin l × Fin (ψ lam).r)

/-- Index of the argument entries `(λ, k, (a, j'))` (as in `relation_to_galois`). -/
abbrev XIdx {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ)
    (len : ∀ lam, Fin (nL lam) → ℕ) : Type :=
  Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r

/-- `t`, period entries and argument entries as power series over `L̄`. -/
def rtgVal {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀) (nL : Fin ℓ → ℕ)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀) (len : ∀ lam, Fin (nL lam) → ℕ) (l : ℕ) :
    Option (PIdx ψ l) ⊕ XIdx ψ nL len → PowerSeries (AlgebraicClosure K₀)
  | .inl none => PowerSeries.X
  | .inl (some ⟨lam, j, (a, j')⟩) => hasse a.1 (twistSer (Fintype.card Fq) (j'.1 + 1) (ω lam j))
  | .inr ⟨lam, k, (a, j')⟩ => hasse a.1 (twistSer (Fintype.card Fq) (j'.1 + 1) (x lam k))

/-- The substitution `Ψ(A, v) = Φ(t, J(U)·A, J(G) + J(U)·v)`. -/
def rtgSub {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀) (nL : Fin ℓ → ℕ)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀) (len : ∀ lam, Fin (nL lam) → ℕ) (l : ℕ) :
    Option (PIdx ψ l) ⊕ XIdx ψ nL len →
      MvPolynomial (GVar ψ nL l) (LaurentSeries (AlgebraicClosure K₀))
  | .inl none => MvPolynomial.C (HahnSeries.ofPowerSeries ℤ _ PowerSeries.X)
  | .inl (some ⟨lam, j, (a, j')⟩) =>
      ∑ j'' : Fin (ψ lam).r, ∑ a' ∈ Finset.univ.filter (fun a' : Fin l => a'.1 ≤ a.1),
        MvPolynomial.C (HahnSeries.ofPowerSeries ℤ _
          (hasse (a.1 - a'.1) (twistSer (Fintype.card Fq) (j'.1 + 1) (ω lam j'')))) *
        MvPolynomial.X (.inl (⟨lam, j'', j⟩, a'))
  | .inr ⟨lam, k, (a, j')⟩ =>
      MvPolynomial.C (HahnSeries.ofPowerSeries ℤ _
        (hasse a.1 (twistSer (Fintype.card Fq) (j'.1 + 1) (x lam k)))) +
      ∑ j'' : Fin (ψ lam).r, ∑ a' ∈ Finset.univ.filter (fun a' : Fin l => a'.1 ≤ a.1),
        MvPolynomial.C (HahnSeries.ofPowerSeries ℤ _
          (hasse (a.1 - a'.1) (twistSer (Fintype.card Fq) (j'.1 + 1) (ω lam j'')))) *
        MvPolynomial.X (.inr (⟨lam, k, j''⟩, a'))

/-- The relation evaluated at `t` and the period entries: a polynomial over `M` in the argument
entries. -/
def rtgPartial {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀) (nL : Fin ℓ → ℕ)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀) (len : ∀ lam, Fin (nL lam) → ℕ) (l : ℕ)
    (Φ : MvPolynomial (Option (PIdx ψ l) ⊕ XIdx ψ nL len) (AlgebraicClosure K₀)) :
    MvPolynomial (XIdx ψ nL len) (LaurentSeries (AlgebraicClosure K₀)) :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp HahnSeries.C)
    (Sum.elim (fun o => MvPolynomial.C (HahnSeries.ofPowerSeries ℤ _
      (rtgVal ψ ω nL x len l (.inl o)))) MvPolynomial.X) Φ

/-! #### Helpers for `rtg_relation` (opus-c6) -/

theorem rtgr_ofPS_poly_mem {Ω : Type*} [Field Ω] (p : Polynomial Ω) :
    HahnSeries.ofPowerSeries ℤ Ω (p : PowerSeries Ω) ∈
      Algebra.adjoin Ω {HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X} := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [Polynomial.coe_add, map_add]; exact add_mem hp hp'
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, map_mul, map_pow]
    have hc : HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.C c) =
        algebraMap Ω (LaurentSeries Ω) c := by
      rfl
    rw [hc]
    exact mul_mem (Subalgebra.algebraMap_mem _ c)
      (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) n)

theorem rtgr_ratFunc_mem {Ω : Type*} [Field Ω] (f : RatFunc Ω) :
    algebraMap (RatFunc Ω) (LaurentSeries Ω) f ∈
      IntermediateField.adjoin Ω {HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X} := by
  have hpol : ∀ P : Polynomial Ω, algebraMap (RatFunc Ω) (LaurentSeries Ω)
      (algebraMap (Polynomial Ω) (RatFunc Ω) P) ∈
      IntermediateField.adjoin Ω {HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X} := by
    intro P
    have h := RatFunc.coe_coe P
    rw [show ((P : RatFunc Ω)) = algebraMap (Polynomial Ω) (RatFunc Ω) P from rfl] at h
    rw [← h]
    exact Algebra.adjoin_le (fun z hz => IntermediateField.subset_adjoin _ _ hz)
      (rtgr_ofPS_poly_mem P)
  rw [← RatFunc.num_div_denom f, map_div₀]
  exact div_mem (hpol _) (hpol _)

theorem rtgr_frac {Ω : Type*} [Field Ω] (S : Set (LaurentSeries Ω)) {c : LaurentSeries Ω}
    (hc : c ∈ IntermediateField.adjoin (RatFunc Ω) S) :
    ∃ r ∈ Algebra.adjoin Ω (insert (HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X) S),
      ∃ s ∈ Algebra.adjoin Ω (insert (HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X) S), c = r / s := by
  refine IntermediateField.mem_adjoin_iff_div.1 ?_
  set G := IntermediateField.adjoin Ω (insert (HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X) S)
  have hc' : c ∈ (IntermediateField.adjoin (RatFunc Ω) S).toSubfield := hc
  rw [IntermediateField.adjoin_toSubfield] at hc'
  refine (Subfield.closure_le (t := G.toSubfield)).2 ?_ hc'
  rintro z (⟨f, rfl⟩ | hz)
  · exact IntermediateField.adjoin.mono _ _ _ (by simp) (rtgr_ratFunc_mem f)
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hz)

/-- Clearing denominators of a relation over `L̄(t)(S)`: a nonzero polynomial over `L̄((t))` with
coefficients in `L̄[t, S]` vanishing at `x`. -/
theorem rtgr_clear {Ω : Type*} [Field Ω] (S : Set (LaurentSeries Ω)) {ι : Type*}
    (x : ι → LaurentSeries Ω)
    (hdep : ¬ AlgebraicIndependent (IntermediateField.adjoin (RatFunc Ω) S) x) :
    ∃ Q : MvPolynomial ι (LaurentSeries Ω), Q ≠ 0 ∧
      (∀ m, Q.coeff m ∈ Algebra.adjoin Ω (insert (HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X) S)) ∧
      MvPolynomial.eval x Q = 0 := by
  set E := IntermediateField.adjoin (RatFunc Ω) S
  set A := Algebra.adjoin Ω (insert (HahnSeries.ofPowerSeries ℤ Ω PowerSeries.X) S)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hP0, hPne⟩ := hdep
  have hfr : ∀ m, ∃ r ∈ A, ∃ s ∈ A, ((P.coeff m : E) : LaurentSeries Ω) = r / s :=
    fun m => rtgr_frac S (P.coeff m).2
  choose r hr s hs hrs using hfr
  have hs0 : ∀ m ∈ P.support, s m ≠ 0 := by
    intro m hm h0
    have h := hrs m
    rw [h0, div_zero] at h
    exact (MvPolynomial.mem_support_iff.1 hm) (Subtype.ext (by simpa using h))
  set b : LaurentSeries Ω := ∏ m ∈ P.support, s m
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.2 hs0
  refine ⟨b • MvPolynomial.map (algebraMap E (LaurentSeries Ω)) P, ?_, fun m => ?_, ?_⟩
  · refine smul_ne_zero hb0 ?_
    intro h
    apply hPne
    exact MvPolynomial.map_injective _ (algebraMap E (LaurentSeries Ω)).injective
      (by rw [h, map_zero])
  · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul]
    by_cases hm : m ∈ P.support
    · have hbm : b = s m * ∏ m' ∈ P.support.erase m, s m' := (Finset.mul_prod_erase _ _ hm).symm
      have : algebraMap E (LaurentSeries Ω) (P.coeff m) = r m / s m := hrs m
      have hsm := hs0 m hm
      rw [this, hbm, show s m * (∏ m' ∈ P.support.erase m, s m') * (r m / s m) =
        (∏ m' ∈ P.support.erase m, s m') * r m by field_simp]
      exact mul_mem (prod_mem fun m' _ => hs m') (hr m)
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero]
      exact zero_mem _
  · rw [MvPolynomial.smul_eval, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hP0, mul_zero]

/-- Evaluation of the polynomial built in `rtgr_lift`. -/
theorem rtgr_eval₂_build {R : Type*} [CommRing R] {Ω V W A : Type*} [Field Ω] (ren : A → V)
    (D : Finset (W →₀ ℕ)) (pm : (W →₀ ℕ) → MvPolynomial A Ω) (f : Ω →+* R) (g : V ⊕ W → R) :
    MvPolynomial.eval₂ f g (∑ m ∈ D, MvPolynomial.rename (Sum.inl ∘ ren) (pm m) *
        MvPolynomial.monomial (Finsupp.mapDomain Sum.inr m) (1 : Ω)) =
      ∑ m ∈ D, MvPolynomial.eval₂ f (g ∘ Sum.inl ∘ ren) (pm m) *
        m.prod (fun i k => g (Sum.inr i) ^ k) := by
  rw [← MvPolynomial.coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, MvPolynomial.coe_eval₂Hom]
  rw [MvPolynomial.eval₂_rename,
    MvPolynomial.eval₂_monomial, map_one, one_mul,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- **Lifting a cleared relation to the variables of `rtgVal`** (second half of `rtg_relation`). -/
theorem rtgr_lift {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀) (nL : Fin ℓ → ℕ)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀) (len : ∀ lam, Fin (nL lam) → ℕ)
    (Q : MvPolynomial (XIdx ψ nL len) (LaurentSeries (AlgebraicClosure K₀))) (hQ0 : Q ≠ 0)
    (hQc : ∀ m, Q.coeff m ∈ Algebra.adjoin (AlgebraicClosure K₀)
      (insert (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀) PowerSeries.X)
        {z | ∃ (lam : Fin ℓ) (j : Fin (ψ lam).r) (l : ℕ) (idx : Fin l × Fin (ψ lam).r),
          z = HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
            (colSer (Fintype.card Fq) l (ψ lam).r (ω lam j) idx)}))
    (hQe : MvPolynomial.eval (fun p : XIdx ψ nL len =>
        (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSer (Fintype.card Fq) (len p.1 p.2.1) (ψ p.1).r (x p.1 p.2.1) p.2.2) :
          LaurentSeries (AlgebraicClosure K₀))) Q = 0) :
    ∃ l : ℕ, (∀ lam k, len lam k ≤ l) ∧
      ∃ Φ : MvPolynomial (Option (PIdx ψ l) ⊕ XIdx ψ nL len) (AlgebraicClosure K₀),
        MvPolynomial.eval₂ PowerSeries.C (rtgVal ψ ω nL x len l) Φ = 0 ∧
        rtgPartial ψ ω nL x len l Φ ≠ 0 := by
  classical
  let J := Σ lam : Fin ℓ, Fin (ψ lam).r × (ℕ × Fin (ψ lam).r)
  let u : Option J → LaurentSeries (AlgebraicClosure K₀) := fun o =>
    Option.elim o (HahnSeries.ofPowerSeries ℤ _ PowerSeries.X) (fun p =>
      HahnSeries.ofPowerSeries ℤ _ (hasse p.2.2.1 (twistSer (Fintype.card Fq) (p.2.2.2.1 + 1)
        (ω p.1 p.2.1))))
  have hsub : insert (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀) PowerSeries.X)
      {z | ∃ (lam : Fin ℓ) (j : Fin (ψ lam).r) (l : ℕ) (idx : Fin l × Fin (ψ lam).r),
        z = HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSer (Fintype.card Fq) l (ψ lam).r (ω lam j) idx)} ⊆ Set.range u := by
    rintro z (rfl | ⟨lam, j, l', ⟨a, j'⟩, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨lam, j, (a.1, j')⟩, by simp only [u, Option.elim, colSer_eq_hasse]⟩
  have hpm : ∀ m, ∃ p : MvPolynomial (Option J) (AlgebraicClosure K₀),
      MvPolynomial.aeval u p = Q.coeff m := by
    intro m
    have h := Algebra.adjoin_mono hsub (hQc m)
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact h
  choose pm hpm using hpm
  let aOf : Option J → ℕ := fun o => Option.elim o 0 (fun p => p.2.2.1)
  let l : ℕ := (Finset.univ.sup fun p : (Σ lam : Fin ℓ, Fin (nL lam)) => len p.1 p.2) +
    (Q.support.sup fun m => (pm m).vars.sup aOf) + 1
  have hlen : ∀ lam k, len lam k ≤ l := by
    intro lam k
    have := Finset.le_sup (f := fun p : (Σ lam : Fin ℓ, Fin (nL lam)) => len p.1 p.2)
      (Finset.mem_univ ⟨lam, k⟩)
    simp only at this
    omega
  have hvar : ∀ m ∈ Q.support, ∀ v ∈ (pm m).vars, aOf v < l := by
    intro m hm v hv
    have h1 := Finset.le_sup (f := aOf) hv
    have h2 := Finset.le_sup (f := fun m => (pm m).vars.sup aOf) hm
    change (pm m).vars.sup aOf ≤ Q.support.sup (fun m => (pm m).vars.sup aOf) at h2
    omega
  let ren : Option J → Option (PIdx ψ l) := fun o => Option.elim o none (fun p =>
    if h : p.2.2.1 < l then some ⟨p.1, p.2.1, (⟨p.2.2.1, h⟩, p.2.2.2)⟩ else none)
  have hren : ∀ m ∈ Q.support, ∀ v ∈ (pm m).vars,
      HahnSeries.ofPowerSeries ℤ _ (rtgVal ψ ω nL x len l (.inl (ren v))) = u v := by
    intro m hm v hv
    have h := hvar m hm v hv
    rcases v with _ | ⟨lam, j, a, j'⟩
    · rfl
    · change a < l at h
      simp only [ren, Option.elim, dif_pos h, u, rtgVal]
  have halg : (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)).comp PowerSeries.C =
      algebraMap (AlgebraicClosure K₀) (LaurentSeries (AlgebraicClosure K₀)) :=
    RingHom.ext fun c => rfl
  have hcoef : ∀ m ∈ Q.support, MvPolynomial.eval₂
      (algebraMap (AlgebraicClosure K₀) (LaurentSeries (AlgebraicClosure K₀)))
      ((HahnSeries.ofPowerSeries ℤ _ ∘ rtgVal ψ ω nL x len l) ∘ Sum.inl ∘ ren) (pm m) =
      Q.coeff m := by
    intro m hm
    rw [← hpm m, MvPolynomial.aeval_def]
    refine MvPolynomial.eval₂_congr _ _ _ (fun {i c} hi hc => ?_)
    exact hren m hm i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)
  refine ⟨l, hlen, ∑ m ∈ Q.support, MvPolynomial.rename (Sum.inl ∘ ren) (pm m) *
    MvPolynomial.monomial (Finsupp.mapDomain Sum.inr m) (1 : AlgebraicClosure K₀), ?_, ?_⟩
  · refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
    rw [map_zero, MvPolynomial.eval₂_comp_left, rtgr_eval₂_build, halg,
      Finset.sum_congr rfl (fun m hm => by rw [hcoef m hm]), ← hQe]
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂, Finsupp.sum,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun m hm => ?_
    congr 1
    refine Finsupp.prod_congr fun p _ => ?_
    obtain ⟨lam, k, a, j'⟩ := p
    simp only [Function.comp, rtgVal, colSer_eq_hasse]
  · unfold rtgPartial
    rw [rtgr_eval₂_build]
    intro h
    apply hQ0
    rw [MvPolynomial.as_sum Q, ← h]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hC : (MvPolynomial.C.comp HahnSeries.C : AlgebraicClosure K₀ →+*
        MvPolynomial (XIdx ψ nL len) (LaurentSeries (AlgebraicClosure K₀))) =
        MvPolynomial.C.comp (algebraMap (AlgebraicClosure K₀) (LaurentSeries (AlgebraicClosure K₀))) := by
      ext c
      simp only [RingHom.comp_apply]
      rw [← halg, RingHom.comp_apply, HahnSeries.ofPowerSeries_C]
    rw [hC, show (Sum.elim (fun o => MvPolynomial.C (HahnSeries.ofPowerSeries ℤ _
        (rtgVal ψ ω nL x len l (.inl o)))) MvPolynomial.X ∘ Sum.inl ∘ ren) =
        MvPolynomial.C ∘ ((HahnSeries.ofPowerSeries ℤ _ ∘ rtgVal ψ ω nL x len l) ∘ Sum.inl ∘ ren)
        from rfl, ← MvPolynomial.eval₂_comp_left, hcoef m hm, MvPolynomial.monomial_eq]
    rfl

/-- **C-R1 (M). Clearing denominators** (proof of Proposition `columns`, "We detail the
descent", first step). A relation among the argument columns over `L̄(t)` with the period columns
adjoined gives a polynomial `Φ` over `L̄` in `t`, finitely many period entries (of a common length
`l ≥ len`) and the argument entries that vanishes at the actual entries and stays nonzero after
evaluating `t` and the period entries. Route: a nonzero `Q` over `E` with `Q(X) = 0`
(`algebraicIndependent_iff`); its finitely many coefficients lie in `adjoin` of finitely many
period entries, write each as `p/q` with `p, q` polynomials over `L̄(t)`
(`IntermediateField.adjoin_simple`/`Algebra.adjoin` and `IsFractionRing`-style: `adjoin` of
algebraic or transcendental elements is the fraction field of `Algebra.adjoin`, see
`IntermediateField.mem_adjoin_iff_div`), multiply by the product of the denominators and then by
the common denominator in `L̄[t]` of all `L̄(t)`-coefficients; `colSer` entries do not depend on
the length beyond `a`, so all period entries can be taken with one `l`. -/
theorem rtg_relation {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀) (nL : Fin ℓ → ℕ)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀) (len : ∀ lam, Fin (nL lam) → ℕ)
    (hdep : ¬ AlgebraicIndependent
      (IntermediateField.adjoin (RatFunc (AlgebraicClosure K₀))
        {z | ∃ (lam : Fin ℓ) (j : Fin (ψ lam).r) (l : ℕ) (idx : Fin l × Fin (ψ lam).r),
          z = HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
            (colSer (Fintype.card Fq) l (ψ lam).r (ω lam j) idx)})
      (fun p : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) =>
        (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSer (Fintype.card Fq) (len p.1 p.2.1) (ψ p.1).r (x p.1 p.2.1) p.2.2) :
          LaurentSeries (AlgebraicClosure K₀)))) :
    ∃ l : ℕ, (∀ lam k, len lam k ≤ l) ∧
      ∃ Φ : MvPolynomial (Option (PIdx ψ l) ⊕ XIdx ψ nL len) (AlgebraicClosure K₀),
        MvPolynomial.eval₂ PowerSeries.C (rtgVal ψ ω nL x len l) Φ = 0 ∧
        rtgPartial ψ ω nL x len l Φ ≠ 0 := by
  obtain ⟨Q, hQ0, hQc, hQe⟩ := rtgr_clear _ _ hdep
  exact rtgr_lift ψ ω nL x len Q hQ0 hQc hQe

/-! #### Helpers for `rtg_idPt` (opus-c6) -/

/-- The matrix `J(U)` of the translation part on all coordinates `(λ, k, j'; a)`, `a < l`. -/
def idpN {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀) (nL : Fin ℓ → ℕ) (l : ℕ) :
    Matrix (CIdx ψ nL × Fin l) (CIdx ψ nL × Fin l) (LaurentSeries (AlgebraicClosure K₀)) :=
  fun i i' => if (⟨i'.1.1, i'.1.2.1⟩ : Σ lam, Fin (nL lam)) = ⟨i.1.1, i.1.2.1⟩ ∧ i'.2.1 ≤ i.2.1 then
    HahnSeries.ofPowerSeries ℤ _ (hasse (i.2.1 - i'.2.1)
      (twistSer (Fintype.card Fq) (i.1.2.2.1 + 1) (ω i'.1.1 i'.1.2.2))) else 0

/-- The constant part `J(G)` on all coordinates. -/
def idpX0 {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀) (l : ℕ) :
    CIdx ψ nL × Fin l → LaurentSeries (AlgebraicClosure K₀) :=
  fun i => HahnSeries.ofPowerSeries ℤ _ (hasse i.2.1
    (twistSer (Fintype.card Fq) (i.1.2.2.1 + 1) (x i.1.1 i.1.2.1)))

/-- A row of `idpN` applied to a vector. -/
theorem idpN_mulVec {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀) (nL : Fin ℓ → ℕ) (l : ℕ)
    (lam : Fin ℓ) (k : Fin (nL lam)) (j' : Fin (ψ lam).r) (a : Fin l)
    (F : CIdx ψ nL × Fin l → LaurentSeries (AlgebraicClosure K₀)) :
    ∑ i', idpN ψ ω nL l (⟨lam, k, j'⟩, a) i' * F i' =
      ∑ j'' : Fin (ψ lam).r, ∑ a' ∈ Finset.univ.filter (fun a' : Fin l => a'.1 ≤ a.1),
        HahnSeries.ofPowerSeries ℤ _ (hasse (a.1 - a'.1)
          (twistSer (Fintype.card Fq) (j'.1 + 1) (ω lam j''))) * F (⟨lam, k, j''⟩, a') := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_sigma,
    Finset.sum_eq_single lam (fun lam' _ hne => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero
      fun a' _ => by
        simp only [idpN]
        rw [if_neg (fun h => hne (congrArg Sigma.fst h.1)), zero_mul]) (by simp),
    Fintype.sum_prod_type,
    Finset.sum_eq_single k (fun k' _ hne => Finset.sum_eq_zero fun j'' _ => Finset.sum_eq_zero
      fun a' _ => by
        simp only [idpN]
        rw [if_neg, zero_mul]
        rintro ⟨h, -⟩
        exact hne (@sigma_mk_injective (Fin ℓ) (fun lam => Fin (nL lam)) lam _ _ h)) (by simp)]
  refine Finset.sum_congr rfl fun j'' _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [idpN, true_and]
  split_ifs <;> simp

theorem idp_U0_det_ne_zero (ψ : DrinfeldData Fq K₀) (hs : ψ.s = 1)
    (ω : Fin ψ.r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ j, ω j ∈ TateTower (AlgebraicClosure K₀) ψ)
    (hωb : ∀ a : Fin ψ.r → Fq, ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω j 0 = 0 → a = 0) :
    (Matrix.of fun j' j'' : Fin ψ.r => HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
      (twistSer (Fintype.card Fq) (j'.1 + 1) (ω j''))).det ≠ 0 := by
  set M : Matrix (Fin ψ.r) (Fin ψ.r) (PowerSeries (AlgebraicClosure K₀)) :=
    Matrix.of fun j' j'' => twistSer (Fintype.card Fq) (j'.1 + 1) (ω j'')
  have h1 : (Matrix.of fun j' j'' : Fin ψ.r => HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
      (twistSer (Fintype.card Fq) (j'.1 + 1) (ω j''))) =
      (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)).mapMatrix M := by
    ext; rfl
  have h2 : (PowerSeries.constantCoeff).mapMatrix M =
      Matrix.of fun i j : Fin ψ.r => ω j 0 ^ (Fintype.card Fq ^ (i.1 + 1)) := by
    ext i j
    simp [M, twistSer, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  rw [h1, ← RingHom.map_det]
  intro h
  have h3 : M.det = 0 := HahnSeries.ofPowerSeries_injective (by rw [h, map_zero])
  apply moore_det_ne_zero ψ hs ω hω hωb
  rw [← h2, ← RingHom.map_det, h3, map_zero]

theorem idpN_det_ne_zero {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (l : ℕ) : (idpN ψ ω nL l).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hw0
  suffices h : ∀ a : ℕ, ∀ (ha : a < l) (c : CIdx ψ nL), w (c, ⟨a, ha⟩) = 0 by
    funext ⟨c, a⟩
    exact h a.1 a.2 c
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha ⟨lam, k, j0⟩
    let wv : Fin (ψ lam).r → LaurentSeries (AlgebraicClosure K₀) := fun j'' => w (⟨lam, k, j''⟩, ⟨a, ha⟩)
    have hU : (Matrix.of fun j' j'' : Fin (ψ lam).r => HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
        (twistSer (Fintype.card Fq) (j'.1 + 1) (ω lam j''))).mulVec wv = 0 := by
      funext j'
      have h := congrFun hw (⟨lam, k, j'⟩, ⟨a, ha⟩)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
      rw [idpN_mulVec] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j'' _ => ?_
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp [wv, hasse_zero']
      · intro a' ha' hne
        have hlt : a'.1 < a := by
          simp only [Finset.mem_filter] at ha'
          exact lt_of_le_of_ne ha'.2 (fun h => hne (Fin.ext h))
        have := ih a'.1 hlt a'.2 ⟨lam, k, j''⟩
        rw [show (a' : Fin l) = ⟨a'.1, a'.2⟩ from rfl, this, mul_zero]
      · simp
    have := Matrix.eq_zero_of_mulVec_eq_zero
      (idp_U0_det_ne_zero (ψ lam) (hs lam) (ω lam) (hω lam) (hωb lam)) hU
    exact congrFun this j0

theorem idp_infinite_kt : Infinite (LaurentSeries Fq) :=
  Infinite.of_injective (fun n : ℕ => HahnSeries.ofPowerSeries ℤ Fq (PowerSeries.X ^ n)) (by
    intro m n h
    have h1 := congrArg (PowerSeries.coeff m) (HahnSeries.ofPowerSeries_injective h)
    simp only [PowerSeries.coeff_X_pow, if_true] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact one_ne_zero h1)

/-- **C-R2 (M). Translations fill the columns** (proof of Proposition `columns`, "Since `J(U_ψ)`
is invertible, these translations fill all argument columns"). At the identity points
`Ψ(1, v) = Φ(t, P, X + J(U) v)`; restricted to `v` supported on the coordinates `a < len λ k`
the map `v ↦ J(U) v` is given by a square matrix over `M` (rows and columns `XIdx`), block
triangular in `a` (order `a` reversed, then `(λ, k)`) with diagonal blocks `U_λ`, the matrix of
the entries `𝒟^{[0]} σ^{j'+1} ω_{λj''}`; `det U_λ` has constant term the Moore determinant
(`moore_det_ne_zero`), so it is a unit of `L̄⟦t⟧`. Hence `affine_subst_ne_zero` and
`eq_zero_of_eval_range` (`K_T` is infinite) give `v`. -/
theorem rtg_idPt {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀)
    (len : ∀ lam, Fin (nL lam) → ℕ) (l : ℕ) (hl : ∀ lam k, len lam k ≤ l)
    (Φ : MvPolynomial (Option (PIdx ψ l) ⊕ XIdx ψ nL len) (AlgebraicClosure K₀))
    (hΦ : rtgPartial ψ ω nL x len l Φ ≠ 0) :
    ∃ v : CIdx ψ nL × Fin l → LaurentSeries Fq,
      MvPolynomial.eval (ktEmb K₀ ∘ idPt ψ nL l v)
        (MvPolynomial.bind₁ (rtgSub ψ ω nL x len l) (MvPolynomial.map HahnSeries.C Φ)) ≠ 0 := by
  classical
  let ι' : XIdx ψ nL len → CIdx ψ nL × Fin l := fun p =>
    ((⟨p.1, p.2.1, p.2.2.2⟩ : CIdx ψ nL), (⟨p.2.2.1.1, lt_of_lt_of_le p.2.2.1.2 (hl p.1 p.2.1)⟩ : Fin l))
  have hinj : Function.Injective ι' := by
    intro p q h
    obtain ⟨lam, k, a, j'⟩ := p
    obtain ⟨lam', k', a', j''⟩ := q
    simp only [ι', Prod.mk.injEq, Sigma.mk.inj_iff, Fin.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain rfl : a = a' := Fin.ext h2
    rfl
  set P := rtgPartial ψ ω nL x len l Φ with hPdef
  let A : CIdx ψ nL × Fin l → MvPolynomial (CIdx ψ nL × Fin l) (LaurentSeries (AlgebraicClosure K₀)) :=
    fun i => MvPolynomial.C (idpX0 ψ nL x l i) +
      ∑ i', MvPolynomial.C (idpN ψ ω nL l i i') * MvPolynomial.X i'
  have hP' : MvPolynomial.rename ι' P ≠ 0 := fun h =>
    hΦ ((MvPolynomial.rename_injective _ hinj) (by rw [h, map_zero]))
  have hR := affine_subst_ne_zero _ hP' (idpX0 ψ nL x l) (idpN ψ ω nL l)
    (isUnit_iff_ne_zero.2 (idpN_det_ne_zero ψ hs ω hω hωb nL l))
  haveI := idp_infinite_kt (Fq := Fq)
  obtain ⟨v, hv⟩ : ∃ v : CIdx ψ nL × Fin l → LaurentSeries Fq,
      MvPolynomial.eval (ktEmb K₀ ∘ v) (MvPolynomial.bind₁ A (MvPolynomial.rename ι' P)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (eq_zero_of_eval_range (ktEmb K₀) _ h)
  refine ⟨v, ?_⟩
  let Θ : MvPolynomial (XIdx ψ nL len) (LaurentSeries (AlgebraicClosure K₀)) →+*
      LaurentSeries (AlgebraicClosure K₀) :=
    (MvPolynomial.eval (ktEmb K₀ ∘ v)).comp
      ((MvPolynomial.bind₁ A).toRingHom.comp (MvPolynomial.rename ι').toRingHom)
  have hΘC : Θ.comp (MvPolynomial.C.comp HahnSeries.C) = HahnSeries.C := by
    ext c
    simp [Θ]
  have hRHS : MvPolynomial.eval (ktEmb K₀ ∘ v) (MvPolynomial.bind₁ A (MvPolynomial.rename ι' P)) =
      MvPolynomial.eval₂ HahnSeries.C (Θ ∘ Sum.elim (fun o => MvPolynomial.C
        (HahnSeries.ofPowerSeries ℤ _ (rtgVal ψ ω nL x len l (.inl o)))) MvPolynomial.X) Φ := by
    rw [← hΘC, ← MvPolynomial.eval₂_comp_left]
    rfl
  have hLHS : MvPolynomial.eval (ktEmb K₀ ∘ idPt ψ nL l v)
      (MvPolynomial.bind₁ (rtgSub ψ ω nL x len l) (MvPolynomial.map HahnSeries.C Φ)) =
      MvPolynomial.eval₂ HahnSeries.C (fun o => MvPolynomial.eval (ktEmb K₀ ∘ idPt ψ nL l v)
        (rtgSub ψ ω nL x len l o)) Φ := by
    rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map]
    rfl
  rw [hLHS]
  rw [hRHS] at hv
  convert hv using 2
  funext o
  rcases o with (_ | ⟨lam, j, a, j'⟩) | ⟨lam, k, a, j'⟩
  · simp [rtgSub, rtgVal, Θ]
  · simp only [rtgSub, Function.comp, Sum.elim_inl, Θ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_C, MvPolynomial.bind₁_C_right, MvPolynomial.eval_C,
      rtgVal, map_sum, map_mul, MvPolynomial.eval_X, idPt]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (⟨0, lt_of_le_of_lt (Nat.zero_le _) a.2⟩ : Fin l)]
      · simp
      · intro a' _ hne
        rw [if_neg (fun h => hne (Fin.ext h.2)), map_zero, mul_zero]
      · intro h
        simp at h
        exact absurd (Fin.lt_def.1 h) (Nat.not_lt_zero _)
    · intro j'' _ hne
      exact Finset.sum_eq_zero fun a' _ => by rw [if_neg (fun h => hne h.1), map_zero, mul_zero]
    · simp
  · simp only [rtgSub, Function.comp, Sum.elim_inr, Θ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_X, MvPolynomial.bind₁_X_right, A, ι', map_add,
      map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, idPt]
    rw [idpN_mulVec]
    rfl

theorem rtg_sum_filter {M : Type*} [AddCommMonoid M] (l a : ℕ) (ha : a < l) (f : ℕ → M) :
    ∑ a' ∈ Finset.univ.filter (fun a' : Fin l => a'.1 ≤ a), f a'.1 =
      ∑ a' ∈ Finset.range (a + 1), f a' := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i ≤ a then f i else 0),
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem rtg_ktEmb_ofPS (f : PowerSeries Fq) :
    ktEmb K₀ (HahnSeries.ofPowerSeries ℤ Fq f) =
      HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀) (PowerSeries.map (fqMap K₀) f) := by
  rw [ktEmb_ofPowerSeries]
  rfl

/-- **C-R3 (S-M, proved). The substituted relation vanishes at the Galois points** of
`Aut(L̄/K₁)` when `K₁` contains the coefficients of `Φ` (`rtg_galois_per`, `rtg_galois_arg`). -/
theorem rtg_galPt {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → K₀)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀)
    (hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
      algebraMap K₀ _ (α lam k))
    (hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b)
    (len : ∀ lam, Fin (nL lam) → ℕ) (l : ℕ) (hl : ∀ lam k, len lam k ≤ l)
    (Φ : MvPolynomial (Option (PIdx ψ l) ⊕ XIdx ψ nL len) (AlgebraicClosure K₀))
    (hΦ : MvPolynomial.eval₂ PowerSeries.C (rtgVal ψ ω nL x len l) Φ = 0)
    (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) (hσ : ∀ m, σ (Φ.coeff m) = Φ.coeff m) :
    MvPolynomial.eval (ktEmb K₀ ∘ galPt ψ ω nL x l σ)
      (MvPolynomial.bind₁ (rtgSub ψ ω nL x len l) (MvPolynomial.map HahnSeries.C Φ)) = 0 := by
  set ofPS := HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
  set σr : AlgebraicClosure K₀ →+* AlgebraicClosure K₀ := ↑σ
  have key : ∀ i, MvPolynomial.eval (ktEmb K₀ ∘ galPt ψ ω nL x l σ) (rtgSub ψ ω nL x len l i) =
      ofPS (PowerSeries.map σr (rtgVal ψ ω nL x len l i)) := by
    rintro ((_ | ⟨lam, j, a, j'⟩) | ⟨lam, k, a, j'⟩)
    · simp [rtgSub, rtgVal, ofPS]
    · simp only [rtgSub, rtgVal, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp, galPt, rtg_ktEmb_ofPS]
      rw [rtg_galois_per (ψ lam) (hs lam) (ω lam) (hω lam) (hωb lam) σ j, map_sum]
      refine Finset.sum_congr rfl fun j'' _ => ?_
      rw [rtg_sum_filter l a.1 a.2 (fun a' => ofPS (hasse (a.1 - a')
        (twistSer (Fintype.card Fq) (j'.1 + 1) (ω lam j''))) *
          ofPS (PowerSeries.map (fqMap K₀) (hasse a' (rhoG (ψ lam) (ω lam) σ j'' j)))), map_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_mul, mul_comm]
    · have hal : a.1 < l := lt_of_lt_of_le a.2 (hl lam k)
      simp only [rtgSub, rtgVal, map_add, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Function.comp, galPt, rtg_ktEmb_ofPS]
      rw [rtg_galois_arg (ψ lam) (hs lam) (ω lam) (hω lam) (hωb lam) (α lam k) (x lam k)
        (hx0 lam k) (hx lam k) σ, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j'' _ => ?_
      rw [rtg_sum_filter l a.1 hal (fun a' => ofPS (hasse (a.1 - a')
        (twistSer (Fintype.card Fq) (j'.1 + 1) (ω lam j''))) *
          ofPS (PowerSeries.map (fqMap K₀) (hasse a' (cocG (ψ lam) (ω lam) (x lam k) σ j'')))),
        map_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_mul, mul_comm]
  have key' : ∀ i, MvPolynomial.eval₂Hom (RingHom.id _) (ktEmb K₀ ∘ galPt ψ ω nL x l σ)
      (rtgSub ψ ω nL x len l i) = ofPS (PowerSeries.map σr (rtgVal ψ ω nL x len l i)) := key
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_map, RingHom.id_comp]
  simp only [key']
  have hC : (ofPS : PowerSeries (AlgebraicClosure K₀) →+* _).comp PowerSeries.C = HahnSeries.C :=
    RingHom.ext fun r => HahnSeries.ofPowerSeries_C r
  have hfix : MvPolynomial.map σr Φ = Φ := by
    ext m
    rw [MvPolynomial.coeff_map]
    exact hσ m
  have hσC : (PowerSeries.map σr).comp PowerSeries.C = PowerSeries.C.comp σr :=
    RingHom.ext fun r => by simp only [RingHom.comp_apply, PowerSeries.map_C]
  have h1 : PowerSeries.map σr (MvPolynomial.eval₂ PowerSeries.C (rtgVal ψ ω nL x len l) Φ) =
      MvPolynomial.eval₂ PowerSeries.C (fun i => PowerSeries.map σr (rtgVal ψ ω nL x len l i)) Φ := by
    rw [MvPolynomial.hom_eval₂, hσC, ← MvPolynomial.eval₂_map, hfix]
  rw [← hC, ← MvPolynomial.hom_eval₂ Φ PowerSeries.C ofPS, ← h1, hΦ, map_zero, map_zero]

/-- **C-R (L). From a relation to a polynomial on Galois points** (proof of Proposition `columns`,
paragraphs "We detail the descent" and "Embed `Ω`", first half). If the argument columns are
algebraically dependent over `L̄(t)` with the period columns adjoined, there are a finite extension
`K₁ ⊆ L̄` of `K₀`, a length `l` and a polynomial `Ψ` over `M` in the Taylor coordinates that
vanishes at the Galois points of `Aut(L̄/K₁)` but not at some identity point.
Route: write the relation as `Φ(t, P, X) = 0` with `Φ` a polynomial over `L̄` in `t`, finitely many
period entries `P` and the argument entries `X`, some `X`-coefficient nonzero after evaluating
`t, P`; take `l` above all orders occurring; descend `Φ` to `K₁` (`descent_kernel`, rows = the
`t`-coefficients); for `σ` fixing `K₁`: `σ J(U) = J(U) J(ρ(σ))`, `σ J(G) = J(G) + J(U) J(c(σ))`
(`tateTower_galois`, `tate_repr`, `twistSer_tateComb`, `twistSer_galois`, `hasse_mul`, and
`galois_tower` for the cocycle), so `Ψ(A, v) = Φ(t, J(U)·A, J(G) + J(U)·v)` (embedded by
`ktEmb`) vanishes at `galPt σ`; at the identity points `Ψ(1, v) = Φ(t, P, X + J(U) v)`, a nonzero
polynomial in `v` by `affine_subst_ne_zero` (`J(U)` is block triangular in `a` with diagonal blocks
`U_λ`, invertible over `M` since its constant term is invertible, `moore_det_ne_zero`), hence
nonzero at some `K_T`-point (`eq_zero_of_eval_range`). -/
theorem relation_to_galois {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (hs : ∀ lam, (ψ lam).s = 1)
    (ω : ∀ lam, Fin (ψ lam).r → ℕ → AlgebraicClosure K₀)
    (hω : ∀ lam j, ω lam j ∈ TateTower (AlgebraicClosure K₀) (ψ lam))
    (hωb : ∀ lam (a : Fin (ψ lam).r → Fq), ∑ j, algebraMap (RatFunc Fq) (AlgebraicClosure K₀)
      (algebraMap Fq (RatFunc Fq) (a j)) * ω lam j 0 = 0 → a = 0)
    (nL : Fin ℓ → ℕ) (α : ∀ lam, Fin (nL lam) → K₀)
    (x : ∀ lam, Fin (nL lam) → ℕ → AlgebraicClosure K₀)
    (hx0 : ∀ lam k, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k 0) =
      algebraMap K₀ _ (α lam k))
    (hx : ∀ lam k b, evalAdd (Fintype.card Fq) (ψ lam).phiCoeffsG (x lam k (b + 1)) = x lam k b)
    (len : ∀ lam, Fin (nL lam) → ℕ)
    (hdep : ¬ AlgebraicIndependent
      (IntermediateField.adjoin (RatFunc (AlgebraicClosure K₀))
        {z | ∃ (lam : Fin ℓ) (j : Fin (ψ lam).r) (l : ℕ) (idx : Fin l × Fin (ψ lam).r),
          z = HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
            (colSer (Fintype.card Fq) l (ψ lam).r (ω lam j) idx)})
      (fun p : (Σ lam : Fin ℓ, Σ k : Fin (nL lam), Fin (len lam k) × Fin (ψ lam).r) =>
        (HahnSeries.ofPowerSeries ℤ (AlgebraicClosure K₀)
          (colSer (Fintype.card Fq) (len p.1 p.2.1) (ψ p.1).r (x p.1 p.2.1) p.2.2) :
          LaurentSeries (AlgebraicClosure K₀)))) :
    ∃ K₁ : IntermediateField K₀ (AlgebraicClosure K₀), FiniteDimensional K₀ K₁ ∧
      ∃ (l : ℕ) (Ψ : MvPolynomial (GVar ψ nL l) (LaurentSeries (AlgebraicClosure K₀))),
        (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀, (∀ z ∈ K₁, σ z = z) →
          MvPolynomial.eval (ktEmb K₀ ∘ galPt ψ ω nL x l σ) Ψ = 0) ∧
        ∃ v : CIdx ψ nL × Fin l → LaurentSeries Fq,
          MvPolynomial.eval (ktEmb K₀ ∘ idPt ψ nL l v) Ψ ≠ 0 := by
  classical
  obtain ⟨l, hl, Φ, hΦ0, hΦne⟩ := rtg_relation ψ ω nL x len hdep
  let S : Set (AlgebraicClosure K₀) := ↑(Φ.support.image Φ.coeff)
  let K₁ := IntermediateField.adjoin K₀ S
  have hK : FiniteDimensional K₀ K₁ := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  obtain ⟨v, hv⟩ := rtg_idPt ψ hs ω hω hωb nL x len l hl Φ hΦne
  refine ⟨K₁, hK, l, _, fun σ hσ =>
    rtg_galPt ψ hs ω hω hωb nL α x hx0 hx len l hl Φ hΦ0 σ (fun m => ?_), v, hv⟩
  by_cases hm : m ∈ Φ.support
  · exact hσ _ (IntermediateField.subset_adjoin K₀ S
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hm)))
  · have h0 : Φ.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [h0, map_zero]

/- The sorried statement `translate_core` (C-K) that stood here is proved, with the same
statement, as `translate_core_proof` in `Drinfeld/PhaseCZariski.lean` (Zariski route). Its
consumers `galois_vanish_idPt` and `columns_core_aux` moved to `Drinfeld/PhaseCMain.lean`
(opus-wire, 2026-12-24). -/

/-- Substituting the identity linear part: `eval v (idSubst Ψ) = eval (idPt v) Ψ`. -/
def idSubst {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ) :
    GVar ψ nL l → MvPolynomial (CIdx ψ nL × Fin l) (LaurentSeries Fq)
  | .inl i => MvPolynomial.C (idPt ψ nL l 0 (.inl i))
  | .inr i => MvPolynomial.X i

theorem eval_idSubst {ℓ : ℕ} (ψ : Fin ℓ → DrinfeldData Fq K₀) (nL : Fin ℓ → ℕ) (l : ℕ)
    (Ψ : MvPolynomial (GVar ψ nL l) (LaurentSeries Fq)) (v : CIdx ψ nL × Fin l → LaurentSeries Fq) :
    MvPolynomial.eval v (MvPolynomial.bind₁ (idSubst ψ nL l) Ψ) =
      MvPolynomial.eval (idPt ψ nL l v) Ψ := by
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  show MvPolynomial.eval₂Hom _ _ Ψ = MvPolynomial.eval₂Hom _ _ Ψ
  congr 2
  funext i
  rcases i with ⟨⟨lam, j', j⟩, a⟩ | i <;> simp [idSubst, idPt]

end Main

end

end Columns

end DenisAxSchanuel
