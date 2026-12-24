module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Nilpotent
public import UnifiedDrinfeldSchanuel.Drinfeld.NormalSubgroupGL

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C: the central element of Proposition `translate` (abstract part)

Preprint `main.tex`, §`sec:galois`, "Joint translations", first paragraph of the proof of
Proposition `translate`. This file holds the parts of `exists_central` (`PhaseCZariski.lean`) that
do not mention Galois points; it does not import `PhaseCZariski.lean` (which imports it).

* `Tl Ω l = Ω⟦X⟧ ⧸ (X^l)` (definitionally `TlQ` of `PhaseCZariski`), `tlc` the class of a
  coefficient vector (definitionally `tlQ`).
* `pow_eq_zero_of_mem_span_X` (proved): a matrix over `T_l` with entries in `(ε)` has vanishing
  `k`-th power for `k ≥ l`.
* `add_pow_central` (proved): the `p`-power step.
* `exists_central_lift`: the algebraic group input. For a relatively Zariski closed
  subgroup `H` of an algebraic group whose linear parts lie in split `T_l`-algebras `𝒜_i` with
  Zariski dense projections onto the unit groups `𝒜_i^×`, there is `h ∈ H` whose linear parts are
  congruent modulo `ε` to central elements `c_i` of `𝒜_i` with `c_i - 1` invertible.
  PROVED (opus-cl) modulo the general algebraic group leaf `scalar_coord_infinite` (L, the
  reductive input); `image_closed` (closed image of a homomorphism) is PROVED (opus-ic, via
  Chevalley's theorem). B. H. Neumann's covering lemma (`exists_avoid_kernels`) replaces "a torus
  is irreducible" and handles a non-connected
  reduction `H₀` without identity components.

## Why no cheaper route (scalars from Pink's theorem alone)

Pink's theorem (`H_Pink`) is a one-module statement: for each `λ` it gives Galois elements whose
`λ`-block is the scalar `1 + t^c`, but their other blocks are uncontrolled. A Galois point with
central blocks in every `λ` at once would need openness of the joint image, which is not among
the hypotheses. Determinants obstruct the naive substitutes: after a finite extension the
determinant characters of the `ψ_λ` agree (all are Carlitz up to finite order), so for two rank
two modules with `E = k` every point of `H̃` with scalar blocks `(s₁, s₂)` has `s₁² = s₂²`, and a
point with identity second block has `s₁² = 1`, i.e. `s₁ = 1` in characteristic two. Hence a
point which is the identity off one block (which would make commutation with the Galois points
automatic) does not exist in general, and the central torus of the reduction `H₀` is needed.
-/

noncomputable section

namespace DenisAxSchanuel

namespace Central

/-- `T_l = Ω⟦X⟧ ⧸ (X^l)` (definitionally `Columns.TlQ`). -/
abbrev Tl (Ω : Type*) [CommRing Ω] (l : ℕ) : Type _ :=
  PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ l}

/-- The class in `T_l` of a coefficient vector (definitionally `Columns.tlQ`). -/
def tlc {Ω : Type*} [CommRing Ω] (l : ℕ) (f : Fin l → Ω) : Tl Ω l :=
  Ideal.Quotient.mk _ (PowerSeries.mk fun n => if h : n < l then f ⟨n, h⟩ else 0)

/-- The ideal `(ε)` of `T_l`. -/
abbrev epsIdeal (Ω : Type*) [CommRing Ω] (l : ℕ) : Ideal (Tl Ω l) :=
  Ideal.span {Ideal.Quotient.mk _ (PowerSeries.X : PowerSeries Ω)}

/-- Entries of powers of a matrix with entries in an ideal `I` lie in the powers of `I`. -/
theorem pow_entry_mem {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (I : Ideal R) (N : Matrix n n R) (hN : ∀ i j, N i j ∈ I) :
    ∀ k : ℕ, 0 < k → ∀ i j, (N ^ k) i j ∈ I ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro i j
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hN i j
    rw [pow_succ N k, Matrix.mul_apply, pow_succ I k]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_mul (ih hk' i m) (hN m j)

/-- **A matrix over `T_l` with entries in `(ε)` is nilpotent of order `≤ l`.** -/
theorem pow_eq_zero_of_mem_span_X {Ω : Type*} [CommRing Ω] {l : ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (N : Matrix n n (Tl Ω l)) (hN : ∀ i j, N i j ∈ epsIdeal Ω l) {k : ℕ}
    (hk : l ≤ k) : N ^ k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hl : l = 0 := by omega
    subst hl
    have : Subsingleton (Tl Ω 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    exact Subsingleton.elim _ _
  ext i j
  have h := pow_entry_mem _ N hN k hk0 i j
  rw [Ideal.span_singleton_pow, ← map_pow, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have : (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ l})
      (PowerSeries.X ^ k)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ hk
  rw [hc, this, zero_mul]
  rfl

/-- **The `p`-power step.** If `c` commutes with `h` and `h - c` is nilpotent of order `≤ P`
with `P` a power of the characteristic, then `h^P = c^P`. -/
theorem add_pow_central {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (k : ℕ)
    {c h : R} (hc : Commute c h) (hN : (h - c) ^ p ^ k = 0) : h ^ p ^ k = c ^ p ^ k := by
  have hcN : Commute c (h - c) := hc.sub_right (Commute.refl c)
  have := add_pow_char_pow_of_commute p k hcN
  rw [add_sub_cancel, hN, add_zero] at this
  exact this

/-! ### The algebraic group input -/

section Abstract

variable {Ω : Type*} [Field Ω] {V : Type*} {ι : Type*} [Fintype ι] (m : ι → ℕ) (l : ℕ)

/-- Linear part of a point `p : V → Ω`: the `T_l`-matrices whose coefficient `a` of entry
`(j', j)` in block `i` is the coordinate `linIdx i j' j a`. -/
def linPart (linIdx : ∀ i, Fin (m i) → Fin (m i) → Fin l → V) (p : V → Ω) (i : ι) :
    Matrix (Fin (m i)) (Fin (m i)) (Tl Ω l) :=
  Matrix.of fun j' j => tlc l (fun a => p (linIdx i j' j a))

/-- `𝒜` is split: conjugate to a full block diagonal algebra `∏_j M_{s_j}(T_l)`. -/
def IsSplitAlg {n : ℕ} (A : Subalgebra (Tl Ω l) (Matrix (Fin n) (Fin n) (Tl Ω l))) : Prop :=
  ∃ (d : ℕ) (s : Fin d → ℕ) (eq : Fin n ≃ Σ j, Fin (s j))
    (Q : Matrix (Fin n) (Fin n) (Tl Ω l)), IsUnit Q.det ∧
    ∀ M, M ∈ A ↔ ∃ B : ∀ j, Matrix (Fin (s j)) (Fin (s j)) (Tl Ω l),
      M = Q * Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B) * Q⁻¹

/-! #### Split of `exists_central_lift` (opus-cl)

Route. Write `ρ(p) = (B_{ij}(p) mod ε)_{i,j}` for the reductions of the diagonal blocks of
`Q_i⁻¹ · linPart p i · Q_i`. Then `ρ` is a polynomial homomorphism from `H` to the block group
`BlockGL = ∏_{i,j} GL_{s_{ij}}(Ω)`, and the conclusion of `exists_central_lift` only asks for a
point `h ∈ H` with every `ρ(h)_{ij}` a scalar `λ_{ij} ≠ 1` (`c_i = Q_i diag(λ_{ij}) Q_i⁻¹`).

* `image_closed` (PROVED, opus-ic): the image `ρ(H)` of an algebraic group under a polynomial
  homomorphism is Zariski closed (Chevalley constructibility plus `U · U = closure`).
* `scalar_coord_infinite` (L, sorried, the reductive input): for a closed subgroup `H₀` of
  `BlockGL` with Zariski dense projections onto every `∏_j GL_{s_{ij}}`, every scalar coordinate
  `λ_{ij}` (`s_{ij} > 0`) takes infinitely many values on the block scalar points of `H₀`
  (paper: `H₀°` reductive, `Z(H₀°)°` a torus on which every block determinant is nontrivial).
* `exists_avoid_kernels` (proved): B. H. Neumann's lemma (`Subgroup.exists_finiteIndex_of_
  leftCoset_cover`): a group is not the union of finitely many kernels of characters with infinite
  image. This replaces "a torus is irreducible" and handles non-connected `H₀` directly.
* `exists_scalar_point` (proved from the two above): a block scalar point of `H₀` with all
  `λ_{ij} ≠ 1`.
* the wiring in `exists_central_lift` (reduction modulo `ε`, conjugation by `Q_i`, transfer of
  closedness and density). -/

/-- The block group `∏_{i,j} GL_{s_{ij}}(Ω)`. -/
abbrev BlockGL (Ω : Type*) [Field Ω] {ι : Type*} (d : ι → ℕ) (s : ∀ i, Fin (d i) → ℕ) :
    Type _ :=
  ∀ i (j : Fin (d i)), Matrix.GeneralLinearGroup (Fin (s i j)) Ω

/-- Coordinates of a point of `BlockGL`. -/
def blockCoords {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (g : BlockGL Ω d s) : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω :=
  fun x => (g x.1 x.2.1 : Matrix (Fin (s x.1 x.2.1)) (Fin (s x.1 x.2.1)) Ω) x.2.2.1 x.2.2.2

/-- `H₀ ⊆ BlockGL` is Zariski closed (in `BlockGL`). -/
def IsBlockClosed {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Set (BlockGL Ω d s)) : Prop :=
  ∀ g : BlockGL Ω d s,
    (∀ Φ : MvPolynomial (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) Ω,
      (∀ z ∈ H₀, MvPolynomial.eval (blockCoords z) Φ = 0) →
        MvPolynomial.eval (blockCoords g) Φ = 0) → g ∈ H₀

/-- For every `i`, the projection of `H₀` onto `∏_j GL_{s_{ij}}(Ω)` is Zariski dense. -/
def IsBlockDense {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Set (BlockGL Ω d s)) : Prop :=
  ∀ i (Φ : MvPolynomial (Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) Ω),
    (∀ z ∈ H₀, MvPolynomial.eval
      (fun x => (z i x.1 : Matrix (Fin (s i x.1)) (Fin (s i x.1)) Ω) x.2.1 x.2.2) Φ = 0) →
    ∀ g : ∀ j, Matrix.GeneralLinearGroup (Fin (s i j)) Ω, MvPolynomial.eval
      (fun x => (g x.1 : Matrix (Fin (s i x.1)) (Fin (s i x.1)) Ω) x.2.1 x.2.2) Φ = 0

/-- `z` is block scalar with scalars `lam`. -/
def IsBlockScalar {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (z : BlockGL Ω d s) (lam : ∀ i, Fin (d i) → Ω) : Prop :=
  ∀ i j, (z i j : Matrix (Fin (s i j)) (Fin (s i j)) Ω) = Matrix.scalar _ (lam i j)

/-! #### Proof of `image_closed` (opus-ic)

* `RegFn`: functions `f` on `BlockGL` with `det^m · f` polynomial in the coordinates; the
  coordinates of `a g b` and of `a g⁻¹ b` are regular, hence so is any polynomial in them.
* `isBlockClosed_of_dense` (group trick): a subgroup `C` of `BlockGL` which contains a dense open
  subset `{h ≠ 0}` of its closure is closed (`g ∈ closure`, `x ∈ C` with `h(x) h(x⁻¹ g) ≠ 0`).
* `exists_dense_open` (constructible sets): a finite union of sets `V(P) ∖ V(f)` (`P` prime)
  contains a dense open subset `{h ≠ 0}` of its closure (minimal primes, Nullstellensatz).
* `chevalley_points`: Chevalley's theorem (`PrimeSpectrum.isConstructible_range_comap`) at the
  level of `Ω`-points. -/

/-- The polynomial `det` of the block `k`. -/
def blockDetPoly {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (k : Σ i, Fin (d i)) : MvPolynomial (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) Ω :=
  (Matrix.of fun a b : Fin (s k.1 k.2) => MvPolynomial.X ⟨k.1, k.2, a, b⟩).det

theorem eval_blockDetPoly {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ}
    {s : ∀ i, Fin (d i) → ℕ} (g : BlockGL Ω d s) (k : Σ i, Fin (d i)) :
    MvPolynomial.eval (blockCoords g) (blockDetPoly k) =
      (g k.1 k.2 : Matrix (Fin (s k.1 k.2)) (Fin (s k.1 k.2)) Ω).det := by
  rw [blockDetPoly, RingHom.map_det]
  congr 1
  ext a b
  simp [blockCoords]

/-- The product of the block determinants. -/
def blockDet {Ω : Type*} [Field Ω] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {s : ∀ i, Fin (d i) → ℕ} (g : BlockGL Ω d s) : Ω :=
  ∏ k : Σ i, Fin (d i), (g k.1 k.2 : Matrix (Fin (s k.1 k.2)) (Fin (s k.1 k.2)) Ω).det

theorem blockDet_pow_ne_zero {Ω : Type*} [Field Ω] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {s : ∀ i, Fin (d i) → ℕ} (g : BlockGL Ω d s) (m : ℕ) : blockDet g ^ m ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ => (Matrix.isUnits_det_units _).ne_zero)

theorem eval_blockDet {Ω : Type*} [Field Ω] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {s : ∀ i, Fin (d i) → ℕ} (g : BlockGL Ω d s) :
    MvPolynomial.eval (blockCoords g) (∏ k, blockDetPoly k) = blockDet g := by
  simp only [map_prod, eval_blockDetPoly, blockDet]

/-- `f` is regular on `BlockGL`: `det^m · f` is a polynomial in the coordinates. -/
def RegFn {Ω : Type*} [Field Ω] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {s : ∀ i, Fin (d i) → ℕ} (f : BlockGL Ω d s → Ω) : Prop :=
  ∃ (m : ℕ) (Ψ : MvPolynomial (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) Ω),
    ∀ g, MvPolynomial.eval (blockCoords g) Ψ = blockDet g ^ m * f g

section RegFn

variable {Ω' : Type*} [Field Ω'] {ι' : Type*} [Fintype ι'] {d' : ι' → ℕ}
  {s' : ∀ i, Fin (d' i) → ℕ}

theorem RegFn.const (c : Ω') : RegFn (fun _ : BlockGL Ω' d' s' => c) :=
  ⟨0, MvPolynomial.C c, fun g => by simp⟩

theorem RegFn.coord (c : Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) :
    RegFn (fun g : BlockGL Ω' d' s' => blockCoords g c) :=
  ⟨0, MvPolynomial.X c, fun g => by simp⟩

theorem RegFn.add {f₁ f₂ : BlockGL Ω' d' s' → Ω'} (h₁ : RegFn f₁) (h₂ : RegFn f₂) :
    RegFn (fun g => f₁ g + f₂ g) := by
  obtain ⟨m₁, Ψ₁, h₁⟩ := h₁
  obtain ⟨m₂, Ψ₂, h₂⟩ := h₂
  refine ⟨m₁ + m₂, Ψ₁ * (∏ k, blockDetPoly k) ^ m₂ + Ψ₂ * (∏ k, blockDetPoly k) ^ m₁,
    fun g => ?_⟩
  simp only [map_add, map_mul, map_pow, eval_blockDet, h₁, h₂]
  ring

theorem RegFn.mul {f₁ f₂ : BlockGL Ω' d' s' → Ω'} (h₁ : RegFn f₁) (h₂ : RegFn f₂) :
    RegFn (fun g => f₁ g * f₂ g) := by
  obtain ⟨m₁, Ψ₁, h₁⟩ := h₁
  obtain ⟨m₂, Ψ₂, h₂⟩ := h₂
  refine ⟨m₁ + m₂, Ψ₁ * Ψ₂, fun g => ?_⟩
  simp only [map_mul, h₁, h₂]
  ring

theorem RegFn.sum {κ : Type*} (S : Finset κ) (f : κ → BlockGL Ω' d' s' → Ω')
    (h : ∀ k ∈ S, RegFn (f k)) : RegFn (fun g => ∑ k ∈ S, f k g) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using RegFn.const (d' := d') (s' := s') (0 : Ω')
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem RegFn.eval
    (F : BlockGL Ω' d' s' → (Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) → Ω')
    (hF : ∀ c, RegFn fun g => F g c)
    (Φ : MvPolynomial (Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) Ω') :
    RegFn fun g => MvPolynomial.eval (F g) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simpa using RegFn.const (d' := d') (s' := s') a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hF c)

theorem RegFn.inv_coord (c : Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) :
    RegFn (fun g : BlockGL Ω' d' s' => blockCoords g⁻¹ c) := by
  classical
  obtain ⟨i, j, a, b⟩ := c
  refine ⟨1, (∏ k ∈ Finset.univ.erase ⟨i, j⟩, blockDetPoly k) *
    (Matrix.of fun a b : Fin (s' i j) => (MvPolynomial.X ⟨i, j, a, b⟩ :
      MvPolynomial (Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) Ω')).adjugate a b,
    fun g => ?_⟩
  set M : Matrix (Fin (s' i j)) (Fin (s' i j)) Ω' :=
    (g i j : Matrix (Fin (s' i j)) (Fin (s' i j)) Ω')
  have hadj : MvPolynomial.eval (blockCoords g) ((Matrix.of fun a b : Fin (s' i j) =>
      (MvPolynomial.X ⟨i, j, a, b⟩ : MvPolynomial (Σ i, Σ j : Fin (d' i),
        Fin (s' i j) × Fin (s' i j)) Ω')).adjugate a b) = M.adjugate a b := by
    have := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval (blockCoords g))
      (Matrix.of fun a b : Fin (s' i j) => (MvPolynomial.X ⟨i, j, a, b⟩ :
        MvPolynomial (Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) Ω'))) a) b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this]
    congr 2
    ext a b
    simp [blockCoords, M]
  have hinv : blockCoords g⁻¹ ⟨i, j, a, b⟩ = M⁻¹ a b := by
    simp only [blockCoords, Pi.inv_apply, Matrix.coe_units_inv, M]
  have hdet : IsUnit M.det := Matrix.isUnits_det_units _
  beta_reduce
  rw [map_mul, hadj, map_prod, hinv, pow_one, blockDet,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨i, j⟩)]
  simp only [eval_blockDetPoly]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  change _ = M.det * _ * (Ring.inverse M.det * _)
  rw [mul_comm M.det, mul_assoc, ← mul_assoc M.det, Ring.mul_inverse_cancel _ hdet, one_mul]

theorem RegFn.conj_coord (a b : BlockGL Ω' d' s') (T : BlockGL Ω' d' s' → BlockGL Ω' d' s')
    (hT : ∀ c, RegFn fun g => blockCoords (T g) c) :
    ∀ c, RegFn fun g => blockCoords (a * T g * b) c := by
  rintro ⟨i, j, u, v⟩
  have e : ∀ g, blockCoords (a * T g * b) ⟨i, j, u, v⟩ = ∑ w', ∑ w,
      blockCoords a ⟨i, j, u, w⟩ * blockCoords (T g) ⟨i, j, w, w'⟩ *
        blockCoords b ⟨i, j, w', v⟩ := by
    intro g
    simp only [blockCoords, Pi.mul_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
  simp only [e]
  exact RegFn.sum _ _ fun w' _ => RegFn.sum _ _ fun w _ =>
    ((RegFn.const _).mul (hT _)).mul (RegFn.const _)

/-- Polynomials in the coordinates of `a g b` are regular. -/
theorem regFn_conj (a b : BlockGL Ω' d' s')
    (Φ : MvPolynomial (Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) Ω') :
    RegFn fun g => MvPolynomial.eval (blockCoords (a * g * b)) Φ :=
  RegFn.eval _ (RegFn.conj_coord a b id RegFn.coord) Φ

/-- Polynomials in the coordinates of `a g⁻¹ b` are regular. -/
theorem regFn_conj_inv (a b : BlockGL Ω' d' s')
    (Φ : MvPolynomial (Σ i, Σ j : Fin (d' i), Fin (s' i j) × Fin (s' i j)) Ω') :
    RegFn fun g => MvPolynomial.eval (blockCoords (a * g⁻¹ * b)) Φ :=
  RegFn.eval _ (RegFn.conj_coord a b (·⁻¹) RegFn.inv_coord) Φ

end RegFn

/-- **The group trick.** A subgroup `C` of `BlockGL` containing a dense open subset
`{h ≠ 0}` of its closure is closed. -/
theorem isBlockClosed_of_dense {Ω : Type*} [Field Ω] {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {s : ∀ i, Fin (d i) → ℕ} (C : Set (BlockGL Ω d s)) (h1 : 1 ∈ C)
    (hmul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C) (hinv : ∀ a ∈ C, a⁻¹ ∈ C)
    (h : MvPolynomial (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) Ω)
    (ha : ∀ y : BlockGL Ω d s, (∀ Φ, (∀ z ∈ C, MvPolynomial.eval (blockCoords z) Φ = 0) →
      MvPolynomial.eval (blockCoords y) Φ = 0) → MvPolynomial.eval (blockCoords y) h ≠ 0 →
        y ∈ C)
    (hb : ∀ Φ, (∀ z ∈ C, MvPolynomial.eval (blockCoords z) (h * Φ) = 0) →
      ∀ z ∈ C, MvPolynomial.eval (blockCoords z) Φ = 0) :
    IsBlockClosed C := by
  set Y : Set (BlockGL Ω d s) := {y | ∀ Φ, (∀ z ∈ C, MvPolynomial.eval (blockCoords z) Φ = 0) →
      MvPolynomial.eval (blockCoords y) Φ = 0} with hY
  have hCY : ∀ z ∈ C, z ∈ Y := fun z hz Φ hΦ => hΦ z hz
  have hCYmul : ∀ c ∈ C, ∀ y ∈ Y, c * y ∈ Y := by
    intro c hc y hy Φ hΦ
    obtain ⟨m, Ψ, hΨ⟩ := regFn_conj c 1 Φ
    beta_reduce at hΨ
    have := hy Ψ (fun z hz => by rw [hΨ, mul_one, hΦ _ (hmul c hc z hz), mul_zero])
    rw [hΨ, mul_one] at this
    exact (mul_eq_zero.mp this).resolve_left (blockDet_pow_ne_zero _ _)
  have hYmul : ∀ y ∈ Y, ∀ y' ∈ Y, y * y' ∈ Y := by
    intro y hy y' hy' Φ hΦ
    obtain ⟨m, Ψ, hΨ⟩ := regFn_conj 1 y' Φ
    beta_reduce at hΨ
    have := hy Ψ (fun z hz => by rw [hΨ, one_mul, hCYmul z hz y' hy' Φ hΦ, mul_zero])
    rw [hΨ, one_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (blockDet_pow_ne_zero _ _)
  intro g hg
  have hgY : g ∈ Y := hg
  obtain ⟨m, h', hh'⟩ := regFn_conj_inv 1 g h
  beta_reduce at hh'
  have hnzd : ∀ Φ, (∀ z ∈ C, MvPolynomial.eval (blockCoords z) (h' * Φ) = 0) →
      ∀ z ∈ C, MvPolynomial.eval (blockCoords z) Φ = 0 := by
    intro Φ hΦ
    obtain ⟨m', Ψ, hΨ⟩ := regFn_conj_inv g 1 Φ
    beta_reduce at hΨ
    have hΨC : ∀ z ∈ C, MvPolynomial.eval (blockCoords z) (h * Ψ) = 0 := by
      intro z hz
      have hx : g * z⁻¹ ∈ Y := hYmul g hgY _ (hCY _ (hinv z hz))
      have := hx _ hΦ
      rw [map_mul, hh'] at this
      have e : 1 * (g * z⁻¹)⁻¹ * g = z := by group
      rw [e] at this
      rw [map_mul, hΨ, mul_one]
      rcases mul_eq_zero.mp this with h0 | h0
      · rw [(mul_eq_zero.mp h0).resolve_left (blockDet_pow_ne_zero _ _), zero_mul]
      · rw [h0, mul_zero, mul_zero]
    have hΨY := hb Ψ hΨC
    intro x hx
    have hz : x⁻¹ * g ∈ Y := hYmul _ (hCY _ (hinv x hx)) g hgY
    have := hz Ψ hΨY
    rw [hΨ] at this
    have e : g * (x⁻¹ * g)⁻¹ * 1 = x := by group
    rw [e] at this
    exact (mul_eq_zero.mp this).resolve_left (blockDet_pow_ne_zero _ _)
  have hex : ∃ x ∈ C, MvPolynomial.eval (blockCoords x) (h * h') ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have A1 : ∀ z ∈ C, MvPolynomial.eval (blockCoords z) (h' * 1) = 0 :=
      hb (h' * 1) (fun z hz => by rw [mul_one]; exact hcon z hz)
    have A2 := hnzd 1 A1 1 h1
    simp at A2
  obtain ⟨x, hx, hne⟩ := hex
  rw [map_mul] at hne
  have hz : x⁻¹ * g ∈ Y := hYmul _ (hCY _ (hinv x hx)) g hgY
  have hzC : x⁻¹ * g ∈ C := by
    refine ha _ hz ?_
    have := right_ne_zero_of_mul hne
    rw [hh', one_mul] at this
    exact right_ne_zero_of_mul this
  have := hmul x hx _ hzC
  rwa [mul_inv_cancel_left] at this

theorem aeval_self_eq_eval {Ω : Type*} [Field Ω] {τ : Type*} (y : τ → Ω)
    (p : MvPolynomial τ Ω) : MvPolynomial.aeval y p = MvPolynomial.eval y p := rfl

/-- **Constructible sets contain a dense open subset of their closure.** If `C` is a finite union
of sets `V(P) ∖ V(f)` with `P` prime, there is `h` such that `{h ≠ 0}` meets the closure of `C`
inside `C` and is dense in it (`h` is a nonzerodivisor modulo the vanishing ideal). -/
theorem exists_dense_open {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {τ : Type*} [Finite τ]
    (C : Set (τ → Ω)) (pcs : Set (Ideal (MvPolynomial τ Ω) × MvPolynomial τ Ω))
    (hfin : pcs.Finite) (hprime : ∀ pc ∈ pcs, pc.1.IsPrime)
    (hC : ∀ y, y ∈ C ↔ ∃ pc ∈ pcs, y ∈ MvPolynomial.zeroLocus Ω pc.1 ∧
      MvPolynomial.eval y pc.2 ≠ 0) :
    ∃ h : MvPolynomial τ Ω,
      (∀ y ∈ MvPolynomial.zeroLocus Ω (MvPolynomial.vanishingIdeal Ω C),
        MvPolynomial.eval y h ≠ 0 → y ∈ C) ∧
      (∀ Φ, h * Φ ∈ MvPolynomial.vanishingIdeal Ω C → Φ ∈ MvPolynomial.vanishingIdeal Ω C) := by
  classical
  set I := MvPolynomial.vanishingIdeal Ω C with hI
  have hmf := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial τ Ω) I
  set Ms := hmf.toFinset
  have hMs : ∀ P, P ∈ Ms ↔ P ∈ I.minimalPrimes := fun P => hmf.mem_toFinset
  -- every minimal prime of `I` is one of the pieces
  have hpiece : ∀ P ∈ I.minimalPrimes, ∃ f, (P, f) ∈ pcs ∧ f ∉ P := by
    intro P hP
    have hPprime : P.IsPrime := hP.1.1
    let pcs' := hfin.toFinset.filter (fun pc => pc.2 ∉ pc.1)
    have hinf : pcs'.inf (fun pc => pc.1) ≤ P := by
      refine le_trans ?_ hP.1.2
      intro Φ hΦ
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      obtain ⟨pc, hpc, hy1, hy2⟩ := (hC y).mp hy
      have hpc' : pc ∈ pcs' := by
        simp only [pcs', Finset.mem_filter, hfin.mem_toFinset]
        refine ⟨hpc, fun hf => hy2 ?_⟩
        rw [← aeval_self_eq_eval]
        exact hy1 _ hf
      exact hy1 Φ ((Finset.inf_le (f := fun pc => pc.1) hpc') hΦ)
    obtain ⟨pc, hpc, hle⟩ := (Ideal.IsPrime.inf_le' hPprime).mp hinf
    simp only [pcs', Finset.mem_filter, hfin.mem_toFinset] at hpc
    have := hprime pc hpc.1
    have hIle : I ≤ pc.1 := by
      intro Φ hΦ
      have hmem : Φ * pc.2 ∈ MvPolynomial.vanishingIdeal Ω (MvPolynomial.zeroLocus Ω pc.1) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro y hy
        rw [aeval_self_eq_eval, map_mul]
        by_cases hfy : MvPolynomial.eval y pc.2 = 0
        · rw [hfy, mul_zero]
        · have : y ∈ C := (hC y).mpr ⟨pc, hpc.1, hy, hfy⟩
          rw [← aeval_self_eq_eval, hΦ y this, zero_mul]
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hmem
      exact ((hprime pc hpc.1).mem_or_mem hmem).resolve_right hpc.2
    have hPle : P ≤ pc.1 := hP.2 ⟨hprime pc hpc.1, hIle⟩ hle
    have hEq : pc.1 = P := le_antisymm hle hPle
    refine ⟨pc.2, ?_, hEq ▸ hpc.2⟩
    rw [← hEq]
    exact hpc.1
  -- separating elements
  have hE : ∀ P ∈ I.minimalPrimes, ∃ e, e ∈ (Ms.erase P).prod id ∧ e ∉ P := by
    intro P hP
    by_contra hcon
    push Not at hcon
    obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.prod_le hP.1.1).mp hcon
    have hQm : Q ∈ I.minimalPrimes := (hMs Q).mp (Finset.mem_of_mem_erase hQ)
    have : P ≤ Q := hP.2 hQm.1 hQP
    exact Finset.ne_of_mem_erase hQ (le_antisymm hQP this)
  let fP : Ideal (MvPolynomial τ Ω) → MvPolynomial τ Ω := fun P =>
    if hP : P ∈ I.minimalPrimes then Classical.choose (hpiece P hP) else 0
  let eP : Ideal (MvPolynomial τ Ω) → MvPolynomial τ Ω := fun P =>
    if hP : P ∈ I.minimalPrimes then Classical.choose (hE P hP) else 0
  have hfP : ∀ P ∈ I.minimalPrimes, (P, fP P) ∈ pcs ∧ fP P ∉ P := by
    intro P hP
    simp only [fP, hP, ↓reduceDIte]
    exact Classical.choose_spec (hpiece P hP)
  have heP : ∀ P ∈ I.minimalPrimes, eP P ∈ (Ms.erase P).prod id ∧ eP P ∉ P := by
    intro P hP
    simp only [eP, hP, ↓reduceDIte]
    exact Classical.choose_spec (hE P hP)
  have hother : ∀ P ∈ Ms, ∀ Q ∈ Ms, Q ≠ P → eP Q ∈ P := by
    intro P hP Q hQ hne
    have h1 := (heP Q ((hMs Q).mp hQ)).1
    exact (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hne.symm, hP⟩)) (Ideal.prod_le_inf h1)
  refine ⟨∑ P ∈ Ms, eP P * fP P, ?_, ?_⟩
  · intro y hy hhy
    have hle : I ≤ RingHom.ker (MvPolynomial.eval y) := fun p hp => by
      rw [RingHom.mem_ker, ← aeval_self_eq_eval]
      exact hy p hp
    have : (RingHom.ker (MvPolynomial.eval y)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le hle
    rw [map_sum] at hhy
    obtain ⟨Q, hQ, hQne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hhy
    rw [map_mul] at hQne
    have hQP : Q = P := by
      by_contra hne
      exact left_ne_zero_of_mul hQne (hPle (hother P ((hMs P).mpr hP) Q hQ hne))
    subst hQP
    refine (hC y).mpr ⟨(Q, fP Q), (hfP Q hP).1, fun p hp => ?_, right_ne_zero_of_mul hQne⟩
    rw [aeval_self_eq_eval]
    exact hPle hp
  · intro Φ hΦ
    have hnotin : ∀ P ∈ Ms, ∑ P ∈ Ms, eP P * fP P ∉ P := by
      intro P hP hh
      have hPm := (hMs P).mp hP
      rw [← Finset.add_sum_erase Ms _ hP] at hh
      have hrest : ∑ Q ∈ Ms.erase P, eP Q * fP Q ∈ P :=
        Ideal.sum_mem _ fun Q hQ => Ideal.mul_mem_right _ _
          (hother P hP Q (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ))
      have := (Ideal.add_mem_iff_left _ hrest).mp hh
      rcases hPm.1.1.mem_or_mem this with h1 | h1
      · exact (heP P hPm).2 h1
      · exact (hfP P hPm).2 h1
    have hrad : Φ ∈ I.radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.mpr fun P hP => ?_
      exact (hP.1.1.mem_or_mem (hP.1.2 hΦ)).resolve_left (hnotin P ((hMs P).mpr hP))
    obtain ⟨n, hn⟩ := hrad
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hn ⊢
    intro y hy
    have := hn y hy
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this

/-- Splitting the basic constructible pieces `V(g) ∖ V(f)` along the minimal primes of `(g)`. -/
theorem exists_prime_pieces {Ω : Type*} [Field Ω] {τ : Type*} [Finite τ] (C : Set (τ → Ω))
    (S0 : PrimeSpectrum.ConstructibleSetData (MvPolynomial τ Ω))
    (hC : ∀ y, y ∈ C ↔ ∃ B ∈ S0, (∀ i, MvPolynomial.eval y (B.g i) = 0) ∧
      MvPolynomial.eval y B.f ≠ 0) :
    ∃ pcs : Set (Ideal (MvPolynomial τ Ω) × MvPolynomial τ Ω), pcs.Finite ∧
      (∀ pc ∈ pcs, pc.1.IsPrime) ∧
      ∀ y, y ∈ C ↔ ∃ pc ∈ pcs, y ∈ MvPolynomial.zeroLocus Ω pc.1 ∧
        MvPolynomial.eval y pc.2 ≠ 0 := by
  classical
  refine ⟨⋃ B ∈ (S0 : Set (PrimeSpectrum.BasicConstructibleSetData (MvPolynomial τ Ω))),
    (fun P => (P, B.f)) ''
    (Ideal.span (Set.range B.g)).minimalPrimes, ?_, ?_, ?_⟩
  · exact S0.finite_toSet.biUnion fun B _ =>
      (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).image _
  · intro pc hpc
    simp only [Set.mem_iUnion, Set.mem_image] at hpc
    obtain ⟨B, _, P, hP, rfl⟩ := hpc
    exact hP.1.1
  · intro y
    rw [hC y]
    constructor
    · rintro ⟨B, hB, hg, hf⟩
      have : (RingHom.ker (MvPolynomial.eval y)).IsPrime := RingHom.ker_isPrime _
      have hle : Ideal.span (Set.range B.g) ≤ RingHom.ker (MvPolynomial.eval y) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hg i
      obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le hle
      refine ⟨(P, B.f), ?_, fun p hp => hPle hp, hf⟩
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨B, hB, P, hP, rfl⟩
    · rintro ⟨pc, hpc, hy, hf⟩
      simp only [Set.mem_iUnion, Set.mem_image] at hpc
      obtain ⟨B, hB, P, hP, rfl⟩ := hpc
      exact ⟨B, hB, fun i => hy _ (hP.1.2 (Ideal.subset_span ⟨i, rfl⟩)), hf⟩

/-- **Chevalley's theorem at the level of `Ω`-points.** The image of the zero set of an ideal
under a polynomial map is a finite union of sets `V(g) ∖ V(f)`. -/
theorem chevalley_points {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {σ τ : Type*} [Finite σ]
    [Finite τ] (R : τ → MvPolynomial σ Ω) (K : Ideal (MvPolynomial σ Ω)) :
    ∃ S0 : PrimeSpectrum.ConstructibleSetData (MvPolynomial τ Ω), ∀ y : τ → Ω,
      (∃ x ∈ MvPolynomial.zeroLocus Ω K, ∀ t, MvPolynomial.eval x (R t) = y t) ↔
        ∃ B ∈ S0, (∀ i, MvPolynomial.eval y (B.g i) = 0) ∧ MvPolynomial.eval y B.f ≠ 0 := by
  classical
  let φ : MvPolynomial τ Ω →+* MvPolynomial σ Ω ⧸ K :=
    (Ideal.Quotient.mk K).comp (MvPolynomial.aeval R).toRingHom
  have hφC : φ.comp (algebraMap Ω (MvPolynomial τ Ω)) = algebraMap Ω (MvPolynomial σ Ω ⧸ K) := by
    ext a
    change Ideal.Quotient.mk K (MvPolynomial.aeval R (MvPolynomial.C a)) = _
    rw [MvPolynomial.aeval_C]
    exact Ideal.Quotient.mk_algebraMap Ω K a
  have hφ : φ.FinitePresentation := by
    refine RingHom.FinitePresentation.of_finiteType.mp
      (RingHom.FiniteType.of_comp_finiteType (f := algebraMap Ω (MvPolynomial τ Ω)) ?_)
    rw [hφC]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨S0, hS0⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hφ)
  refine ⟨S0, fun y => ?_⟩
  have hyp : (RingHom.ker (MvPolynomial.eval y)).IsPrime := RingHom.ker_isPrime _
  let my : PrimeSpectrum (MvPolynomial τ Ω) := ⟨RingHom.ker (MvPolynomial.eval y), hyp⟩
  have hR : (∃ B ∈ S0, (∀ i, MvPolynomial.eval y (B.g i) = 0) ∧
      MvPolynomial.eval y B.f ≠ 0) ↔ my ∈ S0.toSet := by
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
      PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, exists_prop]
    refine exists_congr fun B => and_congr_right fun _ => and_congr ?_ Iff.rfl
    simp only [Set.range_subset_iff]
    rfl
  rw [hR, hS0]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hK : K ≤ RingHom.ker (MvPolynomial.eval x) := fun p hp => by
      rw [RingHom.mem_ker, ← aeval_self_eq_eval]
      exact hx p hp
    let ψ : MvPolynomial σ Ω ⧸ K →+* Ω := Ideal.Quotient.lift K (MvPolynomial.eval x) hK
    have hψ : ψ.comp φ = MvPolynomial.eval y := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change MvPolynomial.eval x (MvPolynomial.aeval R (MvPolynomial.C a)) = _
        simp
      · intro t
        change MvPolynomial.eval x (MvPolynomial.aeval R (MvPolynomial.X t)) = _
        simp [hxy t]
    have hQ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
    refine ⟨⟨RingHom.ker ψ, hQ⟩, ?_⟩
    ext1
    change Ideal.comap φ (RingHom.ker ψ) = _
    rw [RingHom.comap_ker, hψ]
  · rintro ⟨Q, hQ⟩
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q.asIdeal Q.2.ne_top
    have hM' := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk K)
      Ideal.Quotient.mk_surjective (K := M)
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM'
    have hmem : ∀ p, Ideal.Quotient.mk K p ∈ M → MvPolynomial.eval x p = 0 := by
      intro p hp
      have : p ∈ Ideal.comap (Ideal.Quotient.mk K) M := hp
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at this
      exact this
    refine ⟨x, fun p hp => ?_, fun t => ?_⟩
    · rw [aeval_self_eq_eval]
      exact hmem p (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact M.zero_mem)
    · have h1 : MvPolynomial.X t - MvPolynomial.C (y t) ∈ my.asIdeal := by
        simp [my, RingHom.mem_ker]
      rw [← hQ] at h1
      have h2 := hmem _ (hQM h1)
      simpa [φ, sub_eq_zero] using h2

/-- **The image of an algebraic group under a polynomial homomorphism is closed** (PROVED,
opus-ic).
`H` is a subgroup (for the polynomial law `mul`) of the principal open set `{D ≠ 0}`, closed in
it; `ρ` agrees on `H` with polynomials `R` and is multiplicative on `H`. Then `ρ(H)` is Zariski
closed in `BlockGL` (Milne, *Algebraic groups*, Prop. 1.41 / Borel, *Linear algebraic groups*,
Cor. 1.4: Chevalley's theorem gives a dense open `U ⊆ closure(ρ H)` inside `ρ H`, and
`closure(ρ H) = U · U`). -/
theorem image_closed {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {V : Type*} [Finite V]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (mul : (V → Ω) → (V → Ω) → (V → Ω))
    (hmulpoly : ∃ F : V → MvPolynomial (V ⊕ V) Ω,
      ∀ p q v, mul p q v = MvPolynomial.eval (Sum.elim p q) (F v))
    (e : V → Ω) (hassoc : ∀ p q r, mul (mul p q) r = mul p (mul q r))
    (he_left : ∀ p, mul e p = p) (he_right : ∀ p, mul p e = p)
    (D : MvPolynomial V Ω) (H : Set (V → Ω)) (heH : e ∈ H)
    (hHmul : ∀ p ∈ H, ∀ q ∈ H, mul p q ∈ H)
    (hHinv : ∀ p ∈ H, ∃ q ∈ H, mul p q = e ∧ mul q p = e)
    (hHD : ∀ p ∈ H, MvPolynomial.eval p D ≠ 0)
    (hHclosed : ∀ p ∈ MvPolynomial.zeroLocus Ω (MvPolynomial.vanishingIdeal Ω H),
      MvPolynomial.eval p D ≠ 0 → p ∈ H)
    (ρ : (V → Ω) → BlockGL Ω d s)
    (R : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → MvPolynomial V Ω)
    (hR : ∀ p ∈ H, ∀ x, blockCoords (ρ p) x = MvPolynomial.eval p (R x))
    (hρmul : ∀ p ∈ H, ∀ q ∈ H, ρ (mul p q) = ρ p * ρ q) :
    IsBlockClosed (ρ '' H) := by
  classical
  have hρe : ρ e = 1 := by
    have h2 := hρmul e heH e heH
    rw [he_left] at h2
    exact mul_left_cancel (a := ρ e) (by rw [mul_one]; exact h2.symm)
  have hcinj : Function.Injective
      (blockCoords : BlockGL Ω d s → (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω) := by
    intro g g' hgg'
    funext i j
    apply Units.ext
    ext a b
    exact congrFun hgg' ⟨i, j, a, b⟩
  -- the image as a set of coordinate vectors, described by Chevalley's theorem
  set Cc : Set ((Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω) :=
    blockCoords '' (ρ '' H) with hCc
  let K : Ideal (MvPolynomial (Option V) Ω) := Ideal.span
    ((MvPolynomial.rename some '' (MvPolynomial.vanishingIdeal Ω H : Set (MvPolynomial V Ω))) ∪
      {MvPolynomial.X none * MvPolynomial.rename some D - 1})
  obtain ⟨S0, hS0⟩ := chevalley_points (fun x => MvPolynomial.rename some (R x)) K
  have hCcS : ∀ y, y ∈ Cc ↔ ∃ B ∈ S0, (∀ i, MvPolynomial.eval y (B.g i) = 0) ∧
      MvPolynomial.eval y B.f ≠ 0 := by
    intro y
    rw [← hS0 y]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun o => o.elim (MvPolynomial.eval p D)⁻¹ p, ?_, fun t => ?_⟩
      · intro φ hφ
        rw [aeval_self_eq_eval]
        revert φ
        change K ≤ RingHom.ker _
        rw [Ideal.span_le]
        rintro φ (⟨g, hg, rfl⟩ | hφ)
        · change MvPolynomial.eval _ (MvPolynomial.rename some g) = 0
          rw [MvPolynomial.eval_rename]
          exact hg p hp
        · rw [Set.mem_singleton_iff] at hφ
          subst hφ
          change MvPolynomial.eval _ (MvPolynomial.X none * MvPolynomial.rename some D - 1) = 0
          rw [map_sub, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X, map_one]
          exact sub_eq_zero.mpr (inv_mul_cancel₀ (hHD p hp))
      · rw [MvPolynomial.eval_rename]
        exact (hR p hp t).symm
    · rintro ⟨x, hx, hxy⟩
      have hp : x ∘ some ∈ H := by
        refine hHclosed _ (fun g hg => ?_) ?_
        · rw [aeval_self_eq_eval, ← MvPolynomial.eval_rename, ← aeval_self_eq_eval]
          exact hx _ (Ideal.subset_span (Or.inl ⟨g, hg, rfl⟩))
        · intro h0
          have := hx _ (Ideal.subset_span (Or.inr rfl))
          rw [aeval_self_eq_eval, map_sub, map_mul, MvPolynomial.eval_rename, h0, mul_zero,
            map_one, zero_sub, neg_eq_zero] at this
          exact one_ne_zero this
      refine ⟨ρ (x ∘ some), ⟨_, hp, rfl⟩, funext fun t => ?_⟩
      rw [hR _ hp t, ← hxy t, MvPolynomial.eval_rename]
  obtain ⟨pcs, hfin, hprime, hpcs⟩ := exists_prime_pieces Cc S0 hCcS
  obtain ⟨h, ha, hb⟩ := exists_dense_open Cc pcs hfin hprime hpcs
  refine isBlockClosed_of_dense _ ⟨e, heH, hρe⟩ ?_ ?_ h ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨mul p q, hHmul p hp q hq, hρmul p hp q hq⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq, -⟩ := hHinv p hp
    refine ⟨q, hq, ?_⟩
    have h2 := hρmul p hp q hq
    rw [hpq, hρe] at h2
    exact eq_inv_of_mul_eq_one_right h2.symm
  · intro y hy hhy
    have hyC : blockCoords y ∈ Cc := by
      refine ha _ (fun Φ hΦ => ?_) hhy
      rw [aeval_self_eq_eval]
      refine hy Φ fun z hz => ?_
      rw [← aeval_self_eq_eval]
      exact hΦ _ ⟨z, hz, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hyC
    rwa [← hcinj hzy]
  · intro Φ hΦ z hz
    have := hb Φ (by
      rintro _ ⟨w, hw, rfl⟩
      rw [aeval_self_eq_eval]
      exact hΦ w hw)
    rw [← aeval_self_eq_eval]
    exact this _ ⟨z, hz, rfl⟩

/-! #### Split of `scalar_coord_infinite` (opus-sd): the abstract group route

Write `G_i = ∏_j GL_{s_{ij}}(Ω)` and `Z` for the block scalars.

* `proj_surjective` (from `image_closed` and density): `π_i(H₀) = G_i` for every `i`.
* `scalar_mul_commutator` (pure group theory, from the normal subgroup theorem for `GL_n`): a
  subgroup `H₀ ≤ ∏_i G_i` with all `π_i` onto satisfies `H₀ = (H₀ ∩ Z) · ⁅H₀, H₀⁆`. Induction
  over the finite set `T` of already treated indices (`scalar_mul_commutator_step`): for a new
  index `i₀`, `NA = π_{i₀}(H₀ ∩ ker π_T)` and `Q = π_{i₀}(⁅H₀, H₀⁆ ∩ ker π_T)` are normal in
  `G_{i₀}`, and for every block `j` either `π_j(NA)` is scalar or `Q ⊇ SL_{s_{i₀ j}}` in the block
  `j` (`block_dichotomy`, two applications of the normal subgroup theorem and the commutator
  `[1 + E₀₁, diag(t, 1, …)] = 1 + (1 - t) E₀₁`). `GL_n / Z` has trivial centre
  (`scalar_of_comm_scalar`), so the scalar part of an element can be lifted and corrected.
* `scalar_coord_infinite`: `det_{ij}` kills `⁅H₀, H₀⁆`, is onto `Ω^×` on `H₀`, and equals
  `λ_{ij}^{s_{ij}}` on `H₀ ∩ Z`, so `λ_{ij}` takes infinitely many values. -/

open Matrix in
/-- **The normal subgroup theorem** (`DenisAxSchanuel.NormalSubgroupGL.
normal_subgroup_GL_scalar_or_SL`, opus-sl/opus-sl2, restated here under a local name):
a normal subgroup of `GL_n(F)`, `n ≥ 2`, is scalar or contains `SL_n(F)`. -/
theorem normal_subgroup_GL_scalar_or_SL_bb {F : Type*} [Field F]
    (hF : Infinite F ∨ 4 ≤ Nat.card F) {n : ℕ}
    (hn : 2 ≤ n) (N : Subgroup (GeneralLinearGroup (Fin n) F)) [N.Normal] :
    (∀ g ∈ N, ∃ c : F, (g : Matrix (Fin n) (Fin n) F) = scalar (Fin n) c) ∨
      (∀ g : GeneralLinearGroup (Fin n) F, (g : Matrix (Fin n) (Fin n) F).det = 1 → g ∈ N) :=
  NormalSubgroupGL.normal_subgroup_GL_scalar_or_SL hF hn N

open Matrix in
/-- Scalar as a centre membership in `GL_n`. -/
theorem mem_center_GL_iff {F : Type*} [Field F] {n : ℕ} (g : GeneralLinearGroup (Fin n) F) :
    g ∈ Subgroup.center (GeneralLinearGroup (Fin n) F) ↔
      ∃ c : F, (g : Matrix (Fin n) (Fin n) F) = scalar (Fin n) c := by
  rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

open Matrix in
/-- For `n < 2` every element of `GL_n` is scalar. -/
theorem center_of_lt_two {F : Type*} [Field F] {n : ℕ} (hn : n < 2)
    (a : GeneralLinearGroup (Fin n) F) : a ∈ Subgroup.center (GeneralLinearGroup (Fin n) F) := by
  rw [mem_center_GL_iff]
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact ⟨0, by ext p; exact p.elim0⟩
  · refine ⟨(a : Matrix (Fin 1) (Fin 1) F) 0 0, ?_⟩
    ext p q
    fin_cases p; fin_cases q
    simp

open Matrix in
/-- A commutator in `GL_n` (`n ≥ 2`) of a determinant one element that is not scalar:
`[1 + E₀₁, diag(t, 1, …, 1)]` for `t ≠ 0, 1`. -/
theorem exists_comm_not_center {F : Type*} [Field F] [Infinite F] {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : GeneralLinearGroup (Fin n) F, (x : Matrix (Fin n) (Fin n) F).det = 1 ∧
      x * y * x⁻¹ * y⁻¹ ∉ Subgroup.center (GeneralLinearGroup (Fin n) F) := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  obtain ⟨ht0, ht1⟩ := ht
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let w : Fin n → F := fun k => if k = i0 then t else 1
  have hw : (diagonal w).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    intro k _
    simp only [w]
    split_ifs <;> simp [ht0]
  have hx : (transvection i0 i1 (1 : F)).det ≠ 0 := by
    rw [det_transvection_of_ne _ _ h01]; exact one_ne_zero
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hx, GeneralLinearGroup.mkOfDetNeZero _ hw,
    by simp [det_transvection_of_ne _ _ h01], ?_⟩
  intro hc
  obtain ⟨a, ha⟩ := (mem_center_GL_iff _).mp hc
  set x := GeneralLinearGroup.mkOfDetNeZero _ hx
  set y := GeneralLinearGroup.mkOfDetNeZero _ hw
  have hxy : x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
  have hm := congrArg Units.val hxy
  rw [Units.val_mul _ (y * x), ha] at hm
  simp only [Units.val_mul] at hm
  have hxv : (x : Matrix (Fin n) (Fin n) F) = transvection i0 i1 1 := rfl
  have hyv : (y : Matrix (Fin n) (Fin n) F) = diagonal w := rfl
  rw [hxv, hyv] at hm
  have e00 := congrFun (congrFun hm i0) i0
  have e01 := congrFun (congrFun hm i0) i1
  have T00 : transvection i0 i1 (1 : F) i0 i0 = 1 := by
    simp [transvection, h01.symm]
  have T01 : transvection i0 i1 (1 : F) i0 i1 = 1 := by
    simp [transvection, h01]
  have w0 : w i0 = t := by simp [w]
  have w1 : w i1 = 1 := by simp [w, h01.symm]
  simp only [mul_diagonal, scalar_apply, diagonal_mul, T00, T01, w0, w1] at e00 e01
  have ha1 : a = 1 := by
    have : (a - 1) * t = 0 := by linear_combination -e00
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h ht0
  subst ha1
  exact ht1 (by linear_combination -e01)

open Matrix in
/-- `GL_n(F) / Z` has trivial centre (`F` infinite). -/
theorem center_of_comm_center {F : Type*} [Field F] [Infinite F] {n : ℕ}
    (a : GeneralLinearGroup (Fin n) F)
    (h : ∀ x, a * x * a⁻¹ * x⁻¹ ∈ Subgroup.center (GeneralLinearGroup (Fin n) F)) :
    a ∈ Subgroup.center (GeneralLinearGroup (Fin n) F) := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [mem_center_GL_iff]
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact ⟨0, by ext p; exact p.elim0⟩
    · refine ⟨(a : Matrix (Fin 1) (Fin 1) F) 0 0, ?_⟩
      ext p q
      fin_cases p; fin_cases q
      simp
  let C := Subgroup.upperCentralSeries (GeneralLinearGroup (Fin n) F) 2
  have hC : ∀ b, b ∈ C ↔ ∀ x, b * x * b⁻¹ * x⁻¹ ∈ Subgroup.center (GeneralLinearGroup (Fin n) F) := by
    intro b
    rw [show C = Subgroup.upperCentralSeries _ (1 + 1) from rfl,
      Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
    rfl
  rcases normal_subgroup_GL_scalar_or_SL_bb (Or.inl ‹Infinite F›) hn C with hs | hsl
  · exact (mem_center_GL_iff a).mpr (hs a ((hC a).mpr h))
  · exfalso
    obtain ⟨x, y, hx, hxy⟩ := exists_comm_not_center (F := F) hn
    exact hxy ((hC x).mp (hsl x hx) y)

open Matrix in
/-- Over an algebraically closed field every element of `GL_n` is a scalar times an element of
determinant one. -/
theorem exists_det_one_mul_center {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ}
    (g : GeneralLinearGroup (Fin n) F) :
    ∃ m : GeneralLinearGroup (Fin n) F, (m : Matrix (Fin n) (Fin n) F).det = 1 ∧
      g * m ∈ Subgroup.center (GeneralLinearGroup (Fin n) F) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by simp, (mem_center_GL_iff _).mpr ⟨0, by ext p; exact p.elim0⟩⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g : Matrix (Fin n) (Fin n) F).det hn
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact GeneralLinearGroup.det_ne_zero g (by rw [← hc, zero_pow hn.ne'])
  refine ⟨g⁻¹ * GeneralLinearGroup.scalar (Fin n) (Units.mk0 c hc0), ?_, ?_⟩
  · have h1 := congrArg Units.val (map_mul GeneralLinearGroup.det g⁻¹
      (GeneralLinearGroup.scalar (Fin n) (Units.mk0 c hc0)))
    rw [GeneralLinearGroup.det_scalar, map_inv] at h1
    rw [← GeneralLinearGroup.val_det_apply, h1]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Fintype.card_fin, hc]
    rw [Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply, inv_mul_cancel₀
      (GeneralLinearGroup.det_ne_zero g)]
  · rw [mul_inv_cancel_left]
    exact (mem_center_GL_iff _).mpr ⟨c, rfl⟩

section ScalarStep

variable {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}

open scoped commutatorElement

/-- `NA = π_{i₀}(H₀ ∩ ker π_T)`. -/
def stepNA (H₀ : Subgroup (BlockGL Ω d s)) (T : Finset ι) (i₀ : ι) :
    Subgroup (∀ j : Fin (d i₀), Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω) where
  carrier := {a | ∃ n ∈ H₀, n i₀ = a ∧ ∀ i ∈ T, n i = 1}
  one_mem' := ⟨1, H₀.one_mem, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨n, hn, rfl, hnT⟩ ⟨m, hm, rfl, hmT⟩
    exact ⟨n * m, H₀.mul_mem hn hm, rfl, fun i hi => by simp [hnT i hi, hmT i hi]⟩
  inv_mem' := by
    rintro a ⟨n, hn, rfl, hnT⟩
    exact ⟨n⁻¹, H₀.inv_mem hn, rfl, fun i hi => by simp [hnT i hi]⟩

/-- `Q = π_{i₀}(⁅H₀, H₀⁆ ∩ ker π_T)`. -/
def stepQ (H₀ : Subgroup (BlockGL Ω d s)) (T : Finset ι) (i₀ : ι) :
    Subgroup (∀ j : Fin (d i₀), Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω) :=
  stepNA ⁅H₀, H₀⁆ T i₀

/-- `NA` (for any `K` normalised by `H₀`) is normal in `G_{i₀}` when `π_{i₀}(H₀) = G_{i₀}`. -/
theorem stepNA_normal (H₀ K : Subgroup (BlockGL Ω d s))
    (hK : ∀ g ∈ H₀, ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hsurj : ∀ i (g : ∀ j : Fin (d i), Matrix.GeneralLinearGroup (Fin (s i j)) Ω),
      ∃ h ∈ H₀, h i = g)
    (T : Finset ι) (i₀ : ι) : (stepNA K T i₀).Normal := by
  constructor
  rintro a ⟨k, hk, rfl, hkT⟩ g
  obtain ⟨h, hh, rfl⟩ := hsurj i₀ g
  exact ⟨h * k * h⁻¹, hK h hh k hk, rfl, fun i hi => by simp [hkT i hi]⟩

theorem commutator_le_self (H₀ : Subgroup (BlockGL Ω d s)) : ⁅H₀, H₀⁆ ≤ H₀ :=
  Subgroup.commutator_le.mpr fun a ha b hb =>
    H₀.mul_mem (H₀.mul_mem (H₀.mul_mem ha hb) (H₀.inv_mem ha)) (H₀.inv_mem hb)

theorem conj_mem_commutator (H₀ : Subgroup (BlockGL Ω d s)) :
    ∀ g ∈ H₀, ∀ k ∈ ⁅H₀, H₀⁆, g * k * g⁻¹ ∈ ⁅H₀, H₀⁆ := by
  intro g hg k hk
  have h1 : g * k * g⁻¹ = ⁅g, k⁆ * k := by simp [commutatorElement_def, mul_assoc]
  rw [h1]
  exact ⁅H₀, H₀⁆.mul_mem (Subgroup.commutator_mem_commutator hg (commutator_le_self H₀ hk)) hk

/-- The block dichotomy. -/
theorem block_dichotomy [IsAlgClosed Ω] (H₀ : Subgroup (BlockGL Ω d s))
    (hsurj : ∀ i (g : ∀ j : Fin (d i), Matrix.GeneralLinearGroup (Fin (s i j)) Ω),
      ∃ h ∈ H₀, h i = g)
    (T : Finset ι) (i₀ : ι) (hi₀ : i₀ ∉ T) (j : Fin (d i₀)) :
    (∀ a ∈ stepNA H₀ T i₀, a j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω)) ∨
      (∀ g : Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω,
        (g : Matrix (Fin (s i₀ j)) (Fin (s i₀ j)) Ω).det = 1 →
          Pi.mulSingle j g ∈ stepQ H₀ T i₀) := by
  classical
  by_cases hr : ∀ a ∈ stepNA H₀ T i₀,
      a j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω)
  · exact Or.inl hr
  right
  push Not at hr
  obtain ⟨a, ha, haj⟩ := hr
  have hn : 2 ≤ s i₀ j := by
    by_contra hlt
    exact haj (center_of_lt_two (by omega) _)
  haveI hNA : (stepNA H₀ T i₀).Normal :=
    stepNA_normal H₀ H₀ (fun g hg k hk => H₀.mul_mem (H₀.mul_mem hg hk) (H₀.inv_mem hg))
      hsurj T i₀
  haveI hQ : (stepQ H₀ T i₀).Normal :=
    stepNA_normal H₀ ⁅H₀, H₀⁆ (conj_mem_commutator H₀) hsurj T i₀
  let ev := Pi.evalMonoidHom (fun j' => Matrix.GeneralLinearGroup (Fin (s i₀ j')) Ω) j
  have hev : Function.Surjective ev := fun g => ⟨Pi.mulSingle j g, by simp [ev]⟩
  let P := (stepNA H₀ T i₀).map ev
  haveI : P.Normal := hNA.map ev hev
  have hP : ∀ g : Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω,
      (g : Matrix (Fin (s i₀ j)) (Fin (s i₀ j)) Ω).det = 1 → g ∈ P := by
    rcases normal_subgroup_GL_scalar_or_SL_bb (Or.inl inferInstance) hn P with hs | hsl
    · exact absurd ((mem_center_GL_iff _).mpr (hs (a j) ⟨a, ha, rfl⟩)) haj
    · exact hsl
  let M := (stepQ H₀ T i₀).comap
    (MonoidHom.mulSingle (fun j' => Matrix.GeneralLinearGroup (Fin (s i₀ j')) Ω) j)
  haveI : M.Normal := hQ.comap _
  rcases normal_subgroup_GL_scalar_or_SL_bb (Or.inl inferInstance) hn M with hs | hsl
  · exfalso
    obtain ⟨x, y, hx, hxy⟩ := exists_comm_not_center (F := Ω) hn
    obtain ⟨a', ⟨n', hn', rfl, hn'T⟩, ha'j⟩ := hP x hx
    obtain ⟨y', hy', hy'i⟩ := hsurj i₀ (Pi.mulSingle j y)
    have hmem : x * y * x⁻¹ * y⁻¹ ∈ M := by
      refine ⟨⁅n', y'⁆, Subgroup.commutator_mem_commutator hn' hy', ?_, fun i hi => ?_⟩
      · funext k
        simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, hy'i,
          MonoidHom.mulSingle_apply]
        by_cases hk : k = j
        · subst hk
          simp only [Pi.mulSingle_eq_same]
          simp only [ev, Pi.evalMonoidHom_apply] at ha'j
          rw [ha'j]
        · simp [Pi.mulSingle_eq_of_ne hk]
      · simp [commutatorElement_def, hn'T i hi]
    exact hxy ((mem_center_GL_iff _).mpr (hs _ hmem))
  · exact hsl

/-- Correction by `Q`: an element whose rigid blocks are scalar becomes block scalar after
multiplication by an element of `Q`. -/
theorem exists_stepQ_correction [IsAlgClosed Ω] (H₀ : Subgroup (BlockGL Ω d s))
    (hsurj : ∀ i (g : ∀ j : Fin (d i), Matrix.GeneralLinearGroup (Fin (s i j)) Ω),
      ∃ h ∈ H₀, h i = g)
    (T : Finset ι) (i₀ : ι) (hi₀ : i₀ ∉ T)
    (b : ∀ j : Fin (d i₀), Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω)
    (hb : ∀ j, (∀ a ∈ stepNA H₀ T i₀,
        a j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω)) →
      b j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω)) :
    ∃ q ∈ stepQ H₀ T i₀, ∀ j,
      (b * q) j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω) := by
  classical
  have hdich := block_dichotomy H₀ hsurj T i₀ hi₀
  choose m hm1 hmc using fun j => exists_det_one_mul_center (b j)
  let q : ∀ j : Fin (d i₀), Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω := fun j =>
    if (∀ a ∈ stepNA H₀ T i₀,
        a j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω)) then 1 else m j
  refine ⟨q, ?_, fun j => ?_⟩
  · have hle : Subgroup.pi Set.univ (fun j => (stepQ H₀ T i₀).comap
        (MonoidHom.mulSingle (fun j' => Matrix.GeneralLinearGroup (Fin (s i₀ j')) Ω) j)) ≤
        stepQ H₀ T i₀ :=
      Subgroup.pi_le_iff.mpr fun j => Subgroup.map_comap_le _ _
    refine hle fun j _ => ?_
    change Pi.mulSingle j (q j) ∈ stepQ H₀ T i₀
    simp only [q]
    split_ifs with hr
    · rw [Pi.mulSingle_one]; exact Subgroup.one_mem _
    · exact (hdich j).resolve_left hr _ (hm1 j)
  · simp only [Pi.mul_apply, q]
    split_ifs with hr
    · rw [mul_one]; exact hb j hr
    · exact hmc j

/-- The induction step of `scalar_mul_commutator`. -/
theorem scalar_mul_commutator_step [IsAlgClosed Ω] [DecidableEq ι]
    (H₀ : Subgroup (BlockGL Ω d s))
    (hsurj : ∀ i (g : ∀ j : Fin (d i), Matrix.GeneralLinearGroup (Fin (s i j)) Ω),
      ∃ h ∈ H₀, h i = g)
    (T : Finset ι) (i₀ : ι) (hi₀ : i₀ ∉ T)
    (hT : ∀ h ∈ H₀, ∃ z ∈ H₀, ∃ c ∈ ⁅H₀, H₀⁆,
      (∀ i ∈ T, ∀ j, z i j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i j)) Ω)) ∧
        ∀ i ∈ T, h i = (z * c) i) :
    ∀ h ∈ H₀, ∃ z ∈ H₀, ∃ c ∈ ⁅H₀, H₀⁆,
      (∀ i ∈ insert i₀ T, ∀ j,
        z i j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i j)) Ω)) ∧
        ∀ i ∈ insert i₀ T, h i = (z * c) i := by
  classical
  have hcomm : ∀ (U : Finset ι) (w : BlockGL Ω d s), (∀ i ∈ U, ∀ j,
      w i j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i j)) Ω)) →
      ∀ i ∈ U, ∀ y : BlockGL Ω d s, w i * y i = y i * w i :=
    fun U w hw i hi y => funext fun j => (Subgroup.mem_center_iff.mp (hw i hi j) (y i j)).symm
  intro h hh
  obtain ⟨z, hz, c, hc, hzT, hhT⟩ := hT h hh
  -- the scalar part `z` is lifted: its `i₀`-component is block scalar modulo `Q`
  have hb : ∀ j, (∀ a ∈ stepNA H₀ T i₀,
      a j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω)) →
      z i₀ j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i₀ j)) Ω) := by
    intro j hr
    refine center_of_comm_center _ fun x => ?_
    obtain ⟨x', hx', hx'i⟩ := hsurj i₀ (Pi.mulSingle j x)
    have hmem : (z * x' * z⁻¹ * x'⁻¹) i₀ ∈ stepNA H₀ T i₀ := by
      refine ⟨z * x' * z⁻¹ * x'⁻¹, H₀.mul_mem (H₀.mul_mem (H₀.mul_mem hz hx') (H₀.inv_mem hz))
        (H₀.inv_mem hx'), rfl, fun i hi => ?_⟩
      simp only [Pi.mul_apply, Pi.inv_apply, hcomm T z hzT i hi x', mul_inv_cancel_right,
        mul_inv_cancel, Pi.one_apply]
    have := hr _ hmem
    simpa [hx'i] using this
  obtain ⟨q, ⟨c', hc', rfl, hc'T⟩, hbq⟩ := exists_stepQ_correction H₀ hsurj T i₀ hi₀ _ hb
  have hc'H := commutator_le_self H₀ hc'
  -- the remainder lies in `NA`
  set h' := (z * c' * c)⁻¹ * h with hh'
  have hh'H : h' ∈ H₀ := H₀.mul_mem (H₀.inv_mem (H₀.mul_mem (H₀.mul_mem hz hc'H)
    (commutator_le_self H₀ hc))) hh
  have hh'T : ∀ i ∈ T, h' i = 1 := by
    intro i hi
    simp only [hh', Pi.mul_apply, Pi.inv_apply, hc'T i hi, mul_one, hhT i hi]
    exact inv_mul_cancel _
  obtain ⟨q2, ⟨c2, hc2, rfl, hc2T⟩, haq⟩ := exists_stepQ_correction H₀ hsurj T i₀ hi₀ (h' i₀)
    (fun j hr => hr _ ⟨h', hh'H, rfl, hh'T⟩)
  set z'' := h' * c2 with hz''
  have hz''cent : ∀ i ∈ insert i₀ T, ∀ j,
      z'' i j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i j)) Ω) := by
    intro i hi j
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact haq j
    · simp [hz'', hh'T i hi, hc2T i hi]
  refine ⟨z * c' * z'', H₀.mul_mem (H₀.mul_mem hz hc'H)
    (H₀.mul_mem hh'H (commutator_le_self H₀ hc2)), c * c2⁻¹,
    ⁅H₀, H₀⁆.mul_mem hc (⁅H₀, H₀⁆.inv_mem hc2), fun i hi j => ?_, fun i hi => ?_⟩
  · rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Subgroup.mul_mem _ (hbq j) (hz''cent _ hi j)
    · have := hzT i hi' j
      simp only [Pi.mul_apply, hc'T i hi', mul_one]
      simpa [hz'', hh'T i hi', hc2T i hi'] using this
  · have hh2 : h = z * c' * c * (z'' * c2⁻¹) := by
      simp only [hz'', hh', mul_inv_cancel_right, mul_inv_cancel_left]
    have hcz := hcomm _ z'' hz''cent i hi c
    rw [hh2]
    simp only [Pi.mul_apply, Pi.inv_apply] at hcz ⊢
    rw [show z i * c' i * c i * (z'' i * (c2 i)⁻¹) = z i * c' i * (c i * z'' i) * (c2 i)⁻¹ by
      group, ← hcz]
    group

end ScalarStep

/-- **`H₀ = (H₀ ∩ Z) · ⁅H₀, H₀⁆`** for a subgroup of `BlockGL` all of whose projections `π_i` are
onto (`Ω` algebraically closed). -/
theorem scalar_mul_commutator {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Subgroup (BlockGL Ω d s))
    (hsurj : ∀ i (g : ∀ j : Fin (d i), Matrix.GeneralLinearGroup (Fin (s i j)) Ω),
      ∃ h ∈ H₀, h i = g) :
    ∀ h ∈ H₀, ∃ z ∈ H₀, ∃ c ∈ ⁅H₀, H₀⁆,
      (∀ i j, z i j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i j)) Ω)) ∧
        h = z * c := by
  classical
  have key : ∀ U : Finset ι, ∀ h ∈ H₀, ∃ z ∈ H₀, ∃ c ∈ ⁅H₀, H₀⁆,
      (∀ i ∈ U, ∀ j, z i j ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (s i j)) Ω)) ∧
        ∀ i ∈ U, h i = (z * c) i := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun h _ => ⟨h, ‹_›, 1, Subgroup.one_mem _, by simp, by simp⟩
    | insert i₀ T hi₀ ih => exact scalar_mul_commutator_step H₀ hsurj T i₀ hi₀ ih
  intro h hh
  obtain ⟨z, hz, c, hc, hzc, hzh⟩ := key Finset.univ h hh
  exact ⟨z, hz, c, hc, fun i j => hzc i (Finset.mem_univ _) j,
    funext fun i => hzh i (Finset.mem_univ _)⟩

section ProjSurj

variable {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}

/-- The block matrices of a coordinate vector. -/
def coordMat (p : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω) (i : ι) (j : Fin (d i)) :
    Matrix (Fin (s i j)) (Fin (s i j)) Ω :=
  fun a b => p ⟨i, j, a, b⟩

/-- Blockwise matrix multiplication of coordinate vectors. -/
def coordMul (p q : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω) :
    (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω :=
  fun x => (coordMat p x.1 x.2.1 * coordMat q x.1 x.2.1) x.2.2.1 x.2.2.2

theorem coordMat_coordMul (p q : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω)
    (i : ι) (j : Fin (d i)) :
    coordMat (coordMul p q) i j = coordMat p i j * coordMat q i j := rfl

theorem coordMat_blockCoords (g : BlockGL Ω d s) (i : ι) (j : Fin (d i)) :
    coordMat (blockCoords g) i j = (g i j : Matrix (Fin (s i j)) (Fin (s i j)) Ω) := rfl

theorem coord_ext {p q : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω}
    (h : ∀ i j, coordMat p i j = coordMat q i j) : p = q := by
  funext x
  obtain ⟨i, j, a, b⟩ := x
  exact congrFun (congrFun (h i j) a) b

/-- The polynomial `∏_{i,j} det` on block coordinates. -/
noncomputable def coordDet [Fintype ι] :
    MvPolynomial (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) Ω :=
  ∏ k : (Σ i, Fin (d i)), Matrix.det (Matrix.of fun a b =>
    (MvPolynomial.X ⟨k.1, k.2, a, b⟩ :
      MvPolynomial (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) Ω))

theorem eval_coordDet [Fintype ι] (p : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → Ω) :
    MvPolynomial.eval p (coordDet (Ω := Ω) (d := d) (s := s)) =
      ∏ k : (Σ i, Fin (d i)), (coordMat p k.1 k.2).det := by
  rw [coordDet, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [coordMat]

end ProjSurj

/-- The projections of a closed subgroup with dense projections are onto (`image_closed`). -/
theorem proj_surjective {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Subgroup (BlockGL Ω d s)) (hcl : IsBlockClosed (H₀ : Set (BlockGL Ω d s)))
    (hdense : IsBlockDense (H₀ : Set (BlockGL Ω d s))) (i : ι)
    (g : ∀ j : Fin (d i), Matrix.GeneralLinearGroup (Fin (s i j)) Ω) : ∃ h ∈ H₀, h i = g := by
  classical
  let V := Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)
  let e : V → Ω := blockCoords (1 : BlockGL Ω d s)
  let H : Set (V → Ω) := blockCoords '' (H₀ : Set (BlockGL Ω d s))
  have hdet : ∀ (p : V → Ω), MvPolynomial.eval p coordDet ≠ 0 →
      ∀ i' j', (coordMat p i' j').det ≠ 0 := by
    intro p hp i' j'
    rw [eval_coordDet, Finset.prod_ne_zero_iff] at hp
    exact hp ⟨i', j'⟩ (Finset.mem_univ _)
  have hHD : ∀ p ∈ H, MvPolynomial.eval p coordDet ≠ 0 := by
    rintro _ ⟨z, -, rfl⟩
    rw [eval_coordDet, Finset.prod_ne_zero_iff]
    intro k _
    exact Matrix.GeneralLinearGroup.det_ne_zero (z k.1 k.2)
  let d' : Unit → ℕ := fun _ => d i
  let s' : ∀ u, Fin (d' u) → ℕ := fun _ j => s i j
  let ρ : (V → Ω) → BlockGL Ω d' s' := fun p _ j =>
    if h : (coordMat p i j).det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero _ h else 1
  have hρ : ∀ z : BlockGL Ω d s, ρ (blockCoords z) = fun _ j => z i j := by
    intro z
    funext u j
    simp only [ρ, coordMat_blockCoords, ne_eq, Matrix.GeneralLinearGroup.det_ne_zero,
      not_false_eq_true, dif_pos]
    ext a b
    rfl
  have hcl' := image_closed (V := V) (ι := Unit) (d := d') (s := s') coordMul
    ⟨fun x => ∑ k : Fin (s x.1 x.2.1), MvPolynomial.X (Sum.inl ⟨x.1, x.2.1, x.2.2.1, k⟩) *
      MvPolynomial.X (Sum.inr ⟨x.1, x.2.1, k, x.2.2.2⟩), fun p q x => by
        simp [coordMul, coordMat, Matrix.mul_apply]⟩
    e (fun p q r => coord_ext fun i' j' => by
        simp only [coordMat_coordMul, Matrix.mul_assoc])
    (fun p => coord_ext fun i' j' => by
        simp only [coordMat_coordMul, e, coordMat_blockCoords, Pi.one_apply, Units.val_one,
          Matrix.one_mul])
    (fun p => coord_ext fun i' j' => by
        simp only [coordMat_coordMul, e, coordMat_blockCoords, Pi.one_apply, Units.val_one,
          Matrix.mul_one])
    coordDet H ⟨1, H₀.one_mem, rfl⟩
    (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      refine ⟨z * w, H₀.mul_mem hz hw, coord_ext fun i' j' => ?_⟩
      simp only [coordMat_coordMul, coordMat_blockCoords, Pi.mul_apply, Units.val_mul])
    (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨blockCoords z⁻¹, ⟨z⁻¹, H₀.inv_mem hz, rfl⟩, coord_ext fun i' j' => ?_,
        coord_ext fun i' j' => ?_⟩
      · simp only [coordMat_coordMul, coordMat_blockCoords, e, Pi.inv_apply, Pi.one_apply,
          Units.val_one, ← Units.val_mul, mul_inv_cancel]
      · simp only [coordMat_coordMul, coordMat_blockCoords, e, Pi.inv_apply, Pi.one_apply,
          Units.val_one, ← Units.val_mul, inv_mul_cancel])
    hHD
    (by
      intro p hp hpD
      let z : BlockGL Ω d s := fun i' j' =>
        Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hdet p hpD i' j')
      have hzp : blockCoords z = p := coord_ext fun i' j' => rfl
      refine ⟨z, hcl z fun Φ hΦ => ?_, hzp⟩
      rw [hzp]
      refine hp Φ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hΦ w hw)
    ρ (fun x => MvPolynomial.X ⟨i, x.2.1, x.2.2.1, x.2.2.2⟩)
    (by
      rintro _ ⟨z, -, rfl⟩ x
      rw [hρ]
      simp [blockCoords])
    (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
      obtain ⟨_, -, hzw⟩ : ∃ y ∈ H₀, blockCoords y = coordMul (blockCoords z) (blockCoords w) :=
        ⟨z * w, H₀.mul_mem hz hw, coord_ext fun i' j' => by
          simp only [coordMat_coordMul, coordMat_blockCoords, Pi.mul_apply, Units.val_mul]⟩
      have : coordMul (blockCoords z) (blockCoords w) = blockCoords (z * w) :=
        coord_ext fun i' j' => by
          simp only [coordMat_coordMul, coordMat_blockCoords, Pi.mul_apply, Units.val_mul]
      rw [this, hρ, hρ, hρ]
      rfl)
  let g' : BlockGL Ω d' s' := fun _ => g
  obtain ⟨p, ⟨h, hh, rfl⟩, hpg⟩ : g' ∈ ρ '' H := by
    refine hcl' g' fun Φ hΦ => ?_
    let ren : (Σ u : Unit, Σ j : Fin (d' u), Fin (s' u j) × Fin (s' u j)) →
        (Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) := fun x => ⟨x.2.1, x.2.2⟩
    have key := hdense i (MvPolynomial.rename ren Φ) (by
      intro z hz
      rw [MvPolynomial.eval_rename]
      have := hΦ _ ⟨blockCoords z, ⟨z, hz, rfl⟩, rfl⟩
      rw [hρ] at this
      exact this) g
    rw [MvPolynomial.eval_rename] at key
    exact key
  refine ⟨h, hh, ?_⟩
  have := congrFun hpg ()
  rw [hρ] at this
  exact this

/-- **(L) The reductive input: scalar coordinates of a closed subgroup with dense block
projections take infinitely many values.** Paper route: the projections of `H₀` onto
`P_i = ∏_j GL_{s_{ij}}` are closed and dense, hence onto, and so are those of `H₀°`; the unipotent
radical of `H₀°` maps to normal connected unipotent subgroups of the `P_i`, hence is trivial, so
`H₀° = Z° · D` is reductive; `det_{ij}` is trivial on `D` and onto on `H₀°`, so the scalar
character `λ_{ij}` (with `λ_{ij}^{s_{ij}} = det_{ij}`) is nontrivial on the torus `Z° ⊆ H₀`, whose
image is then all of `Ω^×`. -/
theorem scalar_coord_infinite {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Subgroup (BlockGL Ω d s)) (hcl : IsBlockClosed (H₀ : Set (BlockGL Ω d s)))
    (hdense : IsBlockDense (H₀ : Set (BlockGL Ω d s))) (i : ι) (j : Fin (d i))
    (hs : 0 < s i j) :
    {t : Ω | ∃ z ∈ H₀, ∃ lam, IsBlockScalar z lam ∧ lam i j = t}.Infinite := by
  classical
  intro hfin
  have hsurj := proj_surjective H₀ hcl hdense
  let φ : BlockGL Ω d s →* Ωˣ := Matrix.GeneralLinearGroup.det.comp
    ((Pi.evalMonoidHom (fun j' => Matrix.GeneralLinearGroup (Fin (s i j')) Ω) j).comp
      (Pi.evalMonoidHom (fun i' => ∀ j' : Fin (d i'),
        Matrix.GeneralLinearGroup (Fin (s i' j')) Ω) i))
  have hker : ⁅H₀, H₀⁆ ≤ φ.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
      mul_comm]
  have hsub : {u : Ω | u ≠ 0} ⊆ (fun t => t ^ s i j) ''
      {t : Ω | ∃ z ∈ H₀, ∃ lam, IsBlockScalar z lam ∧ lam i j = t} := by
    intro u hu
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u hs
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hu (by rw [← hc, zero_pow hs.ne'])
    obtain ⟨h, hh, hhi⟩ := hsurj i (fun j' => Matrix.GeneralLinearGroup.scalar (Fin (s i j'))
      (Units.mk0 c hc0))
    obtain ⟨z, hz, cc, hcc, hzc, rfl⟩ := scalar_mul_commutator H₀ hsurj h hh
    have hlam : ∀ i' j', ∃ t : Ω, (z i' j' : Matrix (Fin (s i' j')) (Fin (s i' j')) Ω) =
        Matrix.scalar _ t := fun i' j' => (mem_center_GL_iff _).mp (hzc i' j')
    choose lam hlam using hlam
    refine ⟨lam i j, ⟨z, hz, lam, hlam, rfl⟩, ?_⟩
    have h1 : φ cc = 1 := hker hcc
    have h2 : φ (z * cc) = Units.mk0 c hc0 ^ s i j := by
      simp only [φ, MonoidHom.comp_apply, Pi.evalMonoidHom_apply] at hhi ⊢
      rw [hhi, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [map_mul, h1, mul_one] at h2
    have h3 := congrArg Units.val h2
    simp only [φ, MonoidHom.comp_apply, Pi.evalMonoidHom_apply,
      Matrix.GeneralLinearGroup.val_det_apply, hlam i j, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Units.val_pow_eq_pow_val, Units.val_mk0] at h3
    simp only
    rw [h3, hc]
  have hfin2 : {u : Ω | u ≠ 0}.Finite := (hfin.image _).subset hsub
  apply Set.infinite_univ (α := Ω)
  refine (hfin2.insert 0).subset fun u _ => ?_
  by_cases hu : u = 0
  · exact Or.inl hu
  · exact Or.inr hu

open Pointwise in
/-- **B. H. Neumann.** Finitely many characters with infinite image have a common non-kernel
point. -/
theorem exists_avoid_kernels {C : Type*} [Group C] {M : Type*} [Group M] {κ : Type*}
    (S : Finset κ) (χ : κ → C →* M) (hinf : ∀ k ∈ S, (Set.range (χ k)).Infinite) :
    ∃ c : C, ∀ k ∈ S, χ k c ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hcov : ⋃ k ∈ S, (1 : C) • ((χ k).ker : Set C) = Set.univ := by
    ext c
    simp only [one_smul, Set.mem_iUnion, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_univ,
      iff_true]
    obtain ⟨k, hk, h⟩ := hcon c
    exact ⟨k, hk, h⟩
  obtain ⟨k, hk, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
  have h1 := hfi.index_ne_zero
  rw [Subgroup.index_ker] at h1
  have : Finite (χ k).range := Nat.finite_of_card_ne_zero h1
  apply hinf k hk
  rw [← MonoidHom.coe_range]
  exact Set.toFinite _

/-- The inverse of a scalar unit matrix is scalar. -/
theorem scalar_inv_mem {Ω : Type*} [Field Ω] {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) Ω)
    (t : Ω) (hg : (g : Matrix (Fin n) (Fin n) Ω) = Matrix.scalar _ t) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) Ω) : Matrix (Fin n) (Fin n) Ω) =
      Matrix.scalar _ t⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  have ht : t ≠ 0 := by
    intro h0
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have := g.isUnit.map (Matrix.detMonoidHom (n := Fin n) (R := Ω))
    simp only [Matrix.coe_detMonoidHom, hg, h0, map_zero, Matrix.det_zero] at this
    exact not_isUnit_zero this
  have h1 : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) Ω) : Matrix (Fin n) (Fin n) Ω) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hg] at h1
  calc ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) Ω) : Matrix (Fin n) (Fin n) Ω)
      = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) Ω) : Matrix (Fin n) (Fin n) Ω) *
          (Matrix.scalar _ t * Matrix.scalar _ t⁻¹) := by
        rw [← map_mul, mul_inv_cancel₀ ht, map_one, mul_one]
    _ = Matrix.scalar _ t⁻¹ := by rw [← mul_assoc, h1, one_mul]

/-- The subgroup of block scalar points of `H₀`. -/
def scalarSubgroup {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Subgroup (BlockGL Ω d s)) : Subgroup (BlockGL Ω d s) where
  carrier := {z | z ∈ H₀ ∧ ∃ lam, IsBlockScalar z lam}
  one_mem' := ⟨H₀.one_mem, fun _ _ => 1, fun i j => by simp⟩
  mul_mem' := by
    rintro z w ⟨hz, lz, hlz⟩ ⟨hw, lw, hlw⟩
    refine ⟨H₀.mul_mem hz hw, fun i j => lz i j * lw i j, fun i j => ?_⟩
    simp only [Pi.mul_apply, Units.val_mul, hlz i j, hlw i j, map_mul]
  inv_mem' := by
    rintro z ⟨hz, lz, hlz⟩
    exact ⟨H₀.inv_mem hz, fun i j => (lz i j)⁻¹, fun i j => scalar_inv_mem _ _ (hlz i j)⟩

/-- The scalar of a block scalar point is a matrix entry. -/
theorem scalar_entry {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    {z : BlockGL Ω d s} {lam : ∀ i, Fin (d i) → Ω} (h : IsBlockScalar z lam) (i : ι)
    (j : Fin (d i)) (hs : 0 < s i j) :
    (z i j : Matrix (Fin (s i j)) (Fin (s i j)) Ω) ⟨0, hs⟩ ⟨0, hs⟩ = lam i j := by
  rw [h i j]; simp

/-- Scalars of block scalar points are nonzero. -/
theorem scalar_entry_ne_zero {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ}
    {s : ∀ i, Fin (d i) → ℕ} (z : BlockGL Ω d s) (lam : ∀ i, Fin (d i) → Ω)
    (h : IsBlockScalar z lam) (i : ι) (j : Fin (d i)) (hs : 0 < s i j) : lam i j ≠ 0 := by
  intro h0
  have : Nonempty (Fin (s i j)) := ⟨⟨0, hs⟩⟩
  have := (z i j).isUnit.map (Matrix.detMonoidHom (n := Fin (s i j)) (R := Ω))
  simp only [Matrix.coe_detMonoidHom, h i j, h0, map_zero, Matrix.det_zero] at this
  exact not_isUnit_zero this

/-- The scalar character `λ_{ij}` on the block scalar subgroup. -/
def scalarChar {Ω : Type*} [Field Ω] {ι : Type*} {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Subgroup (BlockGL Ω d s)) (i : ι) (j : Fin (d i)) (hs : 0 < s i j) :
    scalarSubgroup H₀ →* Ωˣ :=
  MonoidHom.mk' (fun z => Units.mk0
      ((z.1 i j : Matrix (Fin (s i j)) (Fin (s i j)) Ω) ⟨0, hs⟩ ⟨0, hs⟩) (by
        obtain ⟨_, lam, hl⟩ := z.2
        rw [scalar_entry hl i j hs]
        exact scalar_entry_ne_zero _ _ hl i j hs)) (by
    rintro ⟨z, hz, lz, hlz⟩ ⟨w, hw, lw, hlw⟩
    ext
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, Units.val_mk0]
    rw [hlz i j, hlw i j, ← map_mul]
    simp)

/-- A block scalar point of `H₀` with all scalars `≠ 1`. -/
theorem exists_scalar_point {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {ι : Type*} [Fintype ι] {d : ι → ℕ} {s : ∀ i, Fin (d i) → ℕ}
    (H₀ : Subgroup (BlockGL Ω d s)) (hcl : IsBlockClosed (H₀ : Set (BlockGL Ω d s)))
    (hdense : IsBlockDense (H₀ : Set (BlockGL Ω d s))) :
    ∃ z ∈ H₀, ∃ lam, IsBlockScalar z lam ∧ ∀ i j, 0 < s i j → lam i j ≠ 1 := by
  classical
  let S : Finset (Σ i, Fin (d i)) := Finset.univ.filter fun k => 0 < s k.1 k.2
  let χ : (Σ i, Fin (d i)) → scalarSubgroup H₀ →* Ωˣ := fun k =>
    if hs : 0 < s k.1 k.2 then scalarChar H₀ k.1 k.2 hs else 1
  have hinf : ∀ k ∈ S, (Set.range (χ k)).Infinite := by
    rintro ⟨i, j⟩ hk
    have hs : 0 < s i j := (Finset.mem_filter.mp hk).2
    intro hfin
    apply scalar_coord_infinite H₀ hcl hdense i j hs
    refine (hfin.image Units.val).subset ?_
    rintro t ⟨z, hz, lam, hl, rfl⟩
    refine ⟨χ ⟨i, j⟩ ⟨z, hz, lam, hl⟩, ⟨_, rfl⟩, ?_⟩
    simp only [χ, hs, ↓reduceDIte, scalarChar, MonoidHom.mk'_apply, Units.val_mk0]
    exact scalar_entry hl i j hs
  obtain ⟨⟨z, hz, lam, hl⟩, hc⟩ := exists_avoid_kernels S χ hinf
  refine ⟨z, hz, lam, hl, fun i j hs h1 => hc ⟨i, j⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩) ?_⟩
  ext
  simp only [χ, hs, ↓reduceDIte, scalarChar, MonoidHom.mk'_apply, Units.val_mk0, Units.val_one]
  rw [scalar_entry hl i j hs, h1]

/-! #### Wiring helpers for `exists_central_lift` -/

/-- The constant coefficient `T_l → Ω` (for `0 < l`). -/
noncomputable def ev0 {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) : Tl Ω l →+* Ω :=
  Ideal.Quotient.lift _ PowerSeries.constantCoeff (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [zero_pow hl.ne'])

theorem ev0_tlc {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) (f : Fin l → Ω) :
    ev0 hl (tlc l f) = f ⟨0, hl⟩ := by
  simp [ev0, tlc, hl]

theorem ev0_algebraMap {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) (a : Ω) :
    ev0 hl (algebraMap Ω (Tl Ω l) a) = a := by
  rw [← Ideal.Quotient.mk_algebraMap]
  simp [ev0]

theorem mem_eps_of_ev0 {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) (x : Tl Ω l)
    (hx : ev0 hl x = 0) : x ∈ epsIdeal Ω l := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : PowerSeries.constantCoeff φ = 0 := by simpa [ev0] using hx
  obtain ⟨ψ, rfl⟩ := PowerSeries.X_dvd_iff.mpr h0
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem isUnit_of_ev0 {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) (x : Tl Ω l)
    (hx : ev0 hl x ≠ 0) : IsUnit x := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : PowerSeries.constantCoeff φ ≠ 0 := by simpa [ev0] using hx
  exact (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)).map _

theorem ev0_ne_zero_iff {Ω : Type*} [Field Ω] {l : ℕ} (hl : 0 < l) (x : Tl Ω l) :
    IsUnit x ↔ ev0 hl x ≠ 0 :=
  ⟨fun h => (h.map (ev0 hl)).ne_zero, isUnit_of_ev0 hl x⟩

theorem tlc_surjective {Ω : Type*} [Field Ω] (l : ℕ) (x : Tl Ω l) : ∃ f, tlc l f = x := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨fun a => PowerSeries.coeff a.1 φ, ?_⟩
  rw [tlc, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro m hm
  simp [hm]


theorem rb_mul {R : Type*} [CommRing R] {n d : ℕ} {s : Fin d → ℕ} (eq : Fin n ≃ Σ j, Fin (s j))
    (B B' : ∀ j, Matrix (Fin (s j)) (Fin (s j)) R) :
    Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B) *
        Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B') =
      Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' fun j => B j * B' j) := by
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal'_mul]

theorem rb_map {R S : Type*} [CommRing R] [CommRing S] {n d : ℕ} {s : Fin d → ℕ}
    (eq : Fin n ≃ Σ j, Fin (s j)) (f : R →+* S) (B : ∀ j, Matrix (Fin (s j)) (Fin (s j)) R) :
    (Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B)).map f =
      Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' fun j => (B j).map f) := by
  rw [← Matrix.blockDiagonal'_map _ f f.map_zero]
  rfl

theorem rb_one {R : Type*} [CommRing R] {n d : ℕ} {s : Fin d → ℕ}
    (eq : Fin n ≃ Σ j, Fin (s j)) :
    Matrix.reindex eq.symm eq.symm
      (Matrix.blockDiagonal' fun j => (1 : Matrix (Fin (s j)) (Fin (s j)) R)) = 1 := by
  rw [show (fun j => (1 : Matrix (Fin (s j)) (Fin (s j)) R)) = 1 from rfl,
    Matrix.blockDiagonal'_one]
  simp

theorem rb_sub {R : Type*} [CommRing R] {n d : ℕ} {s : Fin d → ℕ}
    (eq : Fin n ≃ Σ j, Fin (s j)) (B B' : ∀ j, Matrix (Fin (s j)) (Fin (s j)) R) :
    Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B) -
        Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B') =
      Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' fun j => B j - B' j) := by
  rw [show (fun j => B j - B' j) = B - B' from rfl, Matrix.blockDiagonal'_sub]
  ext
  simp [Matrix.reindex_apply]

theorem rb_apply {R : Type*} [CommRing R] {n d : ℕ} {s : Fin d → ℕ}
    (eq : Fin n ≃ Σ j, Fin (s j)) (B : ∀ j, Matrix (Fin (s j)) (Fin (s j)) R) (j : Fin d)
    (a b : Fin (s j)) :
    Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B) (eq.symm ⟨j, a⟩) (eq.symm ⟨j, b⟩) =
      B j a b := by
  simp [Matrix.blockDiagonal'_apply_eq]

theorem rb_isUnit {R : Type*} [CommRing R] {n d : ℕ} {s : Fin d → ℕ}
    (eq : Fin n ≃ Σ j, Fin (s j)) (B : ∀ j, Matrix (Fin (s j)) (Fin (s j)) R)
    (h : ∀ j, IsUnit (B j).det) :
    IsUnit (Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B)).det := by
  apply Matrix.isUnit_det_of_right_inverse
    (B := Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' fun j => (B j)⁻¹))
  rw [rb_mul]
  simp only [Matrix.mul_nonsing_inv _ (h _)]
  exact rb_one eq

theorem rb_block_isUnit {R : Type*} [CommRing R] {n d : ℕ} {s : Fin d → ℕ}
    (eq : Fin n ≃ Σ j, Fin (s j)) (B : ∀ j, Matrix (Fin (s j)) (Fin (s j)) R)
    (h : IsUnit (Matrix.reindex eq.symm eq.symm (Matrix.blockDiagonal' B)).det) (j : Fin d) :
    IsUnit (B j).det := by
  rw [Matrix.det_reindex_self] at h
  have hN := Matrix.mul_nonsing_inv _ h
  apply Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun a b => (Matrix.blockDiagonal' B)⁻¹ ⟨j, a⟩ ⟨j, b⟩)
  ext a b
  have := congr_fun (congr_fun hN ⟨j, a⟩) ⟨j, b⟩
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Fintype.sum_eq_single j] at this
  · rw [Matrix.mul_apply]
    simpa [Matrix.blockDiagonal'_apply_eq, Matrix.mul_apply, Matrix.one_apply] using this
  · intro k hk
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]

theorem conj_mul {R : Type*} [Ring R] (P P' X Y : R) (h : P' * P = 1) :
    (P * X * P') * (P * Y * P') = P * (X * Y) * P' := by
  simp only [mul_assoc]
  rw [← mul_assoc P' P, h, one_mul]

/-- **(L) The central element of an algebraic group with split dense linear projections**
(preprint, proof of Proposition `translate`, first paragraph: `H₀` reductive, its connected
centre surjects onto the centre of each factor, a torus point avoiding the eigenvalue `1`, lift).

Data: an algebraic group law `mul` on `Ω^V` (polynomial, associative, unit `e`) whose linear part
`linPart` (a finite family of `T_l`-matrices read off coordinates) is multiplicative; a subgroup
`H` relatively Zariski closed in `{p | all linear parts invertible}`; split `T_l`-subalgebras
`𝒜 i` containing the linear parts of `H`, with the `i`-th linear projection of `H` Zariski dense
in the unit group `𝒜 i ^×`.

Conclusion: some `h ∈ H` has linear parts `≡ c_i mod ε` with `c_i` central in `𝒜 i` and
`c_i - 1` invertible.

Route (Milne, *Algebraic groups*, 2017): `H` is an affine algebraic group (a closed submonoid of
the principal open set of units which is a group; inversion is then regular). Reduction modulo
`ε` is a homomorphism to `∏_i 𝒜_i(0)^× ≅ ∏_{i,j} GL_{s_j}(Ω)`; its image `H₀` is closed and
projects densely, hence (closed image, finite index in a connected group) its identity component
`H₀°` projects onto each `𝒜_i(0)^×`. The unipotent radical of `H₀°` maps to a normal connected
unipotent subgroup of each `∏_j GL_{s_j}`, hence is trivial: `H₀°` is reductive, so
`H₀° = Z° · D` with `D` the derived group. Each block-determinant `det_{ij}` is trivial on `D`
and surjective on `H₀°`, hence nontrivial on `Z°`, and `Z°` maps into the block scalars; so the
block-scalar characters `χ_{ij}` of the torus `Z°` are nontrivial and a point of `Z°` avoiding the
finitely many proper closed subgroups `ker χ_{ij}` exists (a torus is irreducible). Lift it to
`h ∈ H` and take `c_i = Q diag(χ_{ij}(z)) Q⁻¹`. -/
theorem exists_central_lift [Finite V] [IsAlgClosed Ω]
    (linIdx : ∀ i, Fin (m i) → Fin (m i) → Fin l → V)
    (mul : (V → Ω) → (V → Ω) → (V → Ω))
    (hmulpoly : ∃ F : V → MvPolynomial (V ⊕ V) Ω,
      ∀ p q v, mul p q v = MvPolynomial.eval (Sum.elim p q) (F v))
    (e : V → Ω) (hassoc : ∀ p q r, mul (mul p q) r = mul p (mul q r))
    (he_left : ∀ p, mul e p = p) (he_right : ∀ p, mul p e = p)
    (hlin_mul : ∀ p q i, linPart m l linIdx (mul p q) i =
      linPart m l linIdx p i * linPart m l linIdx q i)
    (H : Set (V → Ω)) (heH : e ∈ H) (hHmul : ∀ p ∈ H, ∀ q ∈ H, mul p q ∈ H)
    (hHinv : ∀ p ∈ H, ∃ q ∈ H, mul p q = e ∧ mul q p = e)
    (hHunit : ∀ p ∈ H, ∀ i, IsUnit (linPart m l linIdx p i).det)
    (hHclosed : ∀ p ∈ MvPolynomial.zeroLocus Ω (MvPolynomial.vanishingIdeal Ω H),
      (∀ i, IsUnit (linPart m l linIdx p i).det) → p ∈ H)
    (A : ∀ i, Subalgebra (Tl Ω l) (Matrix (Fin (m i)) (Fin (m i)) (Tl Ω l)))
    (hAsplit : ∀ i, IsSplitAlg l (A i))
    (hHA : ∀ p ∈ H, ∀ i, linPart m l linIdx p i ∈ A i)
    (hdense : ∀ i (Φ : MvPolynomial (Fin (m i) × Fin (m i) × Fin l) Ω),
      (∀ p ∈ H, MvPolynomial.eval (fun x => p (linIdx i x.1 x.2.1 x.2.2)) Φ = 0) →
      ∀ f : Fin (m i) × Fin (m i) × Fin l → Ω,
        (Matrix.of fun j' j => tlc l (fun a => f (j', j, a))) ∈ A i →
        IsUnit (Matrix.of fun j' j => tlc l (fun a => f (j', j, a))).det →
        MvPolynomial.eval f Φ = 0) :
    ∃ h ∈ H, ∀ i, ∃ c ∈ A i, (∀ M ∈ A i, Commute c M) ∧
      (∀ j' j, (linPart m l linIdx h i - c) j' j ∈ epsIdeal Ω l) ∧ IsUnit (c - 1).det := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : Subsingleton (Tl Ω 0) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    refine ⟨e, heH, fun i => ⟨0, (A i).zero_mem, fun M _ => Commute.zero_left M,
      fun j' j => ?_, isUnit_of_subsingleton _⟩⟩
    rw [Subsingleton.elim ((linPart m 0 linIdx e i - 0) j' j) 0]
    exact Ideal.zero_mem _
  choose d s eqv Q hQ hA using hAsplit
  set ε0 : Tl Ω l →+* Ω := ev0 hl with hε0
  let Q0 : ∀ i, Matrix (Fin (m i)) (Fin (m i)) Ω := fun i => ε0.mapMatrix (Q i)
  let Qi0 : ∀ i, Matrix (Fin (m i)) (Fin (m i)) Ω := fun i => ε0.mapMatrix (Q i)⁻¹
  have hQQ : ∀ i, Qi0 i * Q0 i = 1 := fun i => by
    simp only [Qi0, Q0, ← map_mul, Matrix.nonsing_inv_mul _ (hQ i), map_one]
  have hQQ' : ∀ i, Q0 i * Qi0 i = 1 := fun i => by
    simp only [Qi0, Q0, ← map_mul, Matrix.mul_nonsing_inv _ (hQ i), map_one]
  let M0 : (V → Ω) → ∀ i, Matrix (Fin (m i)) (Fin (m i)) Ω := fun p i =>
    Matrix.of fun a b => p (linIdx i a b ⟨0, hl⟩)
  have hM0 : ∀ p i, ε0.mapMatrix (linPart m l linIdx p i) = M0 p i := fun p i => by
    ext a b
    simp [linPart, M0, hε0, ev0_tlc]
  let ρm : (V → Ω) → ∀ i (j : Fin (d i)), Matrix (Fin (s i j)) (Fin (s i j)) Ω :=
    fun p i j => Matrix.of fun a b =>
      (Qi0 i * M0 p i * Q0 i) ((eqv i).symm ⟨j, a⟩) ((eqv i).symm ⟨j, b⟩)
  have hblk : ∀ p ∈ H, ∀ i, Qi0 i * M0 p i * Q0 i =
      Matrix.reindex (eqv i).symm (eqv i).symm (Matrix.blockDiagonal' fun j => ρm p i j) := by
    intro p hp i
    obtain ⟨B, hB⟩ := (hA i _).mp (hHA p hp i)
    have hX : Qi0 i * M0 p i * Q0 i = Matrix.reindex (eqv i).symm (eqv i).symm
        (Matrix.blockDiagonal' fun j => (B j).map ε0) := by
      rw [← hM0, hB, map_mul, map_mul, RingHom.mapMatrix_apply ε0
        (Matrix.reindex _ _ _), rb_map]
      change Qi0 i * (Q0 i * _ * Qi0 i) * Q0 i = _
      simp only [← mul_assoc, hQQ, one_mul]
      rw [mul_assoc, hQQ, mul_one]
    have hρ : ∀ j, ρm p i j = (B j).map ε0 := fun j => by
      ext a b
      simp only [ρm, Matrix.of_apply, hX, rb_apply]
    simp only [hX, hρ]
  have hdet0 : ∀ p i, ε0 (linPart m l linIdx p i).det = (M0 p i).det := fun p i => by
    rw [RingHom.map_det, hM0]
  have hdetρ : ∀ p ∈ H, ∀ i j, IsUnit (ρm p i j).det := by
    intro p hp i j
    apply rb_block_isUnit (eqv i)
    rw [← hblk p hp i, Matrix.det_mul, Matrix.det_mul, mul_comm (Qi0 i).det, mul_assoc,
      ← Matrix.det_mul, hQQ, Matrix.det_one, mul_one, isUnit_iff_ne_zero, ← hdet0]
    exact (hHunit p hp i).map ε0 |>.ne_zero
  let ρ : (V → Ω) → BlockGL Ω d s := fun p i j =>
    if h : IsUnit (ρm p i j).det then Matrix.nonsingInvUnit _ h else 1
  have hρcoe : ∀ p ∈ H, ∀ i j,
      (ρ p i j : Matrix (Fin (s i j)) (Fin (s i j)) Ω) = ρm p i j := by
    intro p hp i j
    simp only [ρ, hdetρ p hp i j, ↓reduceDIte]
    rfl
  have hM0mul : ∀ p q i, M0 (mul p q) i = M0 p i * M0 q i := fun p q i => by
    rw [← hM0, hlin_mul, map_mul, hM0, hM0]
  have hρmul : ∀ p ∈ H, ∀ q ∈ H, ρ (mul p q) = ρ p * ρ q := by
    intro p hp q hq
    funext i j
    apply Units.ext
    rw [Pi.mul_apply, Pi.mul_apply, Units.val_mul, hρcoe _ (hHmul p hp q hq), hρcoe p hp,
      hρcoe q hq]
    have hX : Qi0 i * M0 (mul p q) i * Q0 i = Matrix.reindex (eqv i).symm (eqv i).symm
        (Matrix.blockDiagonal' fun j => ρm p i j * ρm q i j) := by
      rw [hM0mul, ← conj_mul _ _ _ _ (hQQ' i), hblk p hp, hblk q hq, rb_mul]
    ext a b
    change (Qi0 i * M0 (mul p q) i * Q0 i) _ _ = _
    rw [hX, rb_apply]
  have hρe : ρ e = 1 := by
    have h2 := hρmul e heH e heH
    rw [he_left] at h2
    exact mul_left_cancel (a := ρ e) (by rw [mul_one]; exact h2.symm)
  let Rpoly : ∀ i, Fin (m i) → Fin (m i) → MvPolynomial (Fin (m i) × Fin (m i) × Fin l) Ω :=
    fun i r c => ∑ v, ∑ u, MvPolynomial.C (Qi0 i r u * Q0 i v c) * MvPolynomial.X (u, v, ⟨0, hl⟩)
  have hRpoly : ∀ i r c (g : Fin (m i) × Fin (m i) × Fin l → Ω),
      MvPolynomial.eval g (Rpoly i r c) =
        (Qi0 i * Matrix.of (fun u v => g (u, v, ⟨0, hl⟩)) * Q0 i) r c := by
    intro i r c g
    simp only [Rpoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
  let R : (Σ i, Σ j : Fin (d i), Fin (s i j) × Fin (s i j)) → MvPolynomial V Ω := fun x =>
    MvPolynomial.rename (fun y => linIdx x.1 y.1 y.2.1 y.2.2)
      (Rpoly x.1 ((eqv x.1).symm ⟨x.2.1, x.2.2.1⟩) ((eqv x.1).symm ⟨x.2.1, x.2.2.2⟩))
  have hR : ∀ p ∈ H, ∀ x, blockCoords (ρ p) x = MvPolynomial.eval p (R x) := by
    rintro p hp ⟨i, j, a, b⟩
    simp only [blockCoords, R]
    rw [hρcoe p hp, MvPolynomial.eval_rename, hRpoly]
    rfl
  let D : MvPolynomial V Ω :=
    ∏ i, (Matrix.of fun a b => (MvPolynomial.X (linIdx i a b ⟨0, hl⟩) : MvPolynomial V Ω)).det
  have hD : ∀ p, MvPolynomial.eval p D = ∏ i, (M0 p i).det := by
    intro p
    simp only [D, map_prod, RingHom.map_det]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    ext a b
    simp [M0]
  have hU : ∀ p : V → Ω, (∀ i, IsUnit (linPart m l linIdx p i).det) ↔ MvPolynomial.eval p D ≠ 0 := by
    intro p
    rw [hD, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    refine forall_congr' fun i => ?_
    rw [ev0_ne_zero_iff hl, ← hε0, hdet0]
  have hcl := image_closed mul hmulpoly e hassoc he_left he_right D H heH hHmul hHinv
    (fun p hp => (hU p).mp (hHunit p hp)) (fun p hp hDp => hHclosed p hp ((hU p).mpr hDp))
    ρ R hR hρmul
  let H₀ : Subgroup (BlockGL Ω d s) :=
    { carrier := ρ '' H
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨mul p q, hHmul p hp q hq, hρmul p hp q hq⟩
      one_mem' := ⟨e, heH, hρe⟩
      inv_mem' := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨q, hq, hpq, -⟩ := hHinv p hp
        refine ⟨q, hq, ?_⟩
        have h2 := hρmul p hp q hq
        rw [hpq, hρe] at h2
        exact (eq_inv_of_mul_eq_one_right h2.symm) }
  have hdense' : IsBlockDense (H₀ : Set (BlockGL Ω d s)) := by
    intro i Φ hΦ g
    let Φ' : MvPolynomial (Fin (m i) × Fin (m i) × Fin l) Ω :=
      MvPolynomial.bind₁ (fun x : Σ j : Fin (d i), Fin (s i j) × Fin (s i j) =>
        Rpoly i ((eqv i).symm ⟨x.1, x.2.1⟩) ((eqv i).symm ⟨x.1, x.2.2⟩)) Φ
    have hΦ' : ∀ f, MvPolynomial.eval f Φ' = MvPolynomial.eval
        (fun x : Σ j : Fin (d i), Fin (s i j) × Fin (s i j) =>
          (Qi0 i * Matrix.of (fun u v => f (u, v, ⟨0, hl⟩)) * Q0 i)
            ((eqv i).symm ⟨x.1, x.2.1⟩) ((eqv i).symm ⟨x.1, x.2.2⟩)) Φ := by
      intro f
      simp only [← hRpoly]
      exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id Ω) f _ Φ
    have hvan : ∀ p ∈ H, MvPolynomial.eval (fun x => p (linIdx i x.1 x.2.1 x.2.2)) Φ' = 0 := by
      intro p hp
      rw [hΦ']
      have h2 := hΦ (ρ p) ⟨p, hp, rfl⟩
      convert h2 using 2
      congr 1
      funext x
      rw [hρcoe p hp]
      rfl
    let Mg : Matrix (Fin (m i)) (Fin (m i)) (Tl Ω l) := Q i * Matrix.reindex (eqv i).symm
      (eqv i).symm (Matrix.blockDiagonal' fun j =>
        (algebraMap Ω (Tl Ω l)).mapMatrix (g j : Matrix (Fin (s i j)) (Fin (s i j)) Ω)) * (Q i)⁻¹
    have hex : ∀ u v, ∃ c : Fin l → Ω, tlc l c = Mg u v := fun u v => tlc_surjective l _
    choose F hF using hex
    have hMg : (Matrix.of fun j' j => tlc l fun a =>
        (fun y : Fin (m i) × Fin (m i) × Fin l => F y.1 y.2.1 y.2.2) (j', j, a)) = Mg := by
      ext u v
      exact hF u v
    have h1 := hdense i Φ' hvan (fun y => F y.1 y.2.1 y.2.2)
      (by rw [hMg]; exact (hA i _).mpr ⟨_, rfl⟩)
      (by
        rw [hMg, Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det _).mpr (hQ i))]
        refine rb_isUnit _ _ fun j => ?_
        rw [← RingHom.map_det]
        exact (Matrix.isUnits_det_units (g j)).map _)
    rw [hΦ'] at h1
    have hF0 : (Matrix.of fun u v => F u v ⟨0, hl⟩) = ε0.mapMatrix Mg := by
      ext u v
      rw [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← hF u v, hε0, ev0_tlc]
    have hMg0 : ε0.mapMatrix Mg = Q0 i * Matrix.reindex (eqv i).symm (eqv i).symm
        (Matrix.blockDiagonal' fun j => (g j : Matrix (Fin (s i j)) (Fin (s i j)) Ω)) * Qi0 i := by
      have hfun : (fun j => ((algebraMap Ω (Tl Ω l)).mapMatrix
          (g j : Matrix (Fin (s i j)) (Fin (s i j)) Ω)).map ε0) =
          fun j => (g j : Matrix (Fin (s i j)) (Fin (s i j)) Ω) := by
        funext j
        ext a b
        simp [hε0, ev0_algebraMap]
      simp only [Mg, map_mul]
      rw [RingHom.mapMatrix_apply ε0 (Matrix.reindex _ _ _), rb_map, hfun]
    have hX : Qi0 i * (ε0.mapMatrix Mg) * Q0 i = Matrix.reindex (eqv i).symm (eqv i).symm
        (Matrix.blockDiagonal' fun j => (g j : Matrix (Fin (s i j)) (Fin (s i j)) Ω)) := by
      rw [hMg0]
      simp only [← mul_assoc, hQQ, one_mul]
      rw [mul_assoc, hQQ, mul_one]
    convert h1 using 2
    congr 1
    funext x
    change _ = (Qi0 i * Matrix.of (fun u v => F u v ⟨0, hl⟩) * Q0 i) _ _
    rw [hF0, hX, rb_apply]
  obtain ⟨z, ⟨h, hh, rfl⟩, lam, hlam, hne⟩ := exists_scalar_point H₀ hcl hdense'
  refine ⟨h, hh, fun i => ?_⟩
  let D' : ∀ j : Fin (d i), Matrix (Fin (s i j)) (Fin (s i j)) (Tl Ω l) := fun j =>
    Matrix.scalar _ (algebraMap Ω (Tl Ω l) (lam i j))
  let c := Q i * Matrix.reindex (eqv i).symm (eqv i).symm (Matrix.blockDiagonal' D') * (Q i)⁻¹
  have hQinv : (Q i)⁻¹ * Q i = 1 := Matrix.nonsing_inv_mul _ (hQ i)
  have hc0 : ε0.mapMatrix c = Q0 i * Matrix.reindex (eqv i).symm (eqv i).symm
      (Matrix.blockDiagonal' fun j => ρm h i j) * Qi0 i := by
    have hfun : (fun j => (D' j).map ε0) = fun j => ρm h i j := by
      funext j
      rw [← hρcoe h hh, hlam i j]
      ext a b
      simp only [D', Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [hε0, ev0_algebraMap]
    simp only [c, map_mul]
    rw [RingHom.mapMatrix_apply ε0 (Matrix.reindex _ _ _), rb_map, hfun]
  have hL0 : ε0.mapMatrix (linPart m l linIdx h i) = Q0 i * Matrix.reindex (eqv i).symm
      (eqv i).symm (Matrix.blockDiagonal' fun j => ρm h i j) * Qi0 i := by
    rw [hM0, ← hblk h hh i]
    simp only [← mul_assoc, hQQ', one_mul]
    rw [mul_assoc, hQQ', mul_one]
  refine ⟨c, (hA i c).mpr ⟨D', rfl⟩, fun M hM => ?_, fun j' j => ?_, ?_⟩
  · obtain ⟨B, rfl⟩ := (hA i M).mp hM
    change c * _ = _ * c
    simp only [c]
    rw [conj_mul _ _ _ _ hQinv, conj_mul _ _ _ _ hQinv, rb_mul, rb_mul]
    congr 4
    funext j
    exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
  · apply mem_eps_of_ev0 hl
    rw [Matrix.sub_apply, map_sub, ← hε0]
    have e1 : ε0 (linPart m l linIdx h i j' j) = ε0.mapMatrix (linPart m l linIdx h i) j' j := rfl
    have e2 : ε0 (c j' j) = ε0.mapMatrix c j' j := rfl
    rw [e1, e2, hL0, hc0, sub_self]
  · apply isUnit_of_ev0 hl
    rw [← hε0, RingHom.map_det, map_sub, map_one, hc0]
    have hsub : ∀ X : Matrix (Fin (m i)) (Fin (m i)) Ω,
        Q0 i * X * Qi0 i - 1 = Q0 i * (X - 1) * Qi0 i := fun X => by
      rw [mul_sub, sub_mul, mul_one, hQQ']
    rw [hsub, ← rb_one (eqv i), rb_sub, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
      ← Matrix.det_mul, hQQ, Matrix.det_one, one_mul, ← isUnit_iff_ne_zero]
    refine rb_isUnit _ _ fun j => ?_
    rw [← hρcoe h hh, hlam i j, ← map_one (Matrix.scalar (Fin (s i j))), ← map_sub,
      Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rcases Nat.eq_zero_or_pos (s i j) with h0 | hs
    · rw [h0, pow_zero]; exact isUnit_one
    · exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr (hne i j hs)))

end Abstract

end Central

end DenisAxSchanuel

end
