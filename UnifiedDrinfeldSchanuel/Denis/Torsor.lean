module

public import UnifiedDrinfeldSchanuel.Denis.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# The torsor argument for `thm:functional` (`𝓡 = {1}`), concretely (owner task S4b; D7, D8)

Preprint `body.tex`, §`sec:scalar`: Lemma `lem:torsor` and the proof of Proposition
`thm:functional`. No general algebraic groups: the group `H = T^× ⋉ T^n`
(`T = 𝖪[ε]/(ε^{N+1})`) is handled through coordinate vectors.

* `Pt R`: pairs `(α, β)`, `α ∈ R^{N+1}` (coefficients of a truncated series) and
  `β ∈ (R^{N+1})^n`; product `(α,β)(α',β') = (αα', β + αβ')` (truncated products, `tmul`).
* `coords`: the coordinate vector indexed by `Idx = Option (Fin n) × Fin (N+1)`.
* `transl x`: the `E`-algebra map `P(Y) ↦ P(x·Y)` on `E[Y]`.
* `Ψ` (`PsiPt`): `α = (𝒟^{[a]} ω)_a`, `β_i = (𝒟^{[a]} f_{u_i})_a`, in `K((t))`.
* `𝓜` (`MPt`): `α = (t - θ, 1, 0, …)`, `β_i = (e(u_i), 0, …)`; then `σΨ = 𝓜Ψ`.
* `𝔓`: polynomials over `K(t)` vanishing at `Ψ`; `J = transl Ψ (𝔓 K((t))[Y])`;
  `𝔊 = J ∩ 𝖪[Y]` with `𝖪 = 𝔽_q(t)`; `G` = zero set of `𝔊` in `H(Λ)`, `Λ` algebraically closed.

Route: T3a `J = 𝔊·E` (σ-descent T2); T3b `G` is a subgroup; T3c `X(Λ) = Ψ·G(Λ)`;
T3d `𝔊 = 0 ⇒ 𝔓 = 0`; T4/T5 density of the images of `X(Λ)` (from D4, D6); T6 dense image of
a subgroup under a regular homomorphism onto `Λ^× × Λ^K` is everything (Chevalley);
T7 group computations (`p`-th powers, commutators, Nakayama) give `G = H`; T8–T10 conclusions.
-/

namespace DenisAxSchanuel.Torsor

open MvPolynomial
open scoped RatFunc

variable (n N : ℕ)

/-- Coordinate index set. -/
abbrev Idx := Option (Fin n) × Fin (N + 1)

variable {n N}

/-- Truncated product of coefficient vectors. -/
def tmul {R : Type*} [CommRing R] (α β : Fin (N + 1) → R) : Fin (N + 1) → R := fun a =>
  ∑ c : Fin (N + 1), if c.1 ≤ a.1 then α c * β ⟨a.1 - c.1, by have := a.2; omega⟩ else 0

variable (n N) in
/-- Points of `H` (no invertibility condition built in). -/
@[ext] structure Pt (R : Type*) where
  α : Fin (N + 1) → R
  β : Fin n → Fin (N + 1) → R

namespace Pt

variable {R : Type*} [CommRing R]

/-- Group law `(α,β)(α',β') = (αα', β + αβ')`. -/
def mul (x y : Pt n N R) : Pt n N R := ⟨tmul x.α y.α, fun i a => x.β i a + tmul x.α (y.β i) a⟩

/-- Identity. -/
def one : Pt n N R := ⟨fun a => if a.1 = 0 then 1 else 0, fun _ _ => 0⟩

/-- Coordinates. -/
def coords (x : Pt n N R) : Idx n N → R
  | (none, a) => x.α a
  | (some i, a) => x.β i a

/-- Apply a ring map coordinatewise. -/
def map {S : Type*} [CommRing S] (f : R →+* S) (x : Pt n N R) : Pt n N S :=
  ⟨fun a => f (x.α a), fun i a => f (x.β i a)⟩

/-- The constant-term projection `π₀ : H → 𝔾_m ⋉ 𝔾_a^n`, as `(α_0, (β_{i,0})_i)`. -/
def pi0 (x : Pt n N R) : R × (Fin n → R) := (x.α 0, fun i => x.β i 0)

end Pt

/-- Coordinates of `x · Y` as polynomials in `Y` (with coefficients in `E`). -/
noncomputable def mulPoly {E : Type*} [CommRing E] (x : Pt n N E) : Idx n N → MvPolynomial (Idx n N) E :=
  Pt.coords (Pt.mul (x.map MvPolynomial.C) ⟨fun a => X (none, a), fun i a => X (some i, a)⟩)

/-- `transl x : P(Y) ↦ P(x·Y)`. -/
noncomputable def transl {E : Type*} [CommRing E] (x : Pt n N E) :
    MvPolynomial (Idx n N) E →ₐ[E] MvPolynomial (Idx n N) E :=
  aeval (mulPoly x)

/-- DT0 helper: `tmul` is commutative. -/
private lemma tmul_comm {R : Type*} [CommRing R] (α β : Fin (N + 1) → R) :
    tmul α β = tmul β α := by
  funext a
  unfold tmul
  have hflt : ∀ f g : Fin (N + 1) → R,
      (∑ c : Fin (N + 1), if c.1 ≤ a.1 then f c * g ⟨a.1 - c.1, by have := a.2; omega⟩ else 0) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => c.1 ≤ a.1),
        f c * g ⟨a.1 - c.1, by have := a.2; omega⟩ := by
    intro f g
    rw [Finset.sum_filter]
  rw [hflt α β, hflt β α]
  refine Finset.sum_bij (fun c _ => ⟨a.1 - c.1, by have := a.2; omega⟩) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    have := congr_arg Fin.val heq; dsimp at this; apply Fin.ext; omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨⟨a.1 - c.1, by have := a.2; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply Fin.ext; dsimp; omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [mul_comm]
    congr 2; apply Fin.ext; dsimp; omega

/-- DT0 helper: `tmul` is associative. -/
private lemma tmul_assoc {R : Type*} [CommRing R] (α β γ : Fin (N + 1) → R) :
    tmul (tmul α β) γ = tmul α (tmul β γ) := by
  funext a
  unfold tmul
  have hpushL : ∀ d : Fin (N + 1),
      (if d.1 ≤ a.1 then (∑ c : Fin (N + 1), if c.1 ≤ d.1 then α c * β ⟨d.1 - c.1, by have := d.2; omega⟩ else 0) *
        γ ⟨a.1 - d.1, by have := a.2; omega⟩ else 0) =
      ∑ c : Fin (N + 1),
        (if d.1 ≤ a.1 then (if c.1 ≤ d.1 then α c * β ⟨d.1 - c.1, by have := d.2; omega⟩ else 0) *
          γ ⟨a.1 - d.1, by have := a.2; omega⟩ else 0) := by
    intro d
    by_cases h : d.1 ≤ a.1
    · simp only [ite_eq_left h, Finset.sum_mul]
    · simp only [ite_eq_right h, Finset.sum_const_zero]
  simp_rw [hpushL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hca : c.1 ≤ a.1
  · rw [ite_eq_left hca]
    have hL : ∀ d : Fin (N + 1),
        (if d.1 ≤ a.1 then (if c.1 ≤ d.1 then α c * β ⟨d.1 - c.1, by have := d.2; omega⟩ else 0) *
          γ ⟨a.1 - d.1, by have := a.2; omega⟩ else 0) =
        if d.1 ≤ a.1 ∧ c.1 ≤ d.1 then
          α c * β ⟨d.1 - c.1, by have := d.2; omega⟩ * γ ⟨a.1 - d.1, by have := a.2; omega⟩
        else 0 := by
      intro d; split_ifs <;> simp_all
    simp_rw [hL]
    have hfltL : ∑ d : Fin (N + 1),
        (if d.1 ≤ a.1 ∧ c.1 ≤ d.1 then
          α c * β ⟨d.1 - c.1, by have := d.2; omega⟩ * γ ⟨a.1 - d.1, by have := a.2; omega⟩
        else 0) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin (N + 1) => d.1 ≤ a.1 ∧ c.1 ≤ d.1),
        α c * β ⟨d.1 - c.1, by have := d.2; omega⟩ * γ ⟨a.1 - d.1, by have := a.2; omega⟩ := by
      rw [Finset.sum_filter]
    have hfltR : ∑ e : Fin (N + 1),
        α c * (if e.1 ≤ a.1 - c.1 then
          β e * γ ⟨a.1 - c.1 - e.1, by have := a.2; omega⟩ else 0) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin (N + 1) => e.1 ≤ a.1 - c.1),
        α c * (β e * γ ⟨a.1 - c.1 - e.1, by have := a.2; omega⟩) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    rw [hfltL, Finset.mul_sum, hfltR]
    refine Finset.sum_bij (fun d _ => ⟨d.1 - c.1, by have := d.2; omega⟩) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; omega
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      have := congr_arg Fin.val heq; dsimp at this; apply Fin.ext; omega
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨⟨e.1 + c.1, by have := a.2; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply Fin.ext; dsimp; omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [mul_assoc]
      congr 3; apply Fin.ext; dsimp; omega
  · rw [ite_eq_right hca]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with h1 h2
    · exact absurd (le_trans h2 h1) hca
    · simp
    · rfl

/-- DT0 helper: left identity for `tmul`. -/
private lemma one_tmul {R : Type*} [CommRing R] (α : Fin (N + 1) → R) :
    tmul (fun a => if a.1 = 0 then (1 : R) else 0) α = α := by
  funext a
  unfold tmul
  rw [Finset.sum_eq_single 0]
  · simp
  · intro c _ hne
    have : c.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
    simp [this]
  · intro hm; exact absurd (Finset.mem_univ 0) hm

/-- DT0 helper: right identity for `tmul`. -/
private lemma tmul_one {R : Type*} [CommRing R] (α : Fin (N + 1) → R) :
    tmul α (fun a => if a.1 = 0 then (1 : R) else 0) = α := by
  rw [tmul_comm, one_tmul]

/-- DT0 helper: `tmul` distributes over addition. -/
private lemma tmul_add {R : Type*} [CommRing R] (α β γ : Fin (N + 1) → R) :
    tmul α (fun a => β a + γ a) = fun a => tmul α β a + tmul α γ a := by
  funext a
  unfold tmul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

/-- DT0 helper: `tmul` sends `0` to `0`. -/
private lemma tmul_zero {R : Type*} [CommRing R] (α : Fin (N + 1) → R) :
    tmul α (fun _ => 0) = fun _ => 0 := by
  funext a; unfold tmul; simp

/-- DT0 helper: recursive inverse of a truncated series with nonzero constant term. -/
private lemma tmul_exists_inv {R : Type*} [Field R] (α : Fin (N + 1) → R) (hα : α 0 ≠ 0) :
    ∃ β : Fin (N + 1) → R, β 0 ≠ 0 ∧
      tmul α β = (fun a => if a.1 = 0 then 1 else 0) ∧
      tmul β α = (fun a => if a.1 = 0 then 1 else 0) := by
  let invVal : ℕ → R := fun k =>
    Nat.strongRecOn k fun k IH =>
      if hk : k < N + 1 then
        if k = 0 then (α 0)⁻¹
        else -(α 0)⁻¹ * ∑ c ∈ (Finset.range k).attach,
          α ⟨k - c.1, by have := Finset.mem_range.mp c.2; omega⟩ * IH c.1 (Finset.mem_range.mp c.2)
      else 0
  let β : Fin (N + 1) → R := fun a => invVal a.1
  have hβ0 : β 0 = (α 0)⁻¹ := by
    change invVal 0 = (α 0)⁻¹
    rw [show invVal 0 = _ from Nat.strongRecOn_eq _ 0]
    simp
  have hβ_rec : ∀ a : Fin (N + 1), a.1 ≠ 0 →
      β a = -(α 0)⁻¹ * ∑ c ∈ (Finset.range a.1).attach,
        α ⟨a.1 - c.1, by have := a.2; omega⟩ *
        β ⟨c.1, by have := Finset.mem_range.mp c.2; have := a.2; omega⟩ := by
    intro a ha
    change invVal a.1 = _
    rw [show invVal a.1 = _ from Nat.strongRecOn_eq _ a.1]
    simp only [dite_eq_left a.2, ite_eq_right ha]
    rfl
  have hmul : tmul α β = (fun a => if a.1 = 0 then 1 else 0) := by
    funext a
    by_cases ha : a.1 = 0
    · have ha0 : a = 0 := Fin.ext ha
      subst ha0
      unfold tmul
      rw [Finset.sum_eq_single 0]
      · simp [hβ0, mul_inv_cancel₀ hα]
      · intro c _ hne
        have : ¬ c.1 ≤ 0 := by have := Fin.val_ne_of_ne hne; omega
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ 0) hm
    · rw [ite_eq_right ha]
      unfold tmul
      have hsplit : ∑ c : Fin (N + 1),
          (if c.1 ≤ a.1 then α c * β ⟨a.1 - c.1, by have := a.2; omega⟩ else 0) =
          α 0 * β a +
          ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => 0 < c.1 ∧ c.1 ≤ a.1),
            α c * β ⟨a.1 - c.1, by have := a.2; omega⟩ := by
        have hflt : (∑ c : Fin (N + 1),
            if c.1 ≤ a.1 then α c * β ⟨a.1 - c.1, by have := a.2; omega⟩ else 0) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => c.1 ≤ a.1),
            α c * β ⟨a.1 - c.1, by have := a.2; omega⟩ := by
          rw [Finset.sum_filter]
        rw [hflt]
        have hmem0 : (0 : Fin (N + 1)) ∈ Finset.univ.filter (fun c : Fin (N + 1) => c.1 ≤ a.1) := by
          simp
        rw [← Finset.add_sum_erase _ _ hmem0]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext c
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hle⟩; exact ⟨Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0)), hle⟩
          · rintro ⟨hpos, hle⟩; exact ⟨fun h0 => by have : c.1 = 0 := congr_arg Fin.val h0; omega, hle⟩
      rw [hsplit]
      have hsum_eq : ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => 0 < c.1 ∧ c.1 ≤ a.1),
            α c * β ⟨a.1 - c.1, by have := a.2; omega⟩ =
          ∑ k ∈ (Finset.range a.1).attach,
            α ⟨a.1 - k.1, by have := a.2; omega⟩ *
            β ⟨k.1, by have := Finset.mem_range.mp k.2; have := a.2; omega⟩ := by
        refine Finset.sum_bij (fun c hc => ⟨a.1 - c.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hc ⊢
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          have := congr_arg Subtype.val heq; dsimp at this; apply Fin.ext; omega
        · intro k _
          have hk : k.1 < a.1 := Finset.mem_range.mp k.2
          refine ⟨⟨a.1 - k.1, by have := a.2; omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · apply Subtype.ext; dsimp; omega
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          congr 2 <;> (apply Fin.ext; dsimp; omega)
      rw [hsum_eq, hβ_rec a ha]
      set S := ∑ k ∈ (Finset.range a.1).attach,
        α ⟨a.1 - k.1, by have := a.2; omega⟩ *
        β ⟨k.1, by have := Finset.mem_range.mp k.2; have := a.2; omega⟩
      calc α 0 * (-(α 0)⁻¹ * S) + S
          = -(α 0 * (α 0)⁻¹) * S + S := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hα]; ring
  exact ⟨β, by rw [hβ0]; exact inv_ne_zero hα, hmul, by rw [tmul_comm]; exact hmul⟩

/-- T0. Group laws: associativity, identity, and inverses when `α_0` is a unit (field case). -/
theorem Pt.mul_assoc {R : Type*} [CommRing R] (x y z : Pt n N R) :
    (x.mul y).mul z = x.mul (y.mul z) := by
  ext i a
  · exact congr_fun (tmul_assoc x.α y.α z.α) i
  · dsimp [Pt.mul]
    rw [tmul_add, tmul_assoc]
    ring

theorem Pt.one_mul {R : Type*} [CommRing R] (x : Pt n N R) : Pt.one.mul x = x := by
  ext i a
  · exact congr_fun (one_tmul x.α) i
  · dsimp [Pt.mul, Pt.one]
    rw [zero_add]
    exact congr_fun (one_tmul (x.β i)) a

theorem Pt.mul_one {R : Type*} [CommRing R] (x : Pt n N R) : x.mul Pt.one = x := by
  ext i a
  · exact congr_fun (tmul_one x.α) i
  · dsimp [Pt.mul, Pt.one]
    rw [tmul_zero, add_zero]

theorem Pt.exists_inv {R : Type*} [Field R] (x : Pt n N R) (hx : x.α 0 ≠ 0) :
    ∃ y : Pt n N R, y.α 0 ≠ 0 ∧ x.mul y = Pt.one ∧ y.mul x = Pt.one := by
  obtain ⟨β, hβ0, hxy, hyx⟩ := tmul_exists_inv x.α hx
  refine ⟨⟨β, fun i a => -(tmul β (x.β i) a)⟩, hβ0, ?_, ?_⟩
  · ext i a
    · exact congr_fun hxy i
    · dsimp [Pt.mul, Pt.one]
      have hneg : tmul x.α (fun b => -(tmul β (x.β i) b)) a =
          -(tmul x.α (tmul β (x.β i)) a) := by
        unfold tmul; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
      rw [hneg, ← tmul_assoc, hxy, one_tmul]
      ring
  · ext i a
    · exact congr_fun hyx i
    · dsimp [Pt.mul, Pt.one]
      ring

/-- Helper: ring homomorphisms commute with `tmul`. -/
private lemma map_tmul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (α β : Fin (N + 1) → R) (a : Fin (N + 1)) :
    f (tmul α β a) = tmul (fun c => f (α c)) (fun c => f (β c)) a := by
  unfold tmul
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- Helper: ring homomorphisms commute with `Pt.mul`. -/
private lemma Pt.map_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : Pt n N R) :
    (x.mul y).map f = (x.map f).mul (y.map f) := by
  ext i a
  · exact map_tmul f x.α y.α i
  · dsimp [Pt.map, Pt.mul]
    rw [map_add, map_tmul f x.α (y.β i) a]

/-- T0b. `transl` is anti-multiplicative in `x` (`P((xy)Y) = P(x(yY))`; corrected after altair's
report, msg 1330) and `transl one = id`; hence bijective for units. -/
theorem transl_mul {E : Type*} [CommRing E] (x y : Pt n N E) (P : MvPolynomial (Idx n N) E) :
    transl (x.mul y) P = transl y (transl x P) := by
  have hhom : transl (x.mul y) = (transl y).comp (transl x) := by
    apply MvPolynomial.algHom_ext
    intro idx
    rw [AlgHom.comp_apply, transl, transl, transl, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    let φ : MvPolynomial (Idx n N) E →ₐ[E] MvPolynomial (Idx n N) E := aeval (mulPoly y)
    let Y : Pt n N (MvPolynomial (Idx n N) E) :=
      ⟨fun a => MvPolynomial.X (none, a), fun i a => MvPolynomial.X (some i, a)⟩
    have hcomp_coords : ∀ (z : Pt n N (MvPolynomial (Idx n N) E)) (k : Idx n N),
        φ (z.coords k) = (z.map φ.toRingHom).coords k := by
      intro z k
      cases k with
      | mk o a => cases o <;> rfl
    change ((((x.mul y).map (MvPolynomial.C (σ := Idx n N))).mul Y).coords idx) =
      φ (((x.map (MvPolynomial.C (σ := Idx n N))).mul Y).coords idx)
    rw [hcomp_coords]
    have hmap_x : (x.map (MvPolynomial.C (σ := Idx n N))).map φ.toRingHom =
        x.map (MvPolynomial.C (σ := Idx n N)) := by
      ext i a <;> simp [Pt.map]
    have hmap_Y : Y.map φ.toRingHom =
        (y.map (MvPolynomial.C (σ := Idx n N))).mul Y := by
      ext i a
      · simp [Pt.map, Y, φ, mulPoly, Pt.coords]
      · simp [Pt.map, Y, φ, mulPoly, Pt.coords]
    have heq_pt : ((x.mul y).map (MvPolynomial.C (σ := Idx n N))).mul Y =
        ((x.map (MvPolynomial.C (σ := Idx n N))).mul Y).map φ.toRingHom := by
      rw [Pt.map_mul φ.toRingHom, hmap_x, hmap_Y,
          ← Pt.mul_assoc, ← Pt.map_mul (MvPolynomial.C (σ := Idx n N))]
    exact congr_fun (congr_arg Pt.coords heq_pt) idx
  exact DFunLike.congr_fun hhom P

theorem transl_one {E : Type*} [CommRing E] (P : MvPolynomial (Idx n N) E) :
    transl (Pt.one : Pt n N E) P = P := by
  have hhom : transl (Pt.one : Pt n N E) = AlgHom.id E (MvPolynomial (Idx n N) E) := by
    apply MvPolynomial.algHom_ext
    intro idx
    rw [AlgHom.id_apply, transl, MvPolynomial.aeval_X]
    dsimp [mulPoly]
    let Y : Pt n N (MvPolynomial (Idx n N) E) :=
      ⟨fun a => MvPolynomial.X (none, a), fun i a => MvPolynomial.X (some i, a)⟩
    have hmap_one : (Pt.one : Pt n N E).map (MvPolynomial.C (σ := Idx n N)) = Pt.one := by
      ext i a
      · dsimp [Pt.map, Pt.one]; split_ifs <;> simp
      · dsimp [Pt.map, Pt.one]; simp
    rw [hmap_one, Pt.one_mul Y]
    cases idx with
    | mk o a => cases o <;> rfl
  exact DFunLike.congr_fun hhom P

/-- T2 (σ-descent, generic; proof of `lem:torsor`, echelon argument). Let `σ` be an automorphism
of a field `E` with fixed subfield `𝖪`. An ideal of `E[Y]` stable under `σ` on coefficients is
generated by its polynomials with coefficients in `𝖪`. -/
theorem ideal_eq_map_fixed {E : Type*} [Field E] (σ : E ≃+* E) {ι : Type*}
    (I : Ideal (MvPolynomial ι E)) (hI : ∀ f ∈ I, MvPolynomial.map (σ : E →+* E) f ∈ I) :
    let Kfix : Subfield E :=
      { carrier := {x | σ x = x}
        mul_mem' := fun ha hb => by simp_all
        one_mem' := by simp
        add_mem' := fun ha hb => by simp_all
        zero_mem' := by simp
        neg_mem' := fun ha => by simp_all
        inv_mem' := fun x hx => by simp_all }
    I = Ideal.map (MvPolynomial.map Kfix.subtype) (I.comap (MvPolynomial.map Kfix.subtype)) := by
  classical
  intro Kfix
  let J : Ideal (MvPolynomial ι E) :=
    Ideal.map (MvPolynomial.map Kfix.subtype) (I.comap (MvPolynomial.map Kfix.subtype))
  apply le_antisymm _ Ideal.map_comap_le
  suffices h : ∀ (n : ℕ) (f : MvPolynomial ι E), f ∈ I → f.support.card ≤ n → f ∈ J by
    intro f hf
    exact h f.support.card f hf le_rfl
  intro n
  induction n with
  | zero =>
    intro f _ hcard
    have hsupp : f.support = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hf0 : f = 0 := MvPolynomial.support_eq_empty.mp hsupp
    rw [hf0]
    exact J.zero_mem
  | succ n ih =>
    intro f hf hcard
    by_cases hle : f.support.card ≤ n
    · exact ih f hf hle
    have hne : f.support.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m₀, hm₀⟩ := hne
    have hc : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
    let g : MvPolynomial ι E := MvPolynomial.C (f.coeff m₀)⁻¹ * f
    have hgI : g ∈ I := I.mul_mem_left _ hf
    have hgm₀ : g.coeff m₀ = 1 := by
      simp [g, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
    have hgsupp : g.support ⊆ f.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hzero
      apply hm
      simp [g, MvPolynomial.coeff_C_mul, hzero]
    have hgcard : g.support.card ≤ n + 1 := (Finset.card_le_card hgsupp).trans hcard
    have hfg : f = MvPolynomial.C (f.coeff m₀) * g := by
      simp [g, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc]
    let h : MvPolynomial ι E := MvPolynomial.map (σ : E →+* E) g - g
    have hhI : h ∈ I := I.sub_mem (hI g hgI) hgI
    have hhsupp_sub : h.support ⊆ g.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hzero
      apply hm
      simp [h, MvPolynomial.coeff_map, hzero]
    have hm₀_not_h : m₀ ∉ h.support := by
      rw [MvPolynomial.mem_support_iff]
      simp [h, MvPolynomial.coeff_map, hgm₀]
    have hm₀_g : m₀ ∈ g.support := by
      rw [MvPolynomial.mem_support_iff, hgm₀]
      exact one_ne_zero
    have hhcard : h.support.card ≤ n := by
      have hss : h.support ⊂ g.support :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hhsupp_sub, fun heq => hm₀_not_h (heq ▸ hm₀_g)⟩
      have hlt : h.support.card < g.support.card := Finset.card_lt_card hss
      omega
    by_cases hh0 : h = 0
    · have hfix : ∀ m, σ (g.coeff m) = g.coeff m := by
        intro m
        have := congr_arg (fun p => p.coeff m) hh0
        simp [h, MvPolynomial.coeff_map, sub_eq_zero] at this
        exact this
      let g₀ : MvPolynomial ι Kfix :=
        ∑ m ∈ g.support, MvPolynomial.monomial m ⟨g.coeff m, hfix m⟩
      have hmap_g₀ : MvPolynomial.map Kfix.subtype g₀ = g := by
        apply MvPolynomial.ext
        intro m
        simp only [g₀, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum]
        simp only [Subfield.coe_subtype]
        by_cases hm : m ∈ g.support
        · rw [Finset.sum_eq_single m]
          · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · intro b _ hb; rw [MvPolynomial.coeff_monomial, ite_eq_right hb]
          · intro hnot; exact (hnot hm).elim
        · rw [Finset.sum_eq_zero]
          · exact (MvPolynomial.notMem_support_iff.mp hm).symm
          · intro b hb; rw [MvPolynomial.coeff_monomial, ite_eq_right (fun heq : b = m => hm (heq ▸ hb))]
      have hg₀_mem : g₀ ∈ I.comap (MvPolynomial.map Kfix.subtype) := by
        show MvPolynomial.map Kfix.subtype g₀ ∈ I
        rw [hmap_g₀]
        exact hgI
      have hgJ : g ∈ J := by
        rw [← hmap_g₀]
        exact Ideal.mem_map_of_mem _ hg₀_mem
      rw [hfg]
      exact J.mul_mem_left _ hgJ
    · have hhJ : h ∈ J := ih h hhI hhcard
      have hhne : h.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hh0 (MvPolynomial.support_eq_empty.mp hemp)
      obtain ⟨m₁, hm₁⟩ := hhne
      have hm₁_ne : h.coeff m₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁
      have hm₁_g : m₁ ∈ g.support := hhsupp_sub hm₁
      let g' : MvPolynomial ι E := g - MvPolynomial.C (g.coeff m₁ / h.coeff m₁) * h
      have hg'I : g' ∈ I := I.sub_mem hgI (I.mul_mem_left _ hhI)
      have hg'supp_sub : g'.support ⊆ g.support := by
        intro m hm
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        intro hzero
        apply hm
        have hhzero : h.coeff m = 0 := by
          simp [h, MvPolynomial.coeff_map, hzero]
        simp [g', MvPolynomial.coeff_C_mul, hzero, hhzero]
      have hm₁_not_g' : m₁ ∉ g'.support := by
        rw [MvPolynomial.mem_support_iff]
        simp [g', MvPolynomial.coeff_C_mul, div_mul_cancel₀ _ hm₁_ne]
      have hg'card : g'.support.card ≤ n := by
        have hss : g'.support ⊂ g.support :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hg'supp_sub, fun heq => hm₁_not_g' (heq ▸ hm₁_g)⟩
        have hlt : g'.support.card < g.support.card := Finset.card_lt_card hss
        omega
      have hg'J : g' ∈ J := ih g' hg'I hg'card
      have hgJ : g ∈ J := by
        have hgeq : g = g' + MvPolynomial.C (g.coeff m₁ / h.coeff m₁) * h := by
          simp [g']
        rw [hgeq]
        exact J.add_mem hg'J (J.mul_mem_left _ hhJ)
      rw [hfg]
      exact J.mul_mem_left _ hgJ

/-! ### The Carlitz data -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- `Ψ`: `α_a = 𝒟^{[a]} ω`, `β_{i,a} = 𝒟^{[a]} f_{u_i}`, as Laurent series. -/
noncomputable def PsiPt (π : K) (u : Fin n → K) : Pt n N (LaurentSeries K) :=
  ⟨fun a => HahnSeries.ofPowerSeries ℤ K (hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).fSeries π)),
   fun i a => HahnSeries.ofPowerSeries ℤ K (hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).fSeries (u i)))⟩

/-- `𝓜 = (t + ε - θ, (e(u_i))_i)`. -/
noncomputable def MPt (u : Fin n → K) : Pt n N (LaurentSeries K) :=
  ⟨fun a => if a.1 = 0 then HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K))
    else if a.1 = 1 then 1 else 0,
   fun i a => if a.1 = 0 then HahnSeries.C ((carlitzData (Fq := Fq) (K := K)).expVal (u i)) else 0⟩

variable (Fq) in
/-- `σ` on points: coefficientwise `q`-power on Laurent series. -/
def frobPt (x : Pt n N (LaurentSeries K)) : Pt n N (LaurentSeries K) :=
  ⟨fun a => (x.α a).map (qPowZeroHom Fq), fun i a => (x.β i a).map (qPowZeroHom Fq)⟩

/-- DT1 helper: `(m : K) ^ q = (m : K)` for every `m : ℕ` when `Fq` embeds in `K`. -/
private lemma natCast_pow_card_eq (m : ℕ) : (m : K) ^ Fintype.card Fq = (m : K) := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP K (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  rw [hk, ← iterateFrobenius_def, map_natCast]

/-- DT1 helper: coefficientwise `q`-power on Laurent series commutes with `hasseT`. -/
private lemma map_qPow_hasseT (a : ℕ) (f : PowerSeries K) :
    (HahnSeries.ofPowerSeries ℤ K (hasseT a f)).map (qPowZeroHom Fq) =
      HahnSeries.ofPowerSeries ℤ K (hasseT a (coeffPow (Fintype.card Fq) f)) := by
  ext z
  cases z with
  | ofNat b =>
    change ((HahnSeries.ofPowerSeries ℤ K (hasseT a f)).coeff (b : ℤ)) ^ Fintype.card Fq =
      (HahnSeries.ofPowerSeries ℤ K (hasseT a (coeffPow (Fintype.card Fq) f))).coeff (b : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      coeff_hasseT, coeff_hasseT, mul_pow, natCast_pow_card_eq (Fq := Fq) (K := K)]
    simp [coeffPow]
  | negSucc b =>
    have hnotin : Int.negSucc b ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
      rintro ⟨j, hj⟩
      change (j : ℤ) = Int.negSucc b at hj
      omega
    change ((HahnSeries.ofPowerSeries ℤ K (hasseT a f)).coeff (Int.negSucc b)) ^ Fintype.card Fq =
      (HahnSeries.ofPowerSeries ℤ K (hasseT a (coeffPow (Fintype.card Fq) f))).coeff (Int.negSucc b)
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range hnotin, HahnSeries.embDomain_of_notMem_range hnotin,
      zero_pow Fintype.card_ne_zero]

/-- DT1 helper: `hasseT a ((X - C θ) * f + C c)` for `a = 0` and `a = k + 1`. -/
private lemma hasseT_linear_mul_add_C_torsor (θ c : K) (f : PowerSeries K) :
    (hasseT 0 ((PowerSeries.X - PowerSeries.C θ) * f + PowerSeries.C c) =
      (PowerSeries.X - PowerSeries.C θ) * hasseT 0 f + PowerSeries.C c) ∧
    (∀ k : ℕ, hasseT (k + 1) ((PowerSeries.X - PowerSeries.C θ) * f + PowerSeries.C c) =
      (PowerSeries.X - PowerSeries.C θ) * hasseT (k + 1) f + hasseT k f) := by
  have hadd : ∀ (a : ℕ) (g₁ g₂ : PowerSeries K), hasseT a (g₁ + g₂) = hasseT a g₁ + hasseT a g₂ :=
    fun a g₁ g₂ => by ext b; simp [mul_add]
  have h0 : ∀ g : PowerSeries K, hasseT 0 g = g := fun g => by ext b; simp
  have hC : ∀ k : ℕ, hasseT (k + 1) (PowerSeries.C c) = 0 := fun k => by
    ext b; rw [coeff_hasseT, PowerSeries.coeff_C, ite_eq_right (by omega), mul_zero, map_zero]
  have hlin0 : hasseT 0 (PowerSeries.X - PowerSeries.C θ : PowerSeries K) =
      PowerSeries.X - PowerSeries.C θ := h0 _
  have hlin1 : hasseT 1 (PowerSeries.X - PowerSeries.C θ : PowerSeries K) = 1 := by
    ext b
    rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero b), sub_zero, PowerSeries.coeff_one]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  have hlin_ge2 : ∀ j : ℕ, hasseT (j + 2) (PowerSeries.X - PowerSeries.C θ : PowerSeries K) = 0 := by
    intro j; ext b
    rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero, map_zero]
  refine ⟨by rw [h0, h0], fun k => ?_⟩
  rw [hadd, hC, add_zero, hasseT_mul, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range k,
      hasseT (1 + (j + 1)) (PowerSeries.X - PowerSeries.C θ) *
        hasseT (k + 1 - (1 + (j + 1))) f = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [show 1 + (j + 1) = j + 2 by omega, hlin_ge2, zero_mul]
  simp only [htail, add_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_right, hlin0, hlin1,
    one_mul, add_comm]

/-- DT1 helper: `tmul` against `(MPt u).α` multiplies by `t - θ` and adds the previous term. -/
private lemma tmul_MPt_alpha (u : Fin n → K) (β : Fin (N + 1) → LaurentSeries K)
    (a : Fin (N + 1)) :
    tmul (MPt (Fq := Fq) (N := N) u).α β a =
      match a with
      | ⟨0, h⟩ => HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)) *
          β ⟨0, h⟩
      | ⟨k + 1, h⟩ => HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K)) *
          β ⟨k + 1, h⟩ + β ⟨k, Nat.lt_of_succ_lt h⟩ := by
  let tθ := HahnSeries.ofPowerSeries ℤ K (PowerSeries.X - PowerSeries.C (theta Fq K))
  cases a with
  | mk m hm =>
    cases m with
    | zero =>
      unfold tmul
      rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin (N + 1))]
      · simp [MPt]
      · intro c _ hc
        have hc0 : c.1 ≠ 0 := fun h0 => hc (Fin.ext h0)
        simp [hc0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ k =>
      have hk : k < N + 1 := Nat.lt_of_succ_lt hm
      have h1 : 1 < N + 1 := by omega
      unfold tmul
      have hne : (⟨0, by omega⟩ : Fin (N + 1)) ≠ ⟨1, h1⟩ := fun h => by
        have := congr_arg Fin.val h; exact Nat.zero_ne_one this
      rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (N + 1)) ⟨1, h1⟩ hne]
      · simp [MPt]
      · intro c _ hc
        have hcv1 : c.1 ≠ 1 := fun h => hc.2 (Fin.ext h)
        simp [MPt, hcv1]
        intro _ hc0; exact absurd hc0 hc.1
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- T1. `σΨ = 𝓜 Ψ` (from `σω = (t-θ)ω`, `σ f_u = (t-θ) f_u + e(u)`, and `J_N` commuting with
`σ`). -/
theorem frob_PsiPt (π : K) (hper : (carlitzData (Fq := Fq) (K := K)).expVal π = 0) (u : Fin n → K) :
    frobPt Fq (PsiPt (Fq := Fq) (N := N) π u) = (MPt (Fq := Fq) (N := N) u).mul (PsiPt (Fq := Fq) π u) := by
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  have htel : ∀ w : K, coeffPow (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).fSeries w) =
      (PowerSeries.X - PowerSeries.C (theta Fq K)) *
        (carlitzData (Fq := Fq) (K := K)).fSeries w +
        PowerSeries.C ((carlitzData (Fq := Fq) (K := K)).expVal w) := by
    intro w
    have ht := (carlitzData (Fq := Fq) (K := K)).tel_series w
    have hsum : ∑ j : Fin (carlitzData (Fq := Fq) (K := K)).r,
        PowerSeries.C ((carlitzData (Fq := Fq) (K := K)).κ (j.1 + 1)) *
          (carlitzData (Fq := Fq) (K := K)).Gcol w j =
        coeffPow (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).fSeries w) := by
      have hG : (carlitzData (Fq := Fq) (K := K)).Gcol w ⟨0, Nat.one_pos⟩ =
          coeffPow (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).fSeries w) := by
        ext m
        simp [DrinfeldData.Gcol, DrinfeldData.Q0, carlitzData, coeffPow]
      rw [show (∑ j : Fin (carlitzData (Fq := Fq) (K := K)).r,
            PowerSeries.C ((carlitzData (Fq := Fq) (K := K)).κ (j.1 + 1)) *
              (carlitzData (Fq := Fq) (K := K)).Gcol w j) =
          PowerSeries.C ((carlitzData (Fq := Fq) (K := K)).κ 1) *
            (carlitzData (Fq := Fq) (K := K)).Gcol w ⟨0, Nat.one_pos⟩ from by
        change ∑ j : Fin 1, _ = _
        rw [Fin.sum_univ_one]; rfl]
      rw [hG, show (carlitzData (Fq := Fq) (K := K)).κ 1 = 1 by simp [carlitzData], map_one, one_mul]
    rw [hsum] at ht
    exact eq_add_of_sub_eq ht.symm
  dsimp only [frobPt, Pt.mul]
  congr 1
  · funext a
    rw [show (PsiPt (Fq := Fq) (N := N) π u).α a =
      HahnSeries.ofPowerSeries ℤ K (hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).fSeries π)) from rfl]
    rw [map_qPow_hasseT, htel π, hper, map_zero, add_zero]
    rw [tmul_MPt_alpha]
    have ⟨h0, hsucc⟩ := hasseT_linear_mul_add_C_torsor (theta Fq K) 0
      ((carlitzData (Fq := Fq) (K := K)).fSeries π)
    rw [map_zero, add_zero] at h0 hsucc
    cases a with
    | mk m hm =>
      cases m with
      | zero =>
        dsimp only
        rw [h0, add_zero, map_mul]
        rfl
      | succ k =>
        dsimp only
        rw [hsucc k, map_add, map_mul]
        rfl
  · funext i a
    rw [show (PsiPt (Fq := Fq) (N := N) π u).β i a =
      HahnSeries.ofPowerSeries ℤ K (hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).fSeries (u i))) from rfl]
    rw [map_qPow_hasseT, htel (u i), tmul_MPt_alpha]
    have ⟨h0, hsucc⟩ := hasseT_linear_mul_add_C_torsor (theta Fq K)
      ((carlitzData (Fq := Fq) (K := K)).expVal (u i))
      ((carlitzData (Fq := Fq) (K := K)).fSeries (u i))
    cases a with
    | mk m hm =>
      cases m with
      | zero =>
        simp only [MPt, ↓reduceIte]
        rw [h0, map_add, map_mul, add_comm, HahnSeries.ofPowerSeries_C]
        rfl
      | succ k =>
        simp only [MPt, Nat.succ_ne_zero, ↓reduceIte, zero_add]
        rw [hsucc k, map_add, map_mul]
        rfl

/-- The ideal `𝔓` of `Ψ` over `K(t)`. -/
noncomputable def PIdeal (π : K) (u : Fin n → K) : Ideal (MvPolynomial (Idx n N) (RatFunc K)) :=
  RingHom.ker (MvPolynomial.aeval (R := RatFunc K) (PsiPt (Fq := Fq) (N := N) π u).coords).toRingHom

/-- The translated ideal `J = transl Ψ (𝔓 · K((t))[Y])`. -/
noncomputable def JIdeal (π : K) (u : Fin n → K) : Ideal (MvPolynomial (Idx n N) (LaurentSeries K)) :=
  (Ideal.map (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)))
    (PIdeal (Fq := Fq) (N := N) π u)).map (transl (PsiPt (Fq := Fq) (N := N) π u)).toRingHom

/-- `𝖪 = 𝔽_q(t) → K((t))` (coefficients through `𝔽_q → K`). -/
noncomputable def constRat : RatFunc Fq →+* LaurentSeries K :=
  (algebraMap (RatFunc K) (LaurentSeries K)).comp
    (RatFunc.mapRingHom ((Polynomial.mapRingHom ((algebraMap (RatFunc Fq) K).comp
      (algebraMap Fq (RatFunc Fq))))) (by
        intro x hx
        exact mem_nonZeroDivisors_of_ne_zero ((Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr
          (nonZeroDivisors.ne_zero hx))))

/-- `𝔊 = J ∩ 𝖪[Y]`. -/
noncomputable def GIdeal (π : K) (u : Fin n → K) : Ideal (MvPolynomial (Idx n N) (RatFunc Fq)) :=
  (JIdeal (Fq := Fq) (N := N) π u).comap (MvPolynomial.map (constRat (Fq := Fq) (K := K)))

variable (K) in
/-- `Λ`: an algebraic closure of `K((t))`. -/
abbrev Lam := AlgebraicClosure (LaurentSeries K)

/-- `𝖪 → Λ` and `K(t) → Λ`. -/
noncomputable def constLam : RatFunc Fq →+* Lam K :=
  (algebraMap (LaurentSeries K) (Lam K)).comp (constRat (Fq := Fq) (K := K))

noncomputable def ratLam : RatFunc K →+* Lam K :=
  (algebraMap (LaurentSeries K) (Lam K)).comp (algebraMap (RatFunc K) (LaurentSeries K))

/-- `G = Z(𝔊) ∩ H(Λ)`. -/
def GSet (π : K) (u : Fin n → K) : Set (Pt n N (Lam K)) :=
  {g | g.α 0 ≠ 0 ∧ ∀ P ∈ GIdeal (Fq := Fq) (N := N) π u,
    eval g.coords (MvPolynomial.map (constLam (Fq := Fq) (K := K)) P) = 0}

/-- `X(Λ) = Z(𝔓) ∩ H(Λ)`, the `Λ`-points of the locus of `Ψ` over `K(t)`. -/
def XSet (π : K) (u : Fin n → K) : Set (Pt n N (Lam K)) :=
  {x | x.α 0 ≠ 0 ∧ ∀ P ∈ PIdeal (Fq := Fq) (N := N) π u,
    eval x.coords (MvPolynomial.map (ratLam (K := K)) P) = 0}

/-- `Ψ` as a `Λ`-point. -/
noncomputable def PsiLam (π : K) (u : Fin n → K) : Pt n N (Lam K) :=
  (PsiPt (Fq := Fq) (N := N) π u).map (algebraMap (LaurentSeries K) (Lam K))

/-- Hypotheses of Case 1: `π` a nonzero period and `π, u_1..u_n` linearly independent over `k`. -/
structure Case1 (π : K) (u : Fin n → K) : Prop where
  ne : π ≠ 0
  per : (carlitzData (Fq := Fq) (K := K)).expVal π = 0
  indep : LinearIndependent (RatFunc Fq) (Fin.cons π u : Fin (n + 1) → K)

/-- DT3a helper: `x ↦ x^q` as a ring automorphism of the algebraically closed field `K`. -/
noncomputable def qPowRingEquiv (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] : K ≃+* K :=
  RingEquiv.ofBijective
    ({ toFun := fun x => x ^ Fintype.card Fq
       map_one' := one_pow _
       map_mul' := fun _ _ => mul_pow _ _ _
       map_zero' := zero_pow Fintype.card_ne_zero
       map_add' := fun a b => by
         haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
         obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
         have hch : CharP (RatFunc Fq) (ringChar Fq) :=
           (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
         haveI : CharP K (ringChar Fq) :=
           (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
         rw [hk, add_pow_char_pow] } : K →+* K)
    ⟨fun a b h => by
        have hsub : (a - b) ^ Fintype.card Fq = 0 := by
          haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
          obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
          have hch : CharP (RatFunc Fq) (ringChar Fq) :=
            (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
          haveI : CharP K (ringChar Fq) :=
            (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
          have hab : a ^ Fintype.card Fq = b ^ Fintype.card Fq := h
          rw [hk, sub_pow_char_pow, ← hk, hab, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub),
      fun y => by
        haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
        have hdeg : (Polynomial.X ^ Fintype.card Fq - Polynomial.C y).degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C Fintype.card_pos]
          exact_mod_cast Fintype.card_ne_zero
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
        refine ⟨x, ?_⟩
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
        exact hx⟩

/-- DT3a helper: coefficientwise Frobenius automorphism `σ` of `K((t))`. -/
noncomputable def laurentFrobEquiv (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] :
    LaurentSeries K ≃+* LaurentSeries K where
  toFun f := f.map (qPowRingEquiv Fq K).toRingHom
  invFun f := f.map (qPowRingEquiv Fq K).symm.toRingHom
  left_inv f := by ext z; simp [HahnSeries.map_coeff]
  right_inv f := by ext z; simp [HahnSeries.map_coeff]
  map_mul' f g := HahnSeries.map_mul (qPowRingEquiv Fq K).toRingHom.toNonUnitalRingHom
  map_add' f g := by ext z; simp [HahnSeries.map_coeff, map_add]

/-- DT3a helper: `laurentFrobEquiv` agrees with `HahnSeries.map (qPowZeroHom Fq)`. -/
private lemma laurentFrobEquiv_apply (f : LaurentSeries K) :
    laurentFrobEquiv Fq K f = f.map (qPowZeroHom Fq) := by
  ext z
  simp only [laurentFrobEquiv, HahnSeries.map_coeff]
  rfl

/-- DT3a helper: `algebraMap (Polynomial L) (RatFunc L) P = RatFunc.ofFractionRing (Localization.mk P 1)`. -/
lemma ratFunc_algebraMap_eq_mk {L : Type*} [Field L] (P : Polynomial L) :
    algebraMap (Polynomial L) (RatFunc L) P =
      RatFunc.ofFractionRing (Localization.mk P (1 : nonZeroDivisors (Polynomial L))) := by
  simp [Localization.mk_one_eq_algebraMap]

/-- DT3a helper: coefficientwise Frobenius automorphism `σ` of `K(t)`. -/
noncomputable def ratFuncFrobEquiv (Fq : Type*) [Field Fq] [Fintype Fq]
    (K : Type*) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] :
    RatFunc K ≃+* RatFunc K :=
  let hφ : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap (Polynomial.mapRingHom (qPowRingEquiv Fq K).toRingHom)
        (nonZeroDivisors (Polynomial K)) := by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff (qPowRingEquiv Fq K).injective).mpr (nonZeroDivisors.ne_zero hx))
  let hψ : nonZeroDivisors (Polynomial K) ≤
      Submonoid.comap (Polynomial.mapRingHom (qPowRingEquiv Fq K).symm.toRingHom)
        (nonZeroDivisors (Polynomial K)) := by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero
      ((Polynomial.map_ne_zero_iff (qPowRingEquiv Fq K).symm.injective).mpr
        (nonZeroDivisors.ne_zero hx))
  let φ := RatFunc.mapRingHom (Polynomial.mapRingHom (qPowRingEquiv Fq K).toRingHom) hφ
  let ψ := RatFunc.mapRingHom (Polynomial.mapRingHom (qPowRingEquiv Fq K).symm.toRingHom) hψ
  { toFun := φ
    invFun := ψ
    left_inv := fun r => by
      have h : ψ.comp φ = RingHom.id (RatFunc K) := by
        apply IsFractionRing.ringHom_ext (A := Polynomial K)
        intro P
        simp only [RingHom.comp_apply, RingHom.id_apply, φ, ψ, ratFunc_algebraMap_eq_mk]
        change RatFunc.map (Polynomial.mapRingHom (qPowRingEquiv Fq K).symm.toRingHom) hψ
          (RatFunc.map (Polynomial.mapRingHom (qPowRingEquiv Fq K).toRingHom) hφ
            (RatFunc.ofFractionRing (Localization.mk P 1))) = _
        rw [RatFunc.map_apply_ofFractionRing_mk, RatFunc.map_apply_ofFractionRing_mk]
        simp [Polynomial.map_map]
      exact DFunLike.congr_fun h r
    right_inv := fun r => by
      have h : φ.comp ψ = RingHom.id (RatFunc K) := by
        apply IsFractionRing.ringHom_ext (A := Polynomial K)
        intro P
        simp only [RingHom.comp_apply, RingHom.id_apply, φ, ψ, ratFunc_algebraMap_eq_mk]
        change RatFunc.map (Polynomial.mapRingHom (qPowRingEquiv Fq K).toRingHom) hφ
          (RatFunc.map (Polynomial.mapRingHom (qPowRingEquiv Fq K).symm.toRingHom) hψ
            (RatFunc.ofFractionRing (Localization.mk P 1))) = _
        rw [RatFunc.map_apply_ofFractionRing_mk, RatFunc.map_apply_ofFractionRing_mk]
        simp [Polynomial.map_map]
      exact DFunLike.congr_fun h r
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

/-- DT3a helper: `laurentFrobEquiv` intertwines `algebraMap K(t) K((t))` with `ratFuncFrobEquiv`. -/
private lemma laurentFrobEquiv_algebraMap_ratFunc (r : RatFunc K) :
    laurentFrobEquiv Fq K (algebraMap (RatFunc K) (LaurentSeries K) r) =
      algebraMap (RatFunc K) (LaurentSeries K) (ratFuncFrobEquiv Fq K r) := by
  have h : (laurentFrobEquiv Fq K).toRingHom.comp (algebraMap (RatFunc K) (LaurentSeries K)) =
      (algebraMap (RatFunc K) (LaurentSeries K)).comp (ratFuncFrobEquiv Fq K).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := Polynomial K)
    intro P
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hlhs : algebraMap (RatFunc K) (LaurentSeries K) (algebraMap (Polynomial K) (RatFunc K) P) =
        HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K) := by
      rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      rfl
    have hrf : ratFuncFrobEquiv Fq K (algebraMap (Polynomial K) (RatFunc K) P) =
        algebraMap (Polynomial K) (RatFunc K) (P.map (qPowRingEquiv Fq K).toRingHom) := by
      have hφ : nonZeroDivisors (Polynomial K) ≤
          Submonoid.comap (Polynomial.mapRingHom (qPowRingEquiv Fq K).toRingHom)
            (nonZeroDivisors (Polynomial K)) := fun x hx =>
        mem_nonZeroDivisors_of_ne_zero
          ((Polynomial.map_ne_zero_iff (qPowRingEquiv Fq K).injective).mpr (nonZeroDivisors.ne_zero hx))
      change RatFunc.map (Polynomial.mapRingHom (qPowRingEquiv Fq K).toRingHom) hφ
        (algebraMap (Polynomial K) (RatFunc K) P) = _
      rw [ratFunc_algebraMap_eq_mk, RatFunc.map_apply_ofFractionRing_mk]
      simp only [Polynomial.coe_mapRingHom]
      have h1 : (⟨Polynomial.mapRingHom (qPowRingEquiv Fq K).toRingHom (1 : Polynomial K), by
          exact mem_nonZeroDivisors_of_ne_zero (by simp)⟩ : nonZeroDivisors (Polynomial K)) = 1 := by
        apply Subtype.ext; simp
      exact (congr_arg (fun d => RatFunc.ofFractionRing (Localization.mk _ d)) h1).trans
        (ratFunc_algebraMap_eq_mk _).symm
    rw [hlhs, hrf,
      ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
    ext z
    cases z with
    | ofNat m =>
      change (qPowRingEquiv Fq K) ((HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K)).coeff (m : ℤ)) =
        (HahnSeries.ofPowerSeries ℤ K ((P.map (qPowRingEquiv Fq K).toRingHom : Polynomial K) : PowerSeries K)).coeff (m : ℤ)
      rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
      rfl
    | negSucc m =>
      have hnotin : Int.negSucc m ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
        rintro ⟨j, hj⟩
        change (j : ℤ) = Int.negSucc m at hj
        omega
      change (qPowRingEquiv Fq K) ((HahnSeries.ofPowerSeries ℤ K (P : PowerSeries K)).coeff (Int.negSucc m)) =
        (HahnSeries.ofPowerSeries ℤ K ((P.map (qPowRingEquiv Fq K).toRingHom : Polynomial K) : PowerSeries K)).coeff (Int.negSucc m)
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range hnotin, HahnSeries.embDomain_of_notMem_range hnotin,
        map_zero]
  exact DFunLike.congr_fun h r

/-- DT3a helper: `MPt u` lifted to `Pt n N (RatFunc K)`. -/
noncomputable def MPtRF (u : Fin n → K) : Pt n N (RatFunc K) :=
  ⟨fun a => if a.1 = 0 then algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (theta Fq K))
    else if a.1 = 1 then 1 else 0,
   fun i a => if a.1 = 0 then RatFunc.C ((carlitzData (Fq := Fq) (K := K)).expVal (u i)) else 0⟩

private lemma MPtRF_map_eq (u : Fin n → K) :
    (MPtRF (Fq := Fq) (N := N) u).map (algebraMap (RatFunc K) (LaurentSeries K)) =
      MPt (Fq := Fq) (N := N) u := by
  cases hM : MPtRF (Fq := Fq) (N := N) u with | mk α β =>
  simp only [Pt.map, MPt]
  congr 1
  · funext a
    have ha := congr_fun (congr_arg Pt.α hM) a
    dsimp [MPtRF] at ha
    rw [← ha]
    split_ifs
    · rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      change HahnSeries.ofPowerSeries ℤ K ((Polynomial.X - Polynomial.C (theta Fq K) : Polynomial K) : PowerSeries K) = _
      simp [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
    · simp
    · simp
  · funext i a
    have ha := congr_fun (congr_fun (congr_arg Pt.β hM) i) a
    dsimp [MPtRF] at ha
    rw [← ha]
    split_ifs
    · have hp : RatFunc.C ((carlitzData (Fq := Fq) (K := K)).expVal (u i)) =
          algebraMap (Polynomial K) (RatFunc K)
            (Polynomial.C ((carlitzData (Fq := Fq) (K := K)).expVal (u i))) := rfl
      rw [hp, ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
      change HahnSeries.ofPowerSeries ℤ K
        ((Polynomial.C ((carlitzData (Fq := Fq) (K := K)).expVal (u i)) : Polynomial K) : PowerSeries K) = _
      simp [Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    · simp

/-- DT3a helper: `MPtRF u` has invertible `α_0 = t - θ ≠ 0`. -/
private lemma MPtRF_alpha0_ne (u : Fin n → K) : (MPtRF (Fq := Fq) (N := N) u).α 0 ≠ 0 := by
  dsimp [MPtRF]
  intro h0
  exact Polynomial.X_sub_C_ne_zero (theta Fq K)
    (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact h0))

/-- DT3a helper: `Pt.map f` commutes with `transl`. -/
private lemma map_transl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Pt n N R) (P : MvPolynomial (Idx n N) R) :
    MvPolynomial.map f (transl x P) = transl (x.map f) (MvPolynomial.map f P) := by
  let lhs : MvPolynomial (Idx n N) R →+* MvPolynomial (Idx n N) S :=
    (MvPolynomial.map f).comp (transl x).toRingHom
  let rhs : MvPolynomial (Idx n N) R →+* MvPolynomial (Idx n N) S :=
    (transl (x.map f)).toRingHom.comp (MvPolynomial.map f)
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [lhs, rhs, transl]
    · intro k
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_X]
      rw [show transl x (X k) = mulPoly x k from MvPolynomial.aeval_X _ _,
        show transl (x.map f) (X k) = mulPoly (x.map f) k from MvPolynomial.aeval_X _ _]
      have htmul : ∀ (α : Fin (N + 1) → R) (β : Fin (N + 1) → MvPolynomial (Idx n N) R)
          (a : Fin (N + 1)),
          MvPolynomial.map f (tmul (fun b => MvPolynomial.C (α b)) β a) =
            tmul (fun b => MvPolynomial.C (f (α b))) (fun b => MvPolynomial.map f (β b)) a := by
        intro α β a
        dsimp [tmul]
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> simp [map_mul]
      cases k with
      | mk o a =>
        cases o with
        | none =>
          change MvPolynomial.map f (tmul (fun b => MvPolynomial.C (x.α b))
            (fun b => X (none, b)) a) =
            tmul (fun b => MvPolynomial.C (f (x.α b))) (fun b => X (none, b)) a
          rw [htmul]
          congr 1; funext b; exact MvPolynomial.map_X f (none, b)
        | some i =>
          change MvPolynomial.map f (MvPolynomial.C (x.β i a) +
            tmul (fun b => MvPolynomial.C (x.α b)) (fun b => X (some i, b)) a) =
            MvPolynomial.C (f (x.β i a)) +
              tmul (fun b => MvPolynomial.C (f (x.α b))) (fun b => X (some i, b)) a
          rw [map_add, MvPolynomial.map_C, htmul]
          congr 1; congr 1; funext b; exact MvPolynomial.map_X f (some i, b)
  exact DFunLike.congr_fun heq P

/-- DT3a helper: `JIdeal` is stable under coefficientwise `σ = laurentFrobEquiv`. -/
private lemma frob_mem_JIdeal {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u)
    {f : MvPolynomial (Idx n N) (LaurentSeries K)}
    (hf : f ∈ JIdeal (Fq := Fq) (N := N) π u) :
    MvPolynomial.map (laurentFrobEquiv Fq K).toRingHom f ∈ JIdeal (Fq := Fq) (N := N) π u := by
  let σ := (laurentFrobEquiv Fq K).toRingHom
  let σrf := (ratFuncFrobEquiv Fq K).toRingHom
  let ι := algebraMap (RatFunc K) (LaurentSeries K)
  let Ψ := PsiPt (Fq := Fq) (N := N) π u
  let M := MPtRF (Fq := Fq) (N := N) u
  have hΨ_frob : Ψ.map σ = (M.map ι).mul Ψ := by
    have hfrob := frob_PsiPt (Fq := Fq) (N := N) π h.per u
    rw [MPtRF_map_eq, ← hfrob]
    change (PsiPt (Fq := Fq) (N := N) π u).map σ = frobPt Fq (PsiPt (Fq := Fq) (N := N) π u)
    simp only [Pt.map, frobPt]
    congr 1 <;> funext <;> exact laurentFrobEquiv_apply (Fq := Fq) _
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨Q, hQ, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨P, hP, rfl⟩
      -- `Q = transl M (map σrf P)` lies in `PIdeal`
      let P' : MvPolynomial (Idx n N) (RatFunc K) := transl M (MvPolynomial.map σrf P)
      have hP'_mem : P' ∈ PIdeal (Fq := Fq) (N := N) π u := by
        change MvPolynomial.aeval (R := RatFunc K) Ψ.coords P' = 0
        have hev : ∀ (R : MvPolynomial (Idx n N) (RatFunc K)),
            MvPolynomial.aeval (R := RatFunc K) Ψ.coords (transl M R) =
              MvPolynomial.aeval (R := RatFunc K) ((M.map ι).mul Ψ).coords R := by
          intro R
          have h1 : (MvPolynomial.aeval (R := RatFunc K) Ψ.coords).comp (transl M) =
              MvPolynomial.aeval (R := RatFunc K) ((M.map ι).mul Ψ).coords := by
            apply MvPolynomial.algHom_ext
            intro k
            rw [AlgHom.comp_apply, MvPolynomial.aeval_X,
              show transl M (X k) = mulPoly M k from MvPolynomial.aeval_X _ _]
            have htmul : ∀ (α : Fin (N + 1) → RatFunc K) (β : Fin (N + 1) → MvPolynomial (Idx n N) (RatFunc K))
                (a : Fin (N + 1)),
                MvPolynomial.aeval (R := RatFunc K) Ψ.coords (tmul (fun b => MvPolynomial.C (α b)) β a) =
                  tmul (fun b => ι (α b)) (fun b => MvPolynomial.aeval (R := RatFunc K) Ψ.coords (β b)) a := by
              intro α β a
              dsimp [tmul]
              rw [map_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              split_ifs
              · rw [map_mul, MvPolynomial.aeval_C]
              · simp
            cases k with
            | mk o a =>
              cases o with
              | none =>
                change MvPolynomial.aeval (R := RatFunc K) Ψ.coords
                  (tmul (fun b => MvPolynomial.C (M.α b)) (fun b => X (none, b)) a) =
                  tmul (fun b => ι (M.α b)) Ψ.α a
                rw [htmul]; congr 1; funext b; exact MvPolynomial.aeval_X _ _
              | some i =>
                change MvPolynomial.aeval (R := RatFunc K) Ψ.coords
                  (MvPolynomial.C (M.β i a) + tmul (fun b => MvPolynomial.C (M.α b)) (fun b => X (some i, b)) a) =
                  ι (M.β i a) + tmul (fun b => ι (M.α b)) (Ψ.β i) a
                rw [map_add, MvPolynomial.aeval_C, htmul]; congr 1; congr 1; funext b; exact MvPolynomial.aeval_X _ _
          exact DFunLike.congr_fun h1 R
        rw [hev, ← hΨ_frob]
        have hσ_ev : MvPolynomial.aeval (R := RatFunc K) (Ψ.map σ).coords (MvPolynomial.map σrf P) =
            σ (MvPolynomial.aeval (R := RatFunc K) Ψ.coords P) := by
          have h1 : ((MvPolynomial.aeval (R := RatFunc K) (Ψ.map σ).coords).toRingHom.comp
              (MvPolynomial.map σrf)) =
            σ.comp (MvPolynomial.aeval (R := RatFunc K) Ψ.coords).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro r
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.map_C, MvPolynomial.aeval_C]
              exact (laurentFrobEquiv_algebraMap_ratFunc r).symm
            · intro k
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.map_X, MvPolynomial.aeval_X]
              cases k with | mk o a => cases o <;> rfl
          exact DFunLike.congr_fun h1 P
        rw [hσ_ev, show MvPolynomial.aeval (R := RatFunc K) Ψ.coords P = 0 from hP, map_zero]
      have heq_img : MvPolynomial.map σ (transl Ψ (MvPolynomial.map ι P)) =
          transl Ψ (MvPolynomial.map ι P') := by
        rw [map_transl, hΨ_frob, transl_mul, MvPolynomial.map_map,
          show σ.comp ι = ι.comp σrf from RingHom.ext fun r =>
            laurentFrobEquiv_algebraMap_ratFunc (Fq := Fq) r,
          ← MvPolynomial.map_map]
        congr 1
        exact (map_transl ι M (MvPolynomial.map σrf P)).symm
      change MvPolynomial.map σ (transl Ψ (MvPolynomial.map ι P)) ∈ JIdeal (Fq := Fq) (N := N) π u
      rw [heq_img]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP'_mem)
    · rw [map_zero, map_zero]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy; rw [map_add, map_add]; exact Ideal.add_mem _ hx hy
    · intro r x _ hx
      rw [smul_eq_mul, map_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hx
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
  · intro r x _ hx
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

/-- DT3a helper: an element `x ∈ K` with `x^q = x` lies in the image of `𝔽_q → K`. -/
private lemma exists_fq_of_pow_card_eq {x : K} (hx : x ^ Fintype.card Fq = x) :
    ∃ a : Fq, (algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) a) = x := by
  classical
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  let S : Finset K := Finset.univ.image emb
  have hcard : S.card = Fintype.card Fq := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
  let P : Polynomial K := Polynomial.X ^ Fintype.card Fq - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun Q : Polynomial K => Q.coeff 1) h0
    have hq_ne1 : Fintype.card Fq ≠ 1 := by
      have := Fintype.one_lt_card (α := Fq); omega
    simp [P, Polynomial.coeff_X_pow, hq_ne1.symm] at h1
  have hS_sub : (S : Set K) ⊆ P.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, S] at hy
    obtain ⟨a, rfl⟩ := hy
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, P, sub_eq_zero, ← map_pow, FiniteField.pow_card]
  have hS_eq : S = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hS_sub
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ Fintype.card Fq := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · simp
          · simpa using Nat.succ_le_of_lt (Fintype.card_pos (α := Fq))
      _ = S.card := hcard.symm
  have hx_mem : x ∈ S := by
    rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hx]
  simpa [S, emb] using hx_mem

/-- DT3a helper: `σ`-fixed elements of `K((t))` that are quotients of restricted power series
lie in the image of `constRat : 𝔽_q(t) → K((t))`. -/
private lemma mem_range_constRat_of_fixed {f : LaurentSeries K}
    (hfix : laurentFrobEquiv Fq K f = f)
    (hfrac : ∃ a b : PowerSeries K, PowerSeries.IsRestricted 1 a ∧ PowerSeries.IsRestricted 1 b ∧
      b ≠ 0 ∧ f * HahnSeries.ofPowerSeries ℤ K b = HahnSeries.ofPowerSeries ℤ K a) :
    f ∈ (constRat (Fq := Fq) (K := K)).range := by
  have hconst : HasConstCoeffs (Fq := Fq) f := fun z => by
    have := congr_arg (fun g : LaurentSeries K => g.coeff z) hfix
    rw [laurentFrobEquiv_apply] at this
    simpa [HahnSeries.map_coeff, qPowZeroHom] using this
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hfrac
  obtain ⟨P, R, hR, hPconst, hRconst, hRP⟩ := isConstRat_of_frac f hconst a b ha hb hb0 hab
  let emb : Fq →+* K := (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))
  let P₀ : Polynomial Fq := ∑ m ∈ P.support, Polynomial.monomial m (exists_fq_of_pow_card_eq (hPconst m)).choose
  let R₀ : Polynomial Fq := ∑ m ∈ R.support, Polynomial.monomial m (exists_fq_of_pow_card_eq (hRconst m)).choose
  have hPmap : P₀.map emb = P := by
    ext m
    rw [Polynomial.coeff_map,
      show P₀.coeff m = ∑ k ∈ P.support, (Polynomial.monomial k (exists_fq_of_pow_card_eq (hPconst k)).choose).coeff m
        from map_sum (Polynomial.lcoeff Fq m) _ _,
      map_sum]
    rw [Finset.sum_congr rfl (g := fun k => if k = m then P.coeff k else 0) (fun k _ => by
      rw [show (Polynomial.monomial k (exists_fq_of_pow_card_eq (hPconst k)).choose).coeff m =
          if k = m then (exists_fq_of_pow_card_eq (hPconst k)).choose else 0 by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]]
      split_ifs with hkm
      · exact (exists_fq_of_pow_card_eq (hPconst k)).choose_spec
      · exact map_zero emb), Finset.sum_ite_eq']
    by_cases hm : m ∈ P.support
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact (Polynomial.notMem_support_iff.mp hm).symm
  have hRmap : R₀.map emb = R := by
    ext m
    rw [Polynomial.coeff_map,
      show R₀.coeff m = ∑ k ∈ R.support, (Polynomial.monomial k (exists_fq_of_pow_card_eq (hRconst k)).choose).coeff m
        from map_sum (Polynomial.lcoeff Fq m) _ _,
      map_sum]
    rw [Finset.sum_congr rfl (g := fun k => if k = m then R.coeff k else 0) (fun k _ => by
      rw [show (Polynomial.monomial k (exists_fq_of_pow_card_eq (hRconst k)).choose).coeff m =
          if k = m then (exists_fq_of_pow_card_eq (hRconst k)).choose else 0 by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]]
      split_ifs with hkm
      · exact (exists_fq_of_pow_card_eq (hRconst k)).choose_spec
      · exact map_zero emb), Finset.sum_ite_eq']
    by_cases hm : m ∈ R.support
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      exact (Polynomial.notMem_support_iff.mp hm).symm
  have hR₀_ne : R₀ ≠ 0 := fun h0 => hR (by rw [← hRmap, h0, Polynomial.map_zero])
  have hR_rf_ne : algebraMap (Polynomial Fq) (RatFunc Fq) R₀ ≠ 0 :=
    fun h0 => hR₀_ne (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) (by rw [map_zero]; exact h0))
  refine ⟨algebraMap (Polynomial Fq) (RatFunc Fq) P₀ / algebraMap (Polynomial Fq) (RatFunc Fq) R₀, ?_⟩
  have hcr_poly : ∀ Q : Polynomial Fq,
      constRat (Fq := Fq) (K := K) (algebraMap (Polynomial Fq) (RatFunc Fq) Q) =
        HahnSeries.ofPowerSeries ℤ K ((Q.map emb : Polynomial K) : PowerSeries K) := by
    intro Q
    have hφ : nonZeroDivisors (Polynomial Fq) ≤
        Submonoid.comap (Polynomial.mapRingHom emb) (nonZeroDivisors (Polynomial K)) :=
      fun x hx => mem_nonZeroDivisors_of_ne_zero
        ((Polynomial.map_ne_zero_iff emb.injective).mpr (nonZeroDivisors.ne_zero hx))
    change algebraMap (RatFunc K) (LaurentSeries K)
      (RatFunc.map (Polynomial.mapRingHom emb) hφ (algebraMap (Polynomial Fq) (RatFunc Fq) Q)) = _
    rw [ratFunc_algebraMap_eq_mk, RatFunc.map_apply_ofFractionRing_mk]
    have hr_eq : RatFunc.ofFractionRing
        (Localization.mk (Q.map emb)
          ⟨Polynomial.mapRingHom emb ↑(1 : nonZeroDivisors (Polynomial Fq)), hφ (1 : nonZeroDivisors (Polynomial Fq)).2⟩) =
        algebraMap (Polynomial K) (RatFunc K) (Q.map emb) := by
      exact (congr_arg (fun d => RatFunc.ofFractionRing (Localization.mk (Q.map emb) d))
        (show (⟨Polynomial.mapRingHom emb ↑(1 : nonZeroDivisors (Polynomial Fq)), hφ (1 : nonZeroDivisors (Polynomial Fq)).2⟩ :
          nonZeroDivisors (Polynomial K)) = 1 from by apply Subtype.ext; simp)).trans
        (ratFunc_algebraMap_eq_mk _).symm
    change algebraMap (RatFunc K) (LaurentSeries K)
      (RatFunc.ofFractionRing (Localization.mk (Q.map emb) _)) = _
    rw [hr_eq, ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
    rfl
  have hR_os_ne : HahnSeries.ofPowerSeries ℤ K (R : PowerSeries K) ≠ 0 := fun h0 => hR (by
    have h1 : (R : PowerSeries K) = 0 :=
      HahnSeries.ofPowerSeries_injective (by rw [h0, (HahnSeries.ofPowerSeries ℤ K).map_zero])
    ext m; have := congr_arg (PowerSeries.coeff m) h1; simpa [Polynomial.coeff_coe] using this)
  apply mul_left_cancel₀ hR_os_ne
  rw [hRP, ← hRmap, ← hPmap, ← hcr_poly R₀, ← hcr_poly P₀, ← map_mul,
    mul_div_cancel₀ _ hR_rf_ne]

/-- DT3a helper: `PowerSeries.IsRestricted 1 (hasseT a ((carlitzData).fSeries w))`. -/
private lemma isRestricted_hasseT_carlitz_fSeries (a : ℕ) (w : K) :
    PowerSeries.IsRestricted 1 (hasseT a ((carlitzData (Fq := Fq) (K := K)).fSeries w)) := by
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  have hq_ge : (1 : ℝ) ≤ Fintype.card Fq := by
    have := Fintype.card_pos (α := Fq); exact_mod_cast this
  have hq_pos : (0 : ℝ) < Fintype.card Fq := by linarith
  have hG_disc : PowerSeries.IsRestricted (Fintype.card Fq)
      ((carlitzData (Fq := Fq) (K := K)).Gcol w ⟨0, Nat.one_pos⟩) :=
    (carlitzData (Fq := Fq) (K := K)).isDisc_Gcol w ⟨0, Nat.one_pos⟩
  have hG_tend := (PowerSeries.isRestricted_iff' (Fintype.card Fq) _).mp hG_disc
  have hG_eq : ∀ m, PowerSeries.coeff m ((carlitzData (Fq := Fq) (K := K)).Gcol w ⟨0, Nat.one_pos⟩) =
      (PowerSeries.coeff m ((carlitzData (Fq := Fq) (K := K)).fSeries w)) ^ Fintype.card Fq := by
    intro m
    simp [DrinfeldData.Gcol, DrinfeldData.Q0, carlitzData, coeffPow]
  have hf_tend : Filter.Tendsto
      (fun m => ‖PowerSeries.coeff m ((carlitzData (Fq := Fq) (K := K)).fSeries w)‖)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hεq : 0 < ε ^ Fintype.card Fq := pow_pos hε _
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hG_tend (ε ^ Fintype.card Fq) hεq
    refine ⟨M, fun m hm => ?_⟩
    have h1 := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hq_pos.le m))] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hle : ‖PowerSeries.coeff m ((carlitzData (Fq := Fq) (K := K)).fSeries w)‖ ^ Fintype.card Fq ≤
        ‖PowerSeries.coeff m ((carlitzData (Fq := Fq) (K := K)).Gcol w ⟨0, Nat.one_pos⟩)‖ *
          (Fintype.card Fq : ℝ) ^ m := by
      rw [hG_eq m, norm_pow]
      exact le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) (one_le_pow₀ hq_ge)
    have hlt : ‖PowerSeries.coeff m ((carlitzData (Fq := Fq) (K := K)).fSeries w)‖ ^ Fintype.card Fq <
        ε ^ Fintype.card Fq := lt_of_le_of_lt hle h1
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge _) hlt
  rw [PowerSeries.isRestricted_iff']
  have hshift := hf_tend.comp (Filter.tendsto_add_atTop_nat a)
  refine squeeze_zero (fun b => mul_nonneg (norm_nonneg _) (by simp)) (fun b => ?_) hshift
  simp only [Function.comp_apply, one_pow, mul_one, coeff_hasseT, norm_mul]
  rw [show b + a = a + b by omega]
  calc ‖(Nat.choose (a + b) a : K)‖ * ‖PowerSeries.coeff (a + b)
        ((carlitzData (Fq := Fq) (K := K)).fSeries w)‖
      ≤ 1 * ‖PowerSeries.coeff (a + b)
          ((carlitzData (Fq := Fq) (K := K)).fSeries w)‖ :=
        mul_le_mul_of_nonneg_right (by
          have hch : CharP (RatFunc Fq) (ringChar Fq) :=
            (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
          haveI : CharP K (ringChar Fq) :=
            (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
          have h1 : ∀ k : ℕ, ‖(k : K)‖ ≤ 1 := fun k => by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Nat.cast_succ]
              exact (IsUltrametricDist.norm_add_le_max (k : K) 1).trans (max_le ih (by simp))
          exact h1 _) (norm_nonneg _)
    _ = ‖PowerSeries.coeff (a + b) ((carlitzData (Fq := Fq) (K := K)).fSeries w)‖ := one_mul _

/-- T3a (`lem:torsor`, descent). `J = 𝔊 · K((t))[Y]`. Proof: restrict to the σ-stable field
`E = K(t)(Ψ) ⊆ Frac(K⟨t⟩)`, apply T2, identify `E^σ = 𝔽_q(t)` by D1b. -/
theorem JIdeal_eq_map_GIdeal {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u) :
    JIdeal (Fq := Fq) (N := N) π u =
      Ideal.map (MvPolynomial.map (constRat (Fq := Fq) (K := K))) (GIdeal (Fq := Fq) (N := N) π u) := by
  haveI : IsUltrametricDist K := CinfField.ultrametric (Fq := Fq)
  let σ := laurentFrobEquiv Fq K
  let ι := algebraMap (RatFunc K) (LaurentSeries K)
  let Ψ := PsiPt (Fq := Fq) (N := N) π u
  let M := MPtRF (Fq := Fq) (N := N) u
  let J := JIdeal (Fq := Fq) (N := N) π u
  -- Subfield `Frac(K⟨t⟩) ⊆ K((t))` of quotients of restricted power series.
  let FracR : Subfield (LaurentSeries K) :=
    { carrier := {f | ∃ a b : PowerSeries K, PowerSeries.IsRestricted 1 a ∧
        PowerSeries.IsRestricted 1 b ∧ b ≠ 0 ∧
        f * HahnSeries.ofPowerSeries ℤ K b = HahnSeries.ofPowerSeries ℤ K a}
      zero_mem' := ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
        one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, PowerSeries.isRestricted_one 1, PowerSeries.isRestricted_one 1,
        one_ne_zero, by simp⟩
      neg_mem' := fun ⟨a, b, ha, hb, hb0, hab⟩ =>
        ⟨-a, b, ha.neg, hb, hb0, by rw [neg_mul, hab, map_neg]⟩
      add_mem' := fun ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ =>
        ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, (ha₁.mul hb₂).add (ha₂.mul hb₁), hb₁.mul hb₂,
          mul_ne_zero hb₁0 hb₂0, by
            rw [map_mul, map_add, map_mul, map_mul, ← h₁, ← h₂]; ring⟩
      mul_mem' := fun ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩ =>
        ⟨a₁ * a₂, b₁ * b₂, ha₁.mul ha₂, hb₁.mul hb₂, mul_ne_zero hb₁0 hb₂0, by
          rw [map_mul, map_mul, ← h₁, ← h₂]; ring⟩
      inv_mem' := fun {f} ⟨a, b, ha, hb, hb0, hab⟩ => by
        by_cases hf : f = 0
        · subst hf; exact ⟨0, 1, PowerSeries.isRestricted_zero 1, PowerSeries.isRestricted_one 1,
            one_ne_zero, by simp⟩
        · have ha0 : a ≠ 0 := fun h0 => by
            rw [h0, map_zero] at hab
            have hbo : HahnSeries.ofPowerSeries ℤ K b ≠ 0 :=
              fun h => hb0 (HahnSeries.ofPowerSeries_injective (by
                rw [h, (HahnSeries.ofPowerSeries ℤ K).map_zero]))
            exact (mul_eq_zero.mp hab).elim hf hbo
          refine ⟨b, a, hb, ha, ha0, ?_⟩
          rw [← hab, ← mul_assoc, inv_mul_cancel₀ hf, one_mul] }
  -- `K(t) ⊆ FracR` and all coordinates of `Ψ` lie in `FracR`.
  have hι_mem : ∀ r : RatFunc K, ι r ∈ FracR := by
    intro r
    have hpoly : ∀ P : Polynomial K, PowerSeries.IsRestricted 1 (P : PowerSeries K) := fun P => by
      rw [PowerSeries.isRestricted_iff']
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_gt_atTop P.natDegree] with m hm
      simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hm]
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial K) r
    have hq_ne_poly : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hq0 : (q : PowerSeries K) ≠ 0 := fun h0 => hq_ne_poly (by
      ext m; have := congr_arg (PowerSeries.coeff m) h0; simpa [Polynomial.coeff_coe] using this)
    refine ⟨(p : PowerSeries K), (q : PowerSeries K), hpoly p, hpoly q, hq0, ?_⟩
    have hqp : ι (algebraMap (Polynomial K) (RatFunc K) q) = HahnSeries.ofPowerSeries ℤ K (q : PowerSeries K) := by
      rw [show ι = algebraMap (RatFunc K) (LaurentSeries K) from rfl,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]; rfl
    have hpp : ι (algebraMap (Polynomial K) (RatFunc K) p) = HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K) := by
      rw [show ι = algebraMap (RatFunc K) (LaurentSeries K) from rfl,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]; rfl
    have hq_ne : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
      fun h0 => hq_ne_poly (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [map_zero]; exact h0))
    rw [← hqp, ← hpp, ← map_mul, div_mul_cancel₀ _ hq_ne]
  have hΨ_mem : ∀ k : Idx n N, Ψ.coords k ∈ FracR := fun k => by
    cases k with
    | mk o a =>
      cases o with
      | none =>
        refine ⟨hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).fSeries π), 1,
          isRestricted_hasseT_carlitz_fSeries a.1 π, PowerSeries.isRestricted_one 1, one_ne_zero, ?_⟩
        rw [map_one, mul_one]; rfl
      | some i =>
        refine ⟨hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).fSeries (u i)), 1,
          isRestricted_hasseT_carlitz_fSeries a.1 (u i), PowerSeries.isRestricted_one 1, one_ne_zero, ?_⟩
        rw [map_one, mul_one]; rfl
  -- The `σ`-stable subfield `E = K(t)(Ψ) ⊆ FracR`.
  let E : Subfield (LaurentSeries K) := Subfield.closure (Set.range ι ∪ Set.range Ψ.coords)
  have hE_le : E ≤ FracR := Subfield.closure_le.mpr fun x hx =>
    hx.elim (fun ⟨r, hr⟩ => hr ▸ hι_mem r) (fun ⟨k, hk⟩ => hk ▸ hΨ_mem k)
  have hι_E : ∀ r : RatFunc K, ι r ∈ E := fun r =>
    Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
  have hΨ_E : ∀ k : Idx n N, Ψ.coords k ∈ E := fun k =>
    Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
  have hσ_E : ∀ x ∈ E, σ x ∈ E := by
    have hle : E ≤ E.comap σ.toRingHom := Subfield.closure_le.mpr (by
      intro y hy
      rcases hy with ⟨r, rfl⟩ | ⟨k, rfl⟩
      · change σ (ι r) ∈ E
        rw [laurentFrobEquiv_algebraMap_ratFunc]; exact hι_E _
      · change σ (Ψ.coords k) ∈ E
        have h1 := frob_PsiPt (Fq := Fq) (N := N) π h.per u
        rw [← MPtRF_map_eq] at h1
        have hcoord : σ (Ψ.coords k) = ((M.map ι).mul Ψ).coords k := by
          cases k with
          | mk o a =>
            cases o with
            | none =>
              have hα := congr_fun (congr_arg Pt.α h1) a
              exact (laurentFrobEquiv_apply (Fq := Fq) _).trans hα
            | some i =>
              have hβ := congr_fun (congr_fun (congr_arg Pt.β h1) i) a
              exact (laurentFrobEquiv_apply (Fq := Fq) _).trans hβ
        rw [hcoord]
        have htmul_E : ∀ (α β : Fin (N + 1) → LaurentSeries K) (a : Fin (N + 1)),
            (∀ b, α b ∈ E) → (∀ b, β b ∈ E) → tmul α β a ∈ E := fun α β a hα hβ =>
          E.sum_mem fun c _ => by split_ifs; exact E.mul_mem (hα c) (hβ _); exact E.zero_mem
        cases k with
        | mk o a =>
          cases o with
          | none => exact htmul_E _ _ a (fun b => hι_E _) (fun b => hΨ_E (none, b))
          | some i =>
            exact E.add_mem (hι_E _) (htmul_E _ _ a (fun b => hι_E _) (fun b => hΨ_E (some i, b))))
    exact fun x hx => hle hx
  have hσinv_E : ∀ x ∈ E, σ.symm x ∈ E := by
    have hle : E ≤ E.comap σ.symm.toRingHom := Subfield.closure_le.mpr (by
      intro y hy
      rcases hy with ⟨r, rfl⟩ | ⟨k, rfl⟩
      · change σ.symm (ι r) ∈ E
        have hrf : σ.symm (ι r) = ι ((ratFuncFrobEquiv Fq K).symm r) := by
          apply σ.injective
          rw [σ.apply_symm_apply, laurentFrobEquiv_algebraMap_ratFunc,
            (ratFuncFrobEquiv Fq K).apply_symm_apply]
        rw [hrf]; exact hι_E _
      · change σ.symm (Ψ.coords k) ∈ E
        let Minv_rf := M.map (ratFuncFrobEquiv Fq K).symm.toRingHom
        obtain ⟨Nrf, _, _, hNM⟩ := Pt.exists_inv Minv_rf (by
          change (ratFuncFrobEquiv Fq K).symm (M.α 0) ≠ 0
          intro h0
          exact MPtRF_alpha0_ne u ((ratFuncFrobEquiv Fq K).symm.injective (by rwa [map_zero])))
        have hΨ_inv : Ψ.map σ.symm.toRingHom = (Nrf.map ι).mul Ψ := by
          have hfrob := frob_PsiPt (Fq := Fq) (N := N) π h.per u
          rw [← MPtRF_map_eq] at hfrob
          have h1 : (Minv_rf.map ι).mul (Ψ.map σ.symm.toRingHom) = Ψ := by
            have hstep : σ.symm.toRingHom.comp ι = ι.comp (ratFuncFrobEquiv Fq K).symm.toRingHom :=
              RingHom.ext fun r => by
                apply σ.injective
                simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
                  σ.apply_symm_apply]
                exact ((laurentFrobEquiv_algebraMap_ratFunc (Fq := Fq)
                  ((ratFuncFrobEquiv Fq K).symm r)).trans
                    (by rw [(ratFuncFrobEquiv Fq K).apply_symm_apply])).symm
            have hmap_eq : ((M.map ι).mul Ψ).map σ.symm.toRingHom =
                (Minv_rf.map ι).mul (Ψ.map σ.symm.toRingHom) := by
              cases hM : M with | mk mα mβ =>
              cases hΨ : Ψ with | mk pα pβ =>
              simp only [Pt.map, Pt.mul, Minv_rf]
              congr 1
              · funext a; dsimp [tmul]; rw [map_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                split_ifs
                · rw [map_mul]; congr 1
                  rw [hM]; exact DFunLike.congr_fun hstep (mα c)
                · simp
              · funext i a; dsimp [tmul]; rw [map_add, map_sum]
                congr 1
                · rw [hM]; exact DFunLike.congr_fun hstep (mβ i a)
                · refine Finset.sum_congr rfl fun c _ => ?_
                  split_ifs
                  · rw [map_mul]; congr 1
                    rw [hM]; exact DFunLike.congr_fun hstep (mα c)
                  · simp
            rw [← hmap_eq, ← show Ψ.map σ.toRingHom = (M.map ι).mul Ψ from by
              rw [← hfrob]
              change (PsiPt (Fq := Fq) (N := N) π u).map σ.toRingHom = frobPt Fq (PsiPt (Fq := Fq) (N := N) π u)
              simp only [Pt.map, frobPt]
              congr 1 <;> funext <;> exact laurentFrobEquiv_apply (Fq := Fq) _]
            simp only [Pt.map]
            cases Ψ; simp [σ]
          have hNM_map : (Nrf.map ι).mul (Minv_rf.map ι) = Pt.one := by
            have hmap_mul : (Nrf.mul Minv_rf).map ι = (Nrf.map ι).mul (Minv_rf.map ι) := by
              cases Nrf with | mk a1 b1 =>
              cases Minv_rf with | mk a2 b2 =>
              simp only [Pt.map, Pt.mul]; congr 1
              · funext a; dsimp [tmul]; rw [map_sum]
                refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> simp [map_mul]
              · funext i a; dsimp [tmul]; rw [map_add, map_sum]; congr 1
                refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> simp [map_mul]
            rw [← hmap_mul, hNM]
            simp only [Pt.map, Pt.one]
            congr 1
            · funext a; split_ifs <;> simp
            · funext i a; simp
          calc Ψ.map σ.symm.toRingHom
              = Pt.one.mul (Ψ.map σ.symm.toRingHom) := (Pt.one_mul _).symm
            _ = ((Nrf.map ι).mul (Minv_rf.map ι)).mul (Ψ.map σ.symm.toRingHom) := by rw [hNM_map]
            _ = (Nrf.map ι).mul ((Minv_rf.map ι).mul (Ψ.map σ.symm.toRingHom)) := Pt.mul_assoc _ _ _
            _ = (Nrf.map ι).mul Ψ := by rw [h1]
        have hcoord : σ.symm (Ψ.coords k) = ((Nrf.map ι).mul Ψ).coords k := by
          cases k with
          | mk o a =>
            cases o with
            | none => exact congr_fun (congr_arg Pt.α hΨ_inv) a
            | some i => exact congr_fun (congr_fun (congr_arg Pt.β hΨ_inv) i) a
        rw [hcoord]
        have htmul_E : ∀ (α β : Fin (N + 1) → LaurentSeries K) (a : Fin (N + 1)),
            (∀ b, α b ∈ E) → (∀ b, β b ∈ E) → tmul α β a ∈ E := fun α β a hα hβ =>
          E.sum_mem fun c _ => by split_ifs; exact E.mul_mem (hα c) (hβ _); exact E.zero_mem
        cases k with
        | mk o a =>
          cases o with
          | none => exact htmul_E _ _ a (fun b => hι_E _) (fun b => hΨ_E (none, b))
          | some i =>
            exact E.add_mem (hι_E _) (htmul_E _ _ a (fun b => hι_E _) (fun b => hΨ_E (some i, b))))
    exact fun x hx => hle hx
  -- Restrict `σ` to an automorphism `σE : E ≃+* E`.
  let σE : E ≃+* E :=
    { toFun := fun x => ⟨σ x.1, hσ_E x.1 x.2⟩
      invFun := fun x => ⟨σ.symm x.1, hσinv_E x.1 x.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1)
      map_mul' := fun a b => Subtype.ext (σ.map_mul a.1 b.1)
      map_add' := fun a b => Subtype.ext (σ.map_add a.1 b.1) }
  -- Apply T2 (`ideal_eq_map_fixed`) to `JE = J.comap (map E.subtype)`.
  let JE : Ideal (MvPolynomial (Idx n N) E) := J.comap (MvPolynomial.map E.subtype)
  have hJE_stab : ∀ f ∈ JE, MvPolynomial.map (σE : E →+* E) f ∈ JE := fun f hf => by
    change MvPolynomial.map E.subtype (MvPolynomial.map (σE : E →+* E) f) ∈ J
    rw [MvPolynomial.map_map,
      show E.subtype.comp (σE : E →+* E) = σ.toRingHom.comp E.subtype from rfl,
      ← MvPolynomial.map_map]
    exact frob_mem_JIdeal h hf
  have hT2 := ideal_eq_map_fixed σE JE hJE_stab
  -- Show `J = JE.map (map E.subtype)` since `J` is generated by `E`-coefficient polynomials.
  have hJ_eq_JE : J = Ideal.map (MvPolynomial.map E.subtype) JE := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨Q, hQ, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨P, hP, rfl⟩
        let ιE : RatFunc K →+* E :=
          { toFun := fun r => ⟨ι r, hι_E r⟩
            map_one' := Subtype.ext ι.map_one
            map_mul' := fun a b => Subtype.ext (ι.map_mul a b)
            map_zero' := Subtype.ext ι.map_zero
            map_add' := fun a b => Subtype.ext (ι.map_add a b) }
        let ΨE : Pt n N E := ⟨fun a => ⟨Ψ.α a, hΨ_E (none, a)⟩, fun i a => ⟨Ψ.β i a, hΨ_E (some i, a)⟩⟩
        let fE : MvPolynomial (Idx n N) E := transl ΨE (MvPolynomial.map ιE P)
        have hlift : MvPolynomial.map E.subtype fE = transl Ψ (MvPolynomial.map ι P) := by
          rw [map_transl, MvPolynomial.map_map]
          congr 1
        have hfE_mem : fE ∈ JE := by
          change MvPolynomial.map E.subtype fE ∈ J
          rw [hlift]
          exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
        rw [show (transl (PsiPt (Fq := Fq) (N := N) π u)).toRingHom
            (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P) =
          transl Ψ (MvPolynomial.map ι P) from rfl, ← hlift]
        exact Ideal.mem_map_of_mem _ hfE_mem
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
      · intro r x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
    · exact Ideal.map_le_iff_le_comap.mpr le_rfl
  -- Combine `hJ_eq_JE`, `hT2`, and `E^σ = constRat.range` (D1b).
  apply le_antisymm
  · rw [show JIdeal (Fq := Fq) (N := N) π u = J from rfl, hJ_eq_JE, hT2, Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro f hf
    let Kfix : Subfield E :=
      { carrier := {x | σE x = x}
        mul_mem' := fun {a b} ha hb => by change σE (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := by change σE 1 = 1; exact map_one σE
        add_mem' := fun {a b} ha hb => by change σE (a + b) = a + b; rw [map_add, ha, hb]
        zero_mem' := by change σE 0 = 0; exact map_zero σE
        neg_mem' := fun {a} ha => by change σE (-a) = -a; rw [map_neg, ha]
        inv_mem' := fun {a} ha => by change σE a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
    have hKfix_in_const : ∀ x : Kfix, (x.1.1 : LaurentSeries K) ∈ (constRat (Fq := Fq) (K := K)).range :=
      fun x => mem_range_constRat_of_fixed (congr_arg Subtype.val x.2) (hE_le x.1.2)
    let liftC : Kfix →+* RatFunc Fq :=
      { toFun := fun x => (hKfix_in_const x).choose
        map_one' := by
          apply RingHom.injective (constRat (Fq := Fq) (K := K))
          exact (hKfix_in_const 1).choose_spec.trans (map_one _).symm
        map_zero' := by
          apply RingHom.injective (constRat (Fq := Fq) (K := K))
          exact (hKfix_in_const 0).choose_spec.trans (map_zero _).symm
        map_add' := fun a b => by
          apply RingHom.injective (constRat (Fq := Fq) (K := K))
          rw [map_add, (hKfix_in_const a).choose_spec, (hKfix_in_const b).choose_spec,
            (hKfix_in_const (a + b)).choose_spec]; rfl
        map_mul' := fun a b => by
          apply RingHom.injective (constRat (Fq := Fq) (K := K))
          rw [map_mul, (hKfix_in_const a).choose_spec, (hKfix_in_const b).choose_spec,
            (hKfix_in_const (a * b)).choose_spec]; rfl }
    have hcomp_eq : (constRat (Fq := Fq) (K := K)).comp liftC = E.subtype.comp Kfix.subtype :=
      RingHom.ext fun x => (hKfix_in_const x).choose_spec
    change MvPolynomial.map E.subtype (MvPolynomial.map Kfix.subtype f) ∈
      Ideal.map (MvPolynomial.map (constRat (Fq := Fq) (K := K))) (GIdeal (Fq := Fq) (N := N) π u)
    rw [MvPolynomial.map_map, ← hcomp_eq, ← MvPolynomial.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    change MvPolynomial.map (constRat (Fq := Fq) (K := K)) (MvPolynomial.map liftC f) ∈ J
    rw [MvPolynomial.map_map, hcomp_eq, ← MvPolynomial.map_map]
    exact hf
  · exact Ideal.map_le_iff_le_comap.mpr le_rfl

/-- Helper: `tmul` at index `0` is pointwise multiplication. -/
private lemma tmul_zero_idx {R : Type*} [CommRing R] (α β : Fin (N + 1) → R) :
    tmul α β 0 = α 0 * β 0 := by
  unfold tmul
  rw [Finset.sum_eq_single 0]
  · simp
  · intro c _ hc
    have h0 : c.1 ≠ 0 := fun h => hc (Fin.ext h)
    have : ¬ c.1 ≤ 0 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-! ### Helpers for DT3b–DT3d (`lem:torsor`) -/

/-- The natural embedding `𝔽_q(t) →+* K(t)` used inside `constRat`. -/
private noncomputable def constRatBase : RatFunc Fq →+* RatFunc K :=
  RatFunc.mapRingHom ((Polynomial.mapRingHom ((algebraMap (RatFunc Fq) K).comp
    (algebraMap Fq (RatFunc Fq))))) (by
      intro x hx
      exact mem_nonZeroDivisors_of_ne_zero ((Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr
        (nonZeroDivisors.ne_zero hx)))

omit [Fintype Fq] [CinfField Fq K] in
private lemma constRat_eq_comp :
    constRat (Fq := Fq) (K := K) =
      (algebraMap (RatFunc K) (LaurentSeries K)).comp (constRatBase (Fq := Fq) (K := K)) := rfl

omit [Fintype Fq] [CinfField Fq K] in
private lemma constLam_eq_comp :
    constLam (Fq := Fq) (K := K) =
      (ratLam (K := K)).comp (constRatBase (Fq := Fq) (K := K)) := rfl

/-- `eval` commutes with `Pt.map` and `transl`. -/
lemma eval_map_transl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : Pt n N R) (P : MvPolynomial (Idx n N) R) :
    eval (y.map f).coords (MvPolynomial.map f (transl x P)) =
      eval ((x.mul y).map f).coords (MvPolynomial.map f P) := by
  let lhs : MvPolynomial (Idx n N) R →+* S :=
    (MvPolynomial.eval (y.map f).coords).comp ((MvPolynomial.map f).comp (transl x).toRingHom)
  let rhs : MvPolynomial (Idx n N) R →+* S :=
    (MvPolynomial.eval ((x.mul y).map f).coords).comp (MvPolynomial.map f)
  change lhs P = rhs P
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [lhs, rhs, transl]
    · intro idx
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        transl, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
      let Y : Pt n N (MvPolynomial (Idx n N) R) :=
        ⟨fun a => MvPolynomial.X (none, a), fun i a => MvPolynomial.X (some i, a)⟩
      let ev : MvPolynomial (Idx n N) R →+* S :=
        (MvPolynomial.eval (y.map f).coords).comp (MvPolynomial.map f)
      have hcoord : ∀ (z : Pt n N (MvPolynomial (Idx n N) R)) (k : Idx n N),
          ev (z.coords k) = (z.map ev).coords k := by
        intro z k; cases k with | mk o a => cases o <;> rfl
      change ev (((x.map (MvPolynomial.C (σ := Idx n N))).mul Y).coords idx) =
        ((x.mul y).map f).coords idx
      rw [hcoord, Pt.map_mul ev]
      have hx : (x.map (MvPolynomial.C (σ := Idx n N))).map ev = x.map f := by
        ext i a <;> simp [ev, Pt.map]
      have hY : Y.map ev = y.map f := by
        ext i a <;> simp [ev, Pt.map, Y, Pt.coords]
      rw [hx, hY, ← Pt.map_mul f]
  exact DFunLike.congr_fun hhom P

/-- Variant of `eval_map_transl` when `y` lives in an extension `S` of `R`. -/
private lemma eval_transl_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Pt n N R) (y : Pt n N S) (P : MvPolynomial (Idx n N) R) :
    eval y.coords (MvPolynomial.map f (transl x P)) =
      eval ((x.map f).mul y).coords (MvPolynomial.map f P) := by
  let lhs : MvPolynomial (Idx n N) R →+* S :=
    (MvPolynomial.eval y.coords).comp ((MvPolynomial.map f).comp (transl x).toRingHom)
  let rhs : MvPolynomial (Idx n N) R →+* S :=
    (MvPolynomial.eval ((x.map f).mul y).coords).comp (MvPolynomial.map f)
  change lhs P = rhs P
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [lhs, rhs, transl]
    · intro idx
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        transl, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
      let Y : Pt n N (MvPolynomial (Idx n N) R) :=
        ⟨fun a => MvPolynomial.X (none, a), fun i a => MvPolynomial.X (some i, a)⟩
      let ev : MvPolynomial (Idx n N) R →+* S :=
        (MvPolynomial.eval y.coords).comp (MvPolynomial.map f)
      have hcoord : ∀ (z : Pt n N (MvPolynomial (Idx n N) R)) (k : Idx n N),
          ev (z.coords k) = (z.map ev).coords k := by
        intro z k; cases k with | mk o a => cases o <;> rfl
      change ev (((x.map (MvPolynomial.C (σ := Idx n N))).mul Y).coords idx) =
        ((x.map f).mul y).coords idx
      rw [hcoord, Pt.map_mul ev]
      have hx : (x.map (MvPolynomial.C (σ := Idx n N))).map ev = x.map f := by
        ext i a <;> simp [ev, Pt.map]
      have hY : Y.map ev = y := by
        ext i a <;> simp [ev, Pt.map, Y, Pt.coords]
      rw [hx, hY]
  exact DFunLike.congr_fun hhom P

/-- `PsiPt.α 0 ≠ 0` when `π ≠ 0` (from D3b `eq_zero_of_fSeries_rat`). -/
private lemma PsiPt_alpha0_ne_zero {π : K} (hπ : π ≠ 0) (u : Fin n → K) :
    (PsiPt (Fq := Fq) (N := N) π u).α 0 ≠ 0 := by
  intro h0
  apply hπ
  have hf0 : (carlitzData (Fq := Fq) (K := K)).fSeries π = 0 := by
    have hht : hasseT 0 ((carlitzData (Fq := Fq) (K := K)).fSeries π) =
        (carlitzData (Fq := Fq) (K := K)).fSeries π := by
      ext b; simp [hasseT, Nat.choose_zero_right]
    have h1 : HahnSeries.ofPowerSeries ℤ K ((carlitzData (Fq := Fq) (K := K)).fSeries π) =
        HahnSeries.ofPowerSeries ℤ K 0 := by
      dsimp [PsiPt] at h0
      rw [hht] at h0
      simpa using h0
    exact HahnSeries.ofPowerSeries_injective h1
  exact eq_zero_of_fSeries_rat (Fq := Fq) (K := K) π 0 1 one_ne_zero (by simp [hf0])

private lemma PsiLam_alpha0_ne_zero {π : K} (hπ : π ≠ 0) (u : Fin n → K) :
    (PsiLam (Fq := Fq) (N := N) π u).α 0 ≠ 0 := by
  intro h0
  apply PsiPt_alpha0_ne_zero (Fq := Fq) hπ u
  have hinj : Function.Injective (algebraMap (LaurentSeries K) (Lam K)) := RingHom.injective _
  exact hinj (by simpa [PsiLam, Pt.map] using h0)

/-- Truncated powers of a vector `α : Fin (N + 1) → R`. -/
def truncPow {R : Type*} [CommRing R] (α : Fin (N + 1) → R) : ℕ → Fin (N + 1) → R
  | 0 => fun a => if a.1 = 0 then 1 else 0
  | k + 1 => tmul α (truncPow α k)

private lemma truncPow_zero_of_lt {R : Type*} [CommRing R] (v : Fin (N + 1) → R)
    (hv0 : v 0 = 0) : ∀ (k : ℕ) (a : Fin (N + 1)), a.1 < k → truncPow v k a = 0 := by
  intro k
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha
    unfold truncPow tmul
    apply Finset.sum_eq_zero
    intro c _
    split_ifs with hca
    · by_cases hc0 : c = 0
      · subst hc0; simp [hv0]
      · have hpos : 0 < c.1 := Nat.pos_of_ne_zero (fun h => hc0 (Fin.ext h))
        have hlt : (⟨a.1 - c.1, by have := a.2; omega⟩ : Fin (N + 1)).1 < k := by
          dsimp; omega
        have := ih ⟨a.1 - c.1, by have := a.2; omega⟩ hlt
        simp [this]
    · rfl

private lemma truncPow_eq_zero_of_gt {R : Type*} [CommRing R] (v : Fin (N + 1) → R)
    (hv0 : v 0 = 0) : truncPow v (N + 1) = 0 := by
  funext a
  exact truncPow_zero_of_lt v hv0 (N + 1) a a.2

/-- Polynomial numerator of `α⁻¹`: `tmul α (invNumα α) = (α 0)^(N+1) • 1`. -/
def invNumα {R : Type*} [CommRing R] (α : Fin (N + 1) → R) : Fin (N + 1) → R :=
  let v : Fin (N + 1) → R := fun a => if a.1 = 0 then 0 else α a
  fun a => ∑ k : Fin (N + 1), (-1 : R) ^ k.1 * (α 0) ^ (N - k.1) * truncPow v k.1 a

private lemma tmul_invNumα {R : Type*} [CommRing R] (α : Fin (N + 1) → R) :
    tmul α (invNumα α) = fun a => if a.1 = 0 then (α 0) ^ (N + 1) else 0 := by
  let v : Fin (N + 1) → R := fun a => if a.1 = 0 then 0 else α a
  have hv0 : v 0 = 0 := by simp [v]
  have hlin_sum : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → Fin (N + 1) → R) (a : Fin (N + 1)),
      tmul α (fun b => ∑ k ∈ s, f k b) a = ∑ k ∈ s, tmul α (f k) a := by
    intro s f a
    unfold tmul
    have hite : ∀ c : Fin (N + 1),
        (if c.1 ≤ a.1 then α c * ∑ k ∈ s, f k ⟨a.1 - c.1, by have := a.2; omega⟩ else 0) =
        ∑ k ∈ s, if c.1 ≤ a.1 then α c * f k ⟨a.1 - c.1, by have := a.2; omega⟩ else 0 := by
      intro c; split_ifs <;> simp [Finset.mul_sum]
    simp_rw [hite]
    exact Finset.sum_comm
  funext a
  change tmul α (fun b => ∑ k : Fin (N + 1), (-1 : R) ^ k.1 * (α 0) ^ (N - k.1) * truncPow v k.1 b) a = _
  rw [hlin_sum]
  have hterm : ∀ k : Fin (N + 1),
      tmul α (fun b => (-1 : R) ^ k.1 * (α 0) ^ (N - k.1) * truncPow v k.1 b) a =
      (-1 : R) ^ k.1 * (α 0) ^ (N + 1 - k.1) * truncPow v k.1 a -
      (-1 : R) ^ (k.1 + 1) * (α 0) ^ (N - k.1) * truncPow v (k.1 + 1) a := by
    intro k
    have hsmul : ∀ (c : R) (w : Fin (N + 1) → R),
        tmul α (fun b => c * w b) a = c * tmul α w a := by
      intro c w; unfold tmul; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsmul]
    have hsplit : tmul α (truncPow v k.1) a = α 0 * truncPow v k.1 a + truncPow v (k.1 + 1) a := by
      change tmul α (truncPow v k.1) a = α 0 * truncPow v k.1 a + tmul v (truncPow v k.1) a
      unfold tmul
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (N + 1)))]
      rw [← Finset.add_sum_erase Finset.univ (fun c => if c.1 ≤ a.1 then v c * truncPow v k.1 ⟨a.1 - c.1, by have := a.2; omega⟩ else 0) (Finset.mem_univ (0 : Fin (N + 1)))]
      have h0l : (if (0 : Fin (N + 1)).1 ≤ a.1 then α 0 * truncPow v k.1 ⟨a.1 - (0 : Fin (N + 1)).1, by have := a.2; omega⟩ else 0) = α 0 * truncPow v k.1 a := by simp
      have h0r : (if (0 : Fin (N + 1)).1 ≤ a.1 then v 0 * truncPow v k.1 ⟨a.1 - (0 : Fin (N + 1)).1, by have := a.2; omega⟩ else 0) = 0 := by simp [hv0]
      rw [h0l, h0r, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc0 : c.1 ≠ 0 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
      have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
      have : α c = v c := by simp [v, hc_ne]
      rw [this]
    rw [hsplit]
    have hexp : N + 1 - k.1 = (N - k.1) + 1 := by have := k.2; omega
    rw [hexp, pow_succ, pow_succ]
    ring
  simp_rw [hterm]
  let g : ℕ → R := fun m => (-1 : R) ^ m * (α 0) ^ (N + 1 - m) * truncPow v m a
  have htel : ∑ k : Fin (N + 1), (g k.1 - g (k.1 + 1)) = g 0 - g (N + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => g m - g (m + 1))]
    exact Finset.sum_range_sub' g (N + 1)
  have hmatch : ∀ k : Fin (N + 1),
      (-1 : R) ^ k.1 * (α 0) ^ (N + 1 - k.1) * truncPow v k.1 a -
      (-1 : R) ^ (k.1 + 1) * (α 0) ^ (N - k.1) * truncPow v (k.1 + 1) a =
      g k.1 - g (k.1 + 1) := by
    intro k
    dsimp [g]
    have : N + 1 - (k.1 + 1) = N - k.1 := by omega
    rw [this]
  simp_rw [hmatch, htel]
  have hgN : g (N + 1) = 0 := by
    dsimp [g]
    rw [truncPow_eq_zero_of_gt v hv0]
    simp
  rw [hgN, sub_zero]
  simp [g, truncPow]

/-- Polynomial numerator of `y⁻¹`: satisfies `y.mul (invNum y) = (y.α 0)^(N+1) • Pt.one`. -/
def invNum {R : Type*} [CommRing R] (y : Pt n N R) : Pt n N R :=
  ⟨invNumα y.α, fun i a => -tmul (invNumα y.α) (y.β i) a⟩

private lemma map_truncPow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (α : Fin (N + 1) → R) : ∀ (k : ℕ) (a : Fin (N + 1)),
    f (truncPow α k a) = truncPow (fun c => f (α c)) k a := by
  intro k
  induction k with
  | zero => intro a; dsimp [truncPow]; split_ifs <;> simp
  | succ k ih =>
    intro a
    dsimp [truncPow]
    rw [map_tmul f]
    congr 1; funext c; exact ih c

private lemma map_invNum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (y : Pt n N R) :
    (invNum y).map f = invNum (y.map f) := by
  have hα : ∀ a, f (invNumα y.α a) = invNumα (y.map f).α a := by
    intro a
    unfold invNumα
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_neg, map_one, Pt.map]
    rw [map_truncPow f]
    congr 2; funext c; split_ifs <;> simp
  ext i a
  · exact hα i
  · dsimp [invNum, Pt.map]
    rw [map_neg, map_tmul f]
    congr 1; congr 1; funext c; exact hα c

private lemma invNum_eq_smul_inv {R : Type*} [Field R] (y yi : Pt n N R)
    (hyi : y.mul yi = Pt.one) :
    invNum y = ⟨fun a => (y.α 0) ^ (N + 1) * yi.α a, fun i a => (y.α 0) ^ (N + 1) * yi.β i a⟩ := by
  have hα_mul : tmul (invNumα y.α) y.α = fun a => if a.1 = 0 then (y.α 0) ^ (N + 1) else 0 := by
    rw [tmul_comm, tmul_invNumα]
  have hsmul_tmul : ∀ (c : R) (α β : Fin (N + 1) → R) (a : Fin (N + 1)),
      tmul (fun b => if b.1 = 0 then c else 0) β a = c * β a := by
    intro c α β a; unfold tmul
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      split_ifs <;> simp [hk0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hα : ∀ a, invNumα y.α a = (y.α 0) ^ (N + 1) * yi.α a := by
    intro a
    have h1 := congr_fun (tmul_assoc (invNumα y.α) y.α yi.α) a
    have h2 : tmul y.α yi.α = fun c => if c.1 = 0 then 1 else 0 := congr_arg Pt.α hyi
    rw [h2, tmul_one, hα_mul, hsmul_tmul _ y.α] at h1
    exact h1.symm
  ext i a
  · exact hα i
  · dsimp [invNum]
    have hβ : ∀ b, y.β i b + tmul y.α (yi.β i) b = 0 := fun b =>
      congr_fun (congr_fun (congr_arg Pt.β hyi) i) b
    have hneg : ∀ b, -y.β i b = tmul y.α (yi.β i) b := fun b =>
      eq_of_sub_eq_zero (by have := hβ b; linear_combination -this)
    have h1 : -tmul (invNumα y.α) (y.β i) a = tmul (invNumα y.α) (fun b => -y.β i b) a := by
      unfold tmul; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    rw [h1]
    have h2 : (fun b => -y.β i b) = tmul y.α (yi.β i) := funext hneg
    rw [h2, ← tmul_assoc, hα_mul, hsmul_tmul _ y.α]

/-- Homogenized `P(y₁⁻¹ · y₂)` clearing `(y₁.α 0)^((N+1)*P.totalDegree)`, with `Y₂` as the
outer polynomial variable and `Y₁` as the inner polynomial variable. -/
noncomputable def invMulPoly {R : Type*} [CommRing R] (P : MvPolynomial (Idx n N) R) :
    MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R) :=
  let Y₁ : Pt n N (MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R)) :=
    ⟨fun a => C (X (none, a)), fun i a => C (X (some i, a))⟩
  let Y₂ : Pt n N (MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R)) :=
    ⟨fun a => X (none, a), fun i a => X (some i, a)⟩
  let Z : Pt n N (MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R)) := (invNum Y₁).mul Y₂
  let d : ℕ := P.totalDegree
  let s : MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R) := C (X (none, 0))
  P.support.sum fun m =>
    C (C (P.coeff m)) * s ^ ((N + 1) * (d - m.sum fun _ k => k)) *
      m.prod fun idx k => Z.coords idx ^ k

/-- Evaluating `invMulPoly P` at `Y₁ = y₁, Y₂ = y₂` (over any field with `y₁.mul y₁i = 1`). -/
private lemma eval_invMulPoly {R S : Type*} [CommRing R] [Field S] (f : R →+* S)
    (y₁ y₁i y₂ : Pt n N S) (hy₁i : y₁.mul y₁i = Pt.one) (P : MvPolynomial (Idx n N) R) :
    MvPolynomial.eval y₂.coords
      (MvPolynomial.map (MvPolynomial.eval y₁.coords |>.comp (MvPolynomial.map f)) (invMulPoly P)) =
      (y₁.α 0) ^ ((N + 1) * P.totalDegree) *
        MvPolynomial.eval (y₁i.mul y₂).coords (MvPolynomial.map f P) := by
  let ev₁ : MvPolynomial (Idx n N) R →+* S := (MvPolynomial.eval y₁.coords).comp (MvPolynomial.map f)
  let ev : MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R) →+* S :=
    (MvPolynomial.eval y₂.coords).comp (MvPolynomial.map ev₁)
  change ev (invMulPoly P) = _
  unfold invMulPoly
  rw [map_sum]
  have hev_C : ∀ r : R, ev (C (C r)) = f r := fun r => by simp [ev, ev₁]
  have hev_s : ev (C (X (none, 0))) = y₁.α 0 := by simp [ev, ev₁, Pt.coords]
  let Y₁ : Pt n N (MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R)) :=
    ⟨fun a => C (X (none, a)), fun i a => C (X (some i, a))⟩
  let Y₂ : Pt n N (MvPolynomial (Idx n N) (MvPolynomial (Idx n N) R)) :=
    ⟨fun a => X (none, a), fun i a => X (some i, a)⟩
  have hY₁ : Y₁.map ev = y₁ := by ext i a <;> simp [ev, ev₁, Y₁, Pt.map, Pt.coords]
  have hY₂ : Y₂.map ev = y₂ := by ext i a <;> simp [ev, ev₁, Y₂, Pt.map, Pt.coords]
  have hZ : (((invNum Y₁).mul Y₂).map ev) =
      ⟨fun a => (y₁.α 0) ^ (N + 1) * (y₁i.mul y₂).α a,
       fun i a => (y₁.α 0) ^ (N + 1) * (y₁i.mul y₂).β i a⟩ := by
    rw [Pt.map_mul ev, map_invNum ev, hY₁, hY₂, invNum_eq_smul_inv y₁ y₁i hy₁i]
    ext i a
    · dsimp [Pt.mul]; unfold tmul; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    · dsimp [Pt.mul]; unfold tmul; rw [mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  have hZ_coord : ∀ idx : Idx n N,
      ev (((invNum Y₁).mul Y₂).coords idx) = (y₁.α 0) ^ (N + 1) * (y₁i.mul y₂).coords idx := by
    intro idx
    have h1 : ev (((invNum Y₁).mul Y₂).coords idx) = (((invNum Y₁).mul Y₂).map ev).coords idx := by
      cases idx with | mk o a => cases o <;> rfl
    rw [h1, hZ]
    cases idx with | mk o a => cases o <;> rfl
  have hrhs : MvPolynomial.eval (y₁i.mul y₂).coords (MvPolynomial.map f P) =
      P.support.sum fun m => f (P.coeff m) * m.prod fun idx k => (y₁i.mul y₂).coords idx ^ k := by
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [map_mul, map_pow, hev_C, hev_s]
  have hprod_eq : ev (m.prod fun idx k => ((invNum Y₁).mul Y₂).coords idx ^ k) =
      ((y₁.α 0) ^ (N + 1)) ^ (m.sum fun _ k => k) * m.prod fun idx k => (y₁i.mul y₂).coords idx ^ k := by
    rw [Finsupp.prod, map_prod]
    simp_rw [map_pow, hZ_coord, mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_eq, ← pow_mul]
  have hdeg : (m.sum fun _ k => k) ≤ P.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hm
  have hexp : (N + 1) * (P.totalDegree - m.sum fun _ k => k) + (N + 1) * (m.sum fun _ k => k) =
      (N + 1) * P.totalDegree := by
    rw [← mul_add, Nat.sub_add_cancel hdeg]
  calc f (P.coeff m) * (y₁.α 0) ^ ((N + 1) * (P.totalDegree - m.sum fun _ k => k)) *
        ((y₁.α 0) ^ ((N + 1) * (m.sum fun _ k => k)) * m.prod fun idx k => (y₁i.mul y₂).coords idx ^ k)
      = (y₁.α 0) ^ ((N + 1) * (P.totalDegree - m.sum fun _ k => k) + (N + 1) * (m.sum fun _ k => k)) *
          (f (P.coeff m) * m.prod fun idx k => (y₁i.mul y₂).coords idx ^ k) := by rw [pow_add]; ring
    _ = (y₁.α 0) ^ ((N + 1) * P.totalDegree) *
          (f (P.coeff m) * m.prod fun idx k => (y₁i.mul y₂).coords idx ^ k) := by rw [hexp]

/-- Helper: if `p - ∑ c_k q_k ∈ I` and `x` kills `I`, then `p(x) = ∑ f(c_k) q_k(x)`. -/
private lemma eval_eq_sum_of_mem {B L : Type*} [CommRing B] [CommRing L] (f : B →+* L)
    (I : Ideal (MvPolynomial (Idx n N) B)) (x : Idx n N → L)
    (hx : ∀ P ∈ I, MvPolynomial.eval x (MvPolynomial.map f P) = 0)
    (p : MvPolynomial (Idx n N) B) {κ : Type*} (U : Finset κ) (c : κ → B)
    (q : κ → MvPolynomial (Idx n N) B) (hmem : p - U.sum (fun k => C (c k) * q k) ∈ I) :
    MvPolynomial.eval x (MvPolynomial.map f p) =
      U.sum fun k => f (c k) * MvPolynomial.eval x (MvPolynomial.map f (q k)) := by
  have hev0 := hx _ hmem
  rw [map_sub, map_sub, map_sum, map_sum] at hev0
  have hev_sum : (U.sum fun k => MvPolynomial.eval x (MvPolynomial.map f (C (c k) * q k))) =
      U.sum fun k => f (c k) * MvPolynomial.eval x (MvPolynomial.map f (q k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C]
  rw [hev_sum] at hev0
  exact eq_of_sub_eq_zero hev0

/-- Helper: if for every `k : κ` the `k`-th basis slice of `F` lies in `I` and `x₁, x₂` kill `I`,
then evaluating `F` at `(x₁, x₂)` gives `0`. -/
private lemma eval_double_eq_zero_of_basis {B L : Type*} [Field B] [CommRing L] (f : B →+* L)
    (I : Ideal (MvPolynomial (Idx n N) B)) (x₁ x₂ : Idx n N → L)
    (hx₁ : ∀ P ∈ I, MvPolynomial.eval x₁ (MvPolynomial.map f P) = 0)
    (hx₂ : ∀ P ∈ I, MvPolynomial.eval x₂ (MvPolynomial.map f P) = 0)
    {κ : Type*} (b : Module.Basis κ B (MvPolynomial (Idx n N) B ⧸ I))
    (F : MvPolynomial (Idx n N) (MvPolynomial (Idx n N) B))
    (hslice : ∀ k : κ, (F.support.sum fun m =>
      C ((b.repr (Ideal.Quotient.mkₐ B I (MvPolynomial.monomial m 1))) k) * F.coeff m) ∈ I) :
    MvPolynomial.eval x₂ (MvPolynomial.map ((MvPolynomial.eval x₁).comp (MvPolynomial.map f)) F) = 0 := by
  classical
  let πq := Ideal.Quotient.mkₐ B I
  let ℓ : κ → MvPolynomial (Idx n N) B → B := fun k r => (b.repr (πq r)) k
  let U := F.support.biUnion fun m => (b.repr (πq (MvPolynomial.monomial m 1))).support
  let blift : κ → MvPolynomial (Idx n N) B := fun k => Quotient.out (b k)
  have hmono_eq : ∀ m ∈ F.support,
      MvPolynomial.eval x₂ (MvPolynomial.map f (MvPolynomial.monomial m 1)) =
      U.sum fun k => f (ℓ k (MvPolynomial.monomial m 1)) * MvPolynomial.eval x₂ (MvPolynomial.map f (blift k)) := by
    intro m hm
    have hsub : (b.repr (πq (MvPolynomial.monomial m 1))).support ⊆ U :=
      Finset.subset_biUnion_of_mem (fun m' => (b.repr (πq (MvPolynomial.monomial m' 1))).support) hm
    have hdiff_mem : MvPolynomial.monomial m 1 -
        U.sum (fun k => C (ℓ k (MvPolynomial.monomial m 1)) * blift k) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change πq (MvPolynomial.monomial m 1 - U.sum fun k => C (ℓ k (MvPolynomial.monomial m 1)) * blift k) = 0
      rw [map_sub, map_sum]
      have hrepr : πq (MvPolynomial.monomial m 1) =
          U.sum fun k => (ℓ k (MvPolynomial.monomial m 1)) • b k := by
        have h1 : (b.repr (πq (MvPolynomial.monomial m 1))).support.sum
            (fun k => (b.repr (πq (MvPolynomial.monomial m 1)) k) • b k) =
            πq (MvPolynomial.monomial m 1) := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr (πq (MvPolynomial.monomial m 1))
        rw [← h1]
        exact Finset.sum_subset hsub (fun k _ hk => by
          have h0 : b.repr (πq (MvPolynomial.monomial m 1)) k = 0 := Finsupp.notMem_support_iff.mp hk
          change b.repr (πq (MvPolynomial.monomial m 1)) k • b k = 0
          rw [h0, zero_smul])
      rw [hrepr, sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmk : πq (C (ℓ k (MvPolynomial.monomial m 1)) * blift k) =
          ℓ k (MvPolynomial.monomial m 1) • πq (blift k) := by
        rw [← MvPolynomial.smul_eq_C_mul]
        exact map_smul πq (ℓ k (MvPolynomial.monomial m 1)) (blift k)
      rw [hmk]
      exact congr_arg (ℓ k (MvPolynomial.monomial m 1) • ·) (Quotient.out_eq (b k)).symm
    exact eval_eq_sum_of_mem f I x₂ hx₂
      (MvPolynomial.monomial m 1) U (fun k => ℓ k (MvPolynomial.monomial m 1)) blift hdiff_mem
  conv_lhs =>
    arg 2; arg 2; rw [MvPolynomial.as_sum F]
  rw [map_sum, map_sum]
  have hrewrite : F.support.sum (fun m => MvPolynomial.eval x₂
      (MvPolynomial.map ((MvPolynomial.eval x₁).comp (MvPolynomial.map f))
        (MvPolynomial.monomial m (F.coeff m)))) =
      F.support.sum (fun m => MvPolynomial.eval x₁ (MvPolynomial.map f (F.coeff m)) *
        U.sum fun k => f (ℓ k (MvPolynomial.monomial m 1)) *
          MvPolynomial.eval x₂ (MvPolynomial.map f (blift k))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval_C]
    rw [show MvPolynomial.eval x₂ (m.prod fun idx k => X idx ^ k) =
          MvPolynomial.eval x₂ (MvPolynomial.map f (MvPolynomial.monomial m 1)) by
        rw [MvPolynomial.map_monomial, map_one, MvPolynomial.monomial_eq, map_one, one_mul]]
    rw [hmono_eq m hm]
    rfl
  rw [hrewrite]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have hfactor : F.support.sum (fun m =>
      MvPolynomial.eval x₁ (MvPolynomial.map f (F.coeff m)) *
        (f (ℓ k (MvPolynomial.monomial m 1)) * MvPolynomial.eval x₂ (MvPolynomial.map f (blift k)))) =
      MvPolynomial.eval x₁ (MvPolynomial.map f
        (F.support.sum fun m => C (ℓ k (MvPolynomial.monomial m 1)) * F.coeff m)) *
        MvPolynomial.eval x₂ (MvPolynomial.map f (blift k)) := by
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_mul, MvPolynomial.map_C, MvPolynomial.eval_C]
    ring
  rw [hfactor, hx₁ _ (hslice k), zero_mul]

/-- Key lemma of `lem:torsor`: if `P ∈ GIdeal` and `x₁, x₂ ∈ XSet`, then `P(x₁⁻¹ x₂) = 0`.
Uses a `K(t)`-basis of `K(t)[Y]/𝔓` to push vanishing from `(Ψ, x₂)` to `(x₁, x₂)`. -/
private lemma eval_invMul_eq_zero_of_XSet {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u)
    {P : MvPolynomial (Idx n N) (RatFunc Fq)} (hP : P ∈ GIdeal (Fq := Fq) (N := N) π u)
    {x₁ x₂ : Pt n N (Lam K)} (hx₁ : x₁ ∈ XSet (Fq := Fq) (N := N) π u)
    (hx₂ : x₂ ∈ XSet (Fq := Fq) (N := N) π u)
    {x₁i : Pt n N (Lam K)} (hx₁i : x₁.mul x₁i = Pt.one) :
    MvPolynomial.eval (x₁i.mul x₂).coords (MvPolynomial.map (constLam (Fq := Fq) (K := K)) P) = 0 := by
  classical
  let B := RatFunc K
  let E := LaurentSeries K
  let alg : B →+* E := algebraMap B E
  let 𝔓 : Ideal (MvPolynomial (Idx n N) B) := PIdeal (Fq := Fq) (N := N) π u
  let Q := MvPolynomial (Idx n N) B ⧸ 𝔓
  let πq : MvPolynomial (Idx n N) B →ₐ[B] Q := Ideal.Quotient.mkₐ B 𝔓
  have hex_b : ∃ (κ : Type _), Nonempty (Module.Basis κ B Q) :=
    ⟨_, ⟨Module.Basis.ofVectorSpace B Q⟩⟩
  obtain ⟨κ, ⟨b⟩⟩ := hex_b
  let P_B : MvPolynomial (Idx n N) B := MvPolynomial.map (constRatBase (Fq := Fq) (K := K)) P
  let F : MvPolynomial (Idx n N) (MvPolynomial (Idx n N) B) := invMulPoly P_B
  -- Step 1: Evaluating `F` at `Y₁ = Ψ` gives a polynomial in `𝔓 · E[Y₂]`.
  let evΨ : MvPolynomial (Idx n N) B →+* E :=
    (MvPolynomial.eval (PsiPt (Fq := Fq) (N := N) π u).coords).comp (MvPolynomial.map alg)
  have hFΨ_mem : MvPolynomial.map evΨ F ∈ Ideal.map (MvPolynomial.map alg) 𝔓 := by
    let Ψ := PsiPt (Fq := Fq) (N := N) π u
    obtain ⟨Ψi, _, hΨi, hΨi'⟩ := Pt.exists_inv Ψ (PsiPt_alpha0_ne_zero (Fq := Fq) h.ne u)
    have hP_J : MvPolynomial.map (constRat (Fq := Fq) (K := K)) P ∈ JIdeal (Fq := Fq) (N := N) π u := hP
    have hpull : transl Ψi (MvPolynomial.map (constRat (Fq := Fq) (K := K)) P) ∈
        Ideal.map (MvPolynomial.map alg) 𝔓 := by
      have hsurj : Function.Surjective (transl Ψ).toRingHom := by
        intro R
        refine ⟨transl Ψi R, ?_⟩
        change transl Ψ (transl Ψi R) = R
        rw [← transl_mul, hΨi', transl_one]
      have hmem := (Ideal.mem_map_iff_of_surjective (transl Ψ).toRingHom hsurj).mp hP_J
      rcases hmem with ⟨R, hR, hReq⟩
      have : transl Ψi (MvPolynomial.map (constRat (Fq := Fq) (K := K)) P) = R := by
        rw [← hReq]
        change transl Ψi (transl Ψ R) = R
        rw [← transl_mul, hΨi, transl_one]
      rw [this]
      exact hR
    have heq_FΨ : MvPolynomial.map evΨ F =
        MvPolynomial.C (Ψ.α 0 ^ ((N + 1) * P_B.totalDegree)) *
          transl Ψi (MvPolynomial.map (constRat (Fq := Fq) (K := K)) P) := by
      let ev₂ : MvPolynomial (Idx n N) (MvPolynomial (Idx n N) B) →+* MvPolynomial (Idx n N) E :=
        MvPolynomial.map evΨ
      change ev₂ (invMulPoly P_B) = _
      unfold invMulPoly
      rw [map_sum]
      let Y₁ : Pt n N (MvPolynomial (Idx n N) (MvPolynomial (Idx n N) B)) :=
        ⟨fun a => C (X (none, a)), fun i a => C (X (some i, a))⟩
      let Y₂ : Pt n N (MvPolynomial (Idx n N) (MvPolynomial (Idx n N) B)) :=
        ⟨fun a => X (none, a), fun i a => X (some i, a)⟩
      let Y_E : Pt n N (MvPolynomial (Idx n N) E) :=
        ⟨fun a => X (none, a), fun i a => X (some i, a)⟩
      have hY₁ : Y₁.map ev₂ = Ψ.map MvPolynomial.C := by
        ext i a <;> (dsimp [ev₂, evΨ, Y₁, Pt.map]; simp [Pt.coords, Ψ])
      have hY₂ : Y₂.map ev₂ = Y_E := by
        ext i a <;> simp [ev₂, Y₂, Y_E, Pt.map, MvPolynomial.map_X]
      have hZ : (((invNum Y₁).mul Y₂).map ev₂) =
          ⟨fun a => C (Ψ.α 0 ^ (N + 1)) * ((Ψi.map C).mul Y_E).α a,
           fun i a => C (Ψ.α 0 ^ (N + 1)) * ((Ψi.map C).mul Y_E).β i a⟩ := by
        rw [Pt.map_mul ev₂, map_invNum ev₂, hY₁, hY₂]
        have hinv_Ψ : invNum (Ψ.map (MvPolynomial.C (σ := Idx n N))) =
            ⟨fun a => C (Ψ.α 0 ^ (N + 1)) * (Ψi.map C).α a,
             fun i a => C (Ψ.α 0 ^ (N + 1)) * (Ψi.map C).β i a⟩ := by
          rw [← map_invNum MvPolynomial.C, invNum_eq_smul_inv Ψ Ψi hΨi]
          apply Pt.ext
          · funext a; simp [Pt.map]
          · funext i a; simp [Pt.map]
        rw [hinv_Ψ]
        apply Pt.ext
        · funext a
          dsimp [Pt.mul]; unfold tmul; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        · funext i a
          dsimp [Pt.mul]
          show (C (Ψ.α 0 ^ (N + 1)) * (Ψi.map C).β i a) + tmul (fun b => C (Ψ.α 0 ^ (N + 1)) * (Ψi.map C).α b) (Y_E.β i) a =
            C (Ψ.α 0 ^ (N + 1)) * ((Ψi.map C).β i a + tmul (Ψi.map C).α (Y_E.β i) a)
          unfold tmul; rw [mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
      have hZ_coord : ∀ idx : Idx n N,
          ev₂ (((invNum Y₁).mul Y₂).coords idx) = C (Ψ.α 0 ^ (N + 1)) * mulPoly Ψi idx := by
        intro idx
        have h1 : ev₂ (((invNum Y₁).mul Y₂).coords idx) = (((invNum Y₁).mul Y₂).map ev₂).coords idx := by
          cases idx with | mk o a => cases o <;> rfl
        rw [h1, hZ]
        cases idx with | mk o a => cases o <;> rfl
      have hPB_map : MvPolynomial.map (constRat (Fq := Fq) (K := K)) P = MvPolynomial.map alg P_B := by
        rw [constRat_eq_comp, ← MvPolynomial.map_map]
      let d := P_B.totalDegree
      have hF_eq : MvPolynomial.map evΨ F =
          P_B.support.sum fun m =>
            C (alg (P_B.coeff m)) * C (Ψ.α 0 ^ ((N + 1) * (d - m.sum fun _ k => k))) *
              ev₂ (m.prod fun idx k => ((invNum Y₁).mul Y₂).coords idx ^ k) := by
        change ev₂ (invMulPoly P_B) = _
        unfold invMulPoly
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, map_mul, map_pow]
        congr 1
        congr 1
        · simp [ev₂, evΨ]
        · rw [show ev₂ (C (X (none, 0))) = C (Ψ.α 0) by simp [ev₂, evΨ, Pt.coords]; rfl, ← map_pow]
      have hrhs_eq : C (Ψ.α 0 ^ ((N + 1) * d)) * transl Ψi (MvPolynomial.map alg P_B) =
          P_B.support.sum fun m =>
            C (Ψ.α 0 ^ ((N + 1) * d)) *
              (C (alg (P_B.coeff m)) * m.prod fun idx k => mulPoly Ψi idx ^ k) := by
        conv_lhs =>
          arg 2; arg 2; arg 2; rw [MvPolynomial.as_sum P_B]
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, map_mul]
        simp only [transl, MvPolynomial.aeval_C]
        congr 1
        rw [Finsupp.prod, Finsupp.prod, map_prod]
        refine Finset.prod_congr rfl fun idx _ => ?_
        rw [map_pow, MvPolynomial.aeval_X]
      rw [hPB_map, hrhs_eq]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [map_mul, map_mul, map_pow]
      rw [show ev₂ (C (C (P_B.coeff m))) = C (alg (P_B.coeff m)) by simp [ev₂, evΨ]]
      rw [show ev₂ (C (X (none, 0))) = C (Ψ.α 0) by simp [ev₂, evΨ, Pt.coords]; rfl, ← map_pow]
      have hprod_eq : ev₂ (m.prod fun idx k => ((invNum Y₁).mul Y₂).coords idx ^ k) =
          C (Ψ.α 0 ^ ((N + 1) * (m.sum fun _ k => k))) * m.prod fun idx k => mulPoly Ψi idx ^ k := by
        rw [Finsupp.prod, map_prod]
        simp_rw [map_pow, hZ_coord, mul_pow, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_pow_eq_pow_sum, ← map_pow, ← pow_mul, Finsupp.sum, map_pow]
      rw [hprod_eq]
      have hdeg : (m.sum fun _ k => k) ≤ d :=
        Finset.le_sup (f := fun s => s.sum fun _ e => e) hm
      have hexp : (N + 1) * (d - m.sum fun _ k => k) + (N + 1) * (m.sum fun _ k => k) =
          (N + 1) * d := by rw [← mul_add, Nat.sub_add_cancel hdeg]
      rw [← mul_assoc, mul_assoc (C (alg (P_B.coeff m))), ← map_mul, ← pow_add, hexp]
      ring
    rw [heq_FΨ]
    exact (Ideal.map (MvPolynomial.map alg) 𝔓).mul_mem_left _ hpull
  -- Step 2: For each basis index `k`, the `k`-coordinate functional kills `𝔓 · E[Y₂]`,
  -- hence the corresponding `Y₁`-coefficient `S_k` lies in `𝔓`.
  let ℓ : κ → MvPolynomial (Idx n N) B →ₗ[B] B := fun k =>
    { toFun := fun r => b.repr (πq r) k
      map_add' := fun r s => by simp [map_add]
      map_smul' := fun c r => by simp [map_smul] }
  have hℓ_ker : ∀ k r, r ∈ 𝔓 → ℓ k r = 0 := by
    intro k r hr
    change b.repr (πq r) k = 0
    rw [show πq r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, b.repr.map_zero, Finsupp.zero_apply]
  let L_of : ∀ k, MvPolynomial (Idx n N) E →ₗ[E] E := fun k =>
    { toFun := fun p => p.support.sum fun m => p.coeff m * alg (ℓ k (MvPolynomial.monomial m 1))
      map_add' := fun p q => by
        rw [Finset.sum_subset (show (p + q).support ⊆ p.support ∪ q.support from fun m hm => MvPolynomial.support_add hm)
          (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])]
        have hp : p.support.sum (fun m => p.coeff m * alg (ℓ k (MvPolynomial.monomial m 1))) =
            (p.support ∪ q.support).sum (fun m => p.coeff m * alg (ℓ k (MvPolynomial.monomial m 1))) :=
          Finset.sum_subset Finset.subset_union_left (fun m _ hm => by
            rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])
        have hq : q.support.sum (fun m => q.coeff m * alg (ℓ k (MvPolynomial.monomial m 1))) =
            (p.support ∪ q.support).sum (fun m => q.coeff m * alg (ℓ k (MvPolynomial.monomial m 1))) :=
          Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
            rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])
        rw [hp, hq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by simp [add_mul]
      map_smul' := fun c p => by
        dsimp
        rw [Finset.mul_sum]
        rw [Finset.sum_subset (show (c • p).support ⊆ p.support from fun m hm => by
            rw [MvPolynomial.mem_support_iff] at hm ⊢
            intro h0; apply hm; simp [h0])
          (fun m _ hm => by
            have h0 : c * p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
            rw [h0, zero_mul])]
        refine Finset.sum_congr rfl fun m _ => by simp [mul_assoc] }
  have hSk_mem : ∀ k, (F.support.sum fun m => C (ℓ k (MvPolynomial.monomial m 1)) * F.coeff m) ∈ 𝔓 := by
    intro k
    let L := L_of k
    have hL_mono : ∀ m c, L (MvPolynomial.monomial m c) = c * alg (ℓ k (MvPolynomial.monomial m 1)) := by
      intro m c
      change (MvPolynomial.monomial m c).support.sum _ = _
      by_cases hc : c = 0
      · simp [hc]
      · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    have hL_kill_mul : ∀ R ∈ Ideal.map (MvPolynomial.map alg) 𝔓,
        ∀ q : MvPolynomial (Idx n N) E, L (q * R) = 0 := by
      intro R hR
      refine Submodule.span_induction (p := fun R _ => ∀ q : MvPolynomial (Idx n N) E, L (q * R) = 0)
        ?_ ?_ ?_ ?_ hR
      · rintro _ ⟨r, hr, rfl⟩ q
        conv_lhs => rw [MvPolynomial.as_sum q, Finset.sum_mul, map_sum]
        apply Finset.sum_eq_zero
        intro m' _
        have hmr : MvPolynomial.monomial m' 1 * r ∈ 𝔓 := 𝔓.mul_mem_left _ hr
        have hterm : MvPolynomial.monomial m' (q.coeff m') * MvPolynomial.map alg r =
            q.coeff m' • MvPolynomial.map alg (MvPolynomial.monomial m' 1 * r) := by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_monomial, map_one,
              ← mul_assoc, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hterm, map_smul]
        have hL_map : L (MvPolynomial.map alg (MvPolynomial.monomial m' 1 * r)) =
            alg (ℓ k (MvPolynomial.monomial m' 1 * r)) := by
          set s := MvPolynomial.monomial m' 1 * r
          conv_lhs => rw [MvPolynomial.as_sum s, map_sum, map_sum]
          conv_rhs => rw [MvPolynomial.as_sum s, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [MvPolynomial.map_monomial, hL_mono,
              show MvPolynomial.monomial m (s.coeff m) = s.coeff m • MvPolynomial.monomial m 1 by
                rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
              map_smul, smul_eq_mul, map_mul]
        rw [hL_map, hℓ_ker k _ hmr, map_zero, smul_zero]
      · intro q; simp
      · intro x y _ _ hx hy q; rw [mul_add, map_add, hx q, hy q, add_zero]
      · intro a x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx (q * a)
    have hL_kill : ∀ R ∈ Ideal.map (MvPolynomial.map alg) 𝔓, L R = 0 := fun R hR => by
      simpa using hL_kill_mul R hR 1
    have hLF : L (MvPolynomial.map evΨ F) =
        evΨ (F.support.sum fun m => C (ℓ k (MvPolynomial.monomial m 1)) * F.coeff m) := by
      rw [map_sum]
      conv_lhs => rw [MvPolynomial.as_sum F, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.map_monomial, hL_mono, map_mul]
      simp [evΨ, mul_comm]
    have hzero : evΨ (F.support.sum fun m => C (ℓ k (MvPolynomial.monomial m 1)) * F.coeff m) = 0 := by
      rw [← hLF]; exact hL_kill _ hFΨ_mem
    show MvPolynomial.aeval (R := B) (PsiPt (Fq := Fq) (N := N) π u).coords _ = 0
    simpa [evΨ, MvPolynomial.aeval_def, MvPolynomial.eval_map] using hzero
  -- Step 3: Evaluate at `(x₁, x₂)` using `b`-expansion of each `monomial m 1` in `Q`.
  have hF_eval_zero : MvPolynomial.eval x₂.coords
      (MvPolynomial.map ((MvPolynomial.eval x₁.coords).comp (MvPolynomial.map (ratLam (K := K)))) F) = 0 :=
    eval_double_eq_zero_of_basis (ratLam (K := K)) 𝔓 x₁.coords x₂.coords hx₁.2 hx₂.2 b F hSk_mem
  have hPB_lam : MvPolynomial.map (ratLam (K := K)) P_B =
      MvPolynomial.map (constLam (Fq := Fq) (K := K)) P := by
    rw [constLam_eq_comp, ← MvPolynomial.map_map]
  have hevF := eval_invMulPoly (ratLam (K := K)) x₁ x₁i x₂ hx₁i P_B
  rw [hPB_lam, hF_eval_zero] at hevF
  have ha0 : (x₁.α 0) ^ ((N + 1) * P_B.totalDegree) ≠ 0 := pow_ne_zero _ hx₁.1
  exact (mul_eq_zero.mp hevF.symm).resolve_left ha0

/-- T3b. `G` is a subgroup: contains `1`, closed under products and inverses. -/
theorem GSet_subgroup {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u) :
    Pt.one ∈ GSet (Fq := Fq) (N := N) π u ∧
    (∀ g ∈ GSet (Fq := Fq) (N := N) π u, ∀ g' ∈ GSet (Fq := Fq) (N := N) π u,
      g.mul g' ∈ GSet (Fq := Fq) (N := N) π u) ∧
    (∀ g ∈ GSet (Fq := Fq) (N := N) π u, ∀ g', g.mul g' = Pt.one →
      g' ∈ GSet (Fq := Fq) (N := N) π u) := by
  let Ψ := PsiPt (Fq := Fq) (N := N) π u
  let ΨΛ := PsiLam (Fq := Fq) (N := N) π u
  have hΨα : Ψ.α 0 ≠ 0 := PsiPt_alpha0_ne_zero (Fq := Fq) h.ne u
  have hΨΛα : ΨΛ.α 0 ≠ 0 := PsiLam_alpha0_ne_zero (Fq := Fq) h.ne u
  -- Helper: `Pt.one` kills `JIdeal`.
  have hone_kill_J : ∀ Q ∈ JIdeal (Fq := Fq) (N := N) π u,
      MvPolynomial.eval (Pt.one : Pt n N (LaurentSeries K)).coords Q = 0 := by
    intro Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨R, hR, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
      · rintro _ ⟨P, hP, rfl⟩
        change MvPolynomial.eval (Pt.one : Pt n N (LaurentSeries K)).coords
          (transl Ψ (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P)) = 0
        have := eval_map_transl (RingHom.id (LaurentSeries K)) Ψ Pt.one
          (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P)
        have hmap_id : ∀ p : MvPolynomial (Idx n N) (LaurentSeries K), MvPolynomial.map (RingHom.id _) p = p := by
          intro p; exact MvPolynomial.map_id p
        have hpt_id : ∀ x : Pt n N (LaurentSeries K), x.map (RingHom.id _) = x := by
          intro x; ext i a <;> rfl
        rw [hmap_id, hmap_id, hpt_id, hpt_id, Pt.mul_one] at this
        rw [this]
        have hP' : MvPolynomial.aeval (R := RatFunc K) Ψ.coords P = 0 := hP
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hP'
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_eq_mul, map_mul, map_mul, hx, mul_zero]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  -- 1. `Pt.one ∈ GSet`.
  have hone : Pt.one ∈ GSet (Fq := Fq) (N := N) π u := by
    refine ⟨by simp [Pt.one], fun P hP => ?_⟩
    have h1 := hone_kill_J _ hP
    have h2 : MvPolynomial.eval (Pt.one : Pt n N (Lam K)).coords
        (MvPolynomial.map (constLam (Fq := Fq) (K := K)) P) =
        algebraMap (LaurentSeries K) (Lam K)
          (MvPolynomial.eval (Pt.one : Pt n N (LaurentSeries K)).coords
            (MvPolynomial.map (constRat (Fq := Fq) (K := K)) P)) := by
      rw [constLam, ← MvPolynomial.map_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
          MvPolynomial.eval_eq', map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [map_mul, map_prod, map_pow]
      congr 1; refine Finset.prod_congr rfl fun idx _ => ?_
      congr 1; cases idx with | mk o a => cases o <;> simp [Pt.coords, Pt.one]
    rw [h2, h1, map_zero]
  -- Helper: `g ∈ GSet → ΨΛ.mul g ∈ XSet`.
  have hmul_Ψ_X : ∀ g ∈ GSet (Fq := Fq) (N := N) π u, ΨΛ.mul g ∈ XSet (Fq := Fq) (N := N) π u := by
    intro g hg
    refine ⟨by dsimp [Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero hΨΛα hg.1, fun P hP => ?_⟩
    have hJ : transl Ψ (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P) ∈
        JIdeal (Fq := Fq) (N := N) π u :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
    rw [JIdeal_eq_map_GIdeal h] at hJ
    have hkill_g : ∀ Q ∈ Ideal.map (MvPolynomial.map (constRat (Fq := Fq) (K := K))) (GIdeal (Fq := Fq) (N := N) π u),
        MvPolynomial.eval g.coords (MvPolynomial.map (algebraMap (LaurentSeries K) (Lam K)) Q) = 0 := by
      intro Q hQ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨R, hR, rfl⟩
        rw [MvPolynomial.map_map]
        exact hg.2 R hR
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_eq_mul, map_mul, map_mul, hx, mul_zero]
    have h0 := hkill_g _ hJ
    have htr := eval_transl_map (algebraMap (LaurentSeries K) (Lam K)) Ψ g
      (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P)
    rw [MvPolynomial.map_map] at htr
    rw [htr] at h0
    exact h0
  -- Key: `g₁, g₂ ∈ GSet → g₁⁻¹ · g₂ ∈ GSet`.
  have hdiv : ∀ g₁ ∈ GSet (Fq := Fq) (N := N) π u, ∀ g₂ ∈ GSet (Fq := Fq) (N := N) π u,
      ∀ g₁i, g₁.mul g₁i = Pt.one → g₁i.mul g₂ ∈ GSet (Fq := Fq) (N := N) π u := by
    intro g₁ hg₁ g₂ hg₂ g₁i hg₁i
    obtain ⟨ΨΛi, _, hΨΛi, hΨΛi'⟩ := Pt.exists_inv ΨΛ hΨΛα
    have hinv_α0 : g₁i.α 0 ≠ 0 := by
      intro h0
      have := congr_fun (congr_arg Pt.α hg₁i) 0
      dsimp [Pt.mul, Pt.one] at this
      rw [tmul_zero_idx, h0, mul_zero] at this
      exact zero_ne_one this
    refine ⟨by dsimp [Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero hinv_α0 hg₂.1, fun P hP => ?_⟩
    have hx₁ := hmul_Ψ_X g₁ hg₁
    have hx₂ := hmul_Ψ_X g₂ hg₂
    have hprod_inv : (ΨΛ.mul g₁).mul (g₁i.mul ΨΛi) = Pt.one := by
      rw [Pt.mul_assoc, ← Pt.mul_assoc g₁ g₁i ΨΛi, hg₁i, Pt.one_mul, hΨΛi]
    have h0 := eval_invMul_eq_zero_of_XSet h hP hx₁ hx₂ hprod_inv
    have hpt : (g₁i.mul ΨΛi).mul (ΨΛ.mul g₂) = g₁i.mul g₂ := by
      rw [Pt.mul_assoc, ← Pt.mul_assoc ΨΛi ΨΛ g₂, hΨΛi', Pt.one_mul]
    rw [hpt] at h0
    exact h0
  -- 3. Inverses: take `g₁ = g`, `g₂ = Pt.one`.
  have hinv_mem : ∀ g ∈ GSet (Fq := Fq) (N := N) π u, ∀ g', g.mul g' = Pt.one →
      g' ∈ GSet (Fq := Fq) (N := N) π u := by
    intro g hg g' hg'
    have := hdiv g hg Pt.one hone g' hg'
    rwa [Pt.mul_one] at this
  -- 2. Products: take `g₁ = g⁻¹`, `g₂ = g'`.
  have hmul_mem : ∀ g ∈ GSet (Fq := Fq) (N := N) π u, ∀ g' ∈ GSet (Fq := Fq) (N := N) π u,
      g.mul g' ∈ GSet (Fq := Fq) (N := N) π u := by
    intro g hg g' hg'
    obtain ⟨gi, _, hgi1, hgi2⟩ := Pt.exists_inv g hg.1
    exact hdiv gi (hinv_mem g hg gi hgi1) g' hg' g hgi2
  exact ⟨hone, hmul_mem, hinv_mem⟩

/-- T3c. `X(Λ) = Ψ · G(Λ)`. -/
theorem XSet_eq {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u) :
    XSet (Fq := Fq) (N := N) π u =
      (fun g => (PsiLam (Fq := Fq) (N := N) π u).mul g) '' GSet (Fq := Fq) (N := N) π u := by
  let Ψ := PsiPt (Fq := Fq) (N := N) π u
  let ΨΛ := PsiLam (Fq := Fq) (N := N) π u
  have hΨΛα : ΨΛ.α 0 ≠ 0 := PsiLam_alpha0_ne_zero (Fq := Fq) h.ne u
  obtain ⟨ΨΛi, hΨΛiα, hΨΛi, hΨΛi'⟩ := Pt.exists_inv ΨΛ hΨΛα
  have hΨΛ_X : ΨΛ ∈ XSet (Fq := Fq) (N := N) π u := by
    refine ⟨hΨΛα, fun P hP => ?_⟩
    have h1 : MvPolynomial.eval ΨΛ.coords (MvPolynomial.map (ratLam (K := K)) P) =
        algebraMap (LaurentSeries K) (Lam K)
          (MvPolynomial.eval Ψ.coords (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P)) := by
      rw [ratLam, ← MvPolynomial.map_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
          MvPolynomial.eval_eq', map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [map_mul, map_prod, map_pow]
      congr 1; refine Finset.prod_congr rfl fun idx _ => ?_
      congr 1; cases idx with | mk o a => cases o <;> rfl
    have hP0 : MvPolynomial.eval Ψ.coords (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P) = 0 := by
      have hP' : MvPolynomial.aeval (R := RatFunc K) Ψ.coords P = 0 := hP
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hP'
    rw [h1, hP0, map_zero]
  ext x
  constructor
  · intro hx
    refine ⟨ΨΛi.mul x, ?_, by dsimp only; change ΨΛ.mul (ΨΛi.mul x) = x; rw [← Pt.mul_assoc, hΨΛi, Pt.one_mul]⟩
    refine ⟨by dsimp [Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero hΨΛiα hx.1, fun P hP => ?_⟩
    exact eval_invMul_eq_zero_of_XSet h hP hΨΛ_X hx hΨΛi
  · rintro ⟨g, hg, rfl⟩
    refine ⟨by dsimp [Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero hΨΛα hg.1, fun P hP => ?_⟩
    have hJ : transl Ψ (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P) ∈
        JIdeal (Fq := Fq) (N := N) π u :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
    rw [JIdeal_eq_map_GIdeal h] at hJ
    have hkill_g : ∀ Q ∈ Ideal.map (MvPolynomial.map (constRat (Fq := Fq) (K := K))) (GIdeal (Fq := Fq) (N := N) π u),
        MvPolynomial.eval g.coords (MvPolynomial.map (algebraMap (LaurentSeries K) (Lam K)) Q) = 0 := by
      intro Q hQ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨R, hR, rfl⟩
        rw [MvPolynomial.map_map]
        exact hg.2 R hR
      · simp
      · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb, add_zero]
      · intro a b _ hb; rw [smul_eq_mul, map_mul, map_mul, hb, mul_zero]
    have h0 := hkill_g _ hJ
    have htr := eval_transl_map (algebraMap (LaurentSeries K) (Lam K)) Ψ g
      (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P)
    rw [MvPolynomial.map_map] at htr
    rwa [htr] at h0

/-- T3d. If `G(Λ) = H(Λ)` then `𝔓 = 0` (the coordinates of `Ψ` are algebraically independent
over `K(t)`): `𝔊` vanishes on the Zariski-dense `H(Λ)`, so `𝔊 = 0`, so `J = 0`, so `𝔓 = 0`. -/
theorem PIdeal_eq_bot_of_GSet {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u)
    (hG : ∀ g : Pt n N (Lam K), g.α 0 ≠ 0 → g ∈ GSet (Fq := Fq) (N := N) π u) :
    PIdeal (Fq := Fq) (N := N) π u = ⊥ := by
  have hG_bot : GIdeal (Fq := Fq) (N := N) π u = ⊥ := by
    rw [eq_bot_iff]
    intro R hR
    have hvan : MvPolynomial.X (none, (0 : Fin (N + 1))) *
        MvPolynomial.map (constLam (Fq := Fq) (K := K)) R = 0 := by
      apply MvPolynomial.funext
      intro v
      let g : Pt n N (Lam K) := ⟨fun a => v (none, a), fun i a => v (some i, a)⟩
      have hgv : g.coords = v := by funext idx; cases idx with | mk o a => cases o <;> rfl
      rw [map_mul, MvPolynomial.eval_X, map_zero]
      by_cases h0 : g.α 0 = 0
      · have hv0 : v (none, 0) = 0 := by rw [← hgv]; exact h0
        rw [hv0, zero_mul]
      · rw [← hgv, (hG g h0).2 R hR, mul_zero]
    have hX_ne : (MvPolynomial.X (none, (0 : Fin (N + 1))) : MvPolynomial (Idx n N) (Lam K)) ≠ 0 :=
      MvPolynomial.X_ne_zero _
    have hmap0 : MvPolynomial.map (constLam (Fq := Fq) (K := K)) R = 0 :=
      (mul_eq_zero.mp hvan).resolve_left hX_ne
    exact MvPolynomial.map_injective (constLam (Fq := Fq) (K := K)) (RingHom.injective _)
      (by simpa using hmap0)
  have hJ_bot : JIdeal (Fq := Fq) (N := N) π u = ⊥ := by
    rw [JIdeal_eq_map_GIdeal h, hG_bot, Ideal.map_bot]
  rw [eq_bot_iff]
  intro P hP
  let Ψ := PsiPt (Fq := Fq) (N := N) π u
  obtain ⟨Ψi, _, hΨi, _⟩ := Pt.exists_inv Ψ (PsiPt_alpha0_ne_zero (Fq := Fq) h.ne u)
  have htr_mem : transl Ψ (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P) ∈
      JIdeal (Fq := Fq) (N := N) π u :=
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
  rw [hJ_bot, Ideal.mem_bot] at htr_mem
  have hmap0 : MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) P = 0 := by
    have := congr_arg (transl Ψi) htr_mem
    rw [← transl_mul, hΨi, transl_one, map_zero] at this
    exact this
  exact MvPolynomial.map_injective (algebraMap (RatFunc K) (LaurentSeries K))
    (RingHom.injective _) (by simpa using hmap0)

/-- Constant-term coordinates of a point. -/
def pi0Coords {R : Type*} (x : Pt n N R) : Option (Fin n) → R
  | none => x.α 0
  | some i => x.β i 0

/-- Nilpotence from points (Nullstellensatz). If `S` is a finitely generated `Λ`-algebra over an
algebraically closed field `Λ` and `T ∈ S` vanishes under every `Λ`-algebra map `S → Λ`, then `T`
is nilpotent: the Jacobson radical of `S` is its nilradical, and every maximal ideal is the kernel
of such a point (Zariski's lemma gives `S ⧸ m ≅ Λ`). -/
theorem nil_of_points {Λ S : Type*} [Field Λ] [IsAlgClosed Λ] [CommRing S] [Algebra Λ S]
    [Algebra.FiniteType Λ S] (T : S) (hT : ∀ ψ : S →ₐ[Λ] Λ, ψ T = 0) :
    ∃ k : ℕ, T ^ k = 0 := by
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := Λ) (B := S)
  have hmax : ∀ M : Ideal S, M.IsMaximal → T ∈ M := by
    intro M hM
    let _i : Field (S ⧸ M) := Ideal.Quotient.field M
    have hft : Algebra.FiniteType Λ (S ⧸ M) :=
      Algebra.FiniteType.of_surjective (R := Λ) (A := S) (Ideal.Quotient.mkₐ Λ M)
        Ideal.Quotient.mk_surjective
    have hfin : Module.Finite Λ (S ⧸ M) := finite_of_finite_type_of_isJacobsonRing Λ (S ⧸ M)
    haveI : Algebra.IsIntegral Λ (S ⧸ M) := Algebra.IsIntegral.of_finite Λ _
    have hbij : Function.Bijective (algebraMap Λ (S ⧸ M)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Λ) (K := S ⧸ M)
    let e : Λ ≃ₐ[Λ] (S ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId Λ (S ⧸ M)) hbij
    have h := hT ((e.symm.toAlgHom).comp (Ideal.Quotient.mkₐ Λ M))
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    have h2 : (Ideal.Quotient.mk M T) = 0 := by
      have := congrArg e h
      simpa using this
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h2
  have hnil : T ∈ (⊥ : Ideal S).radical := by
    rw [Ideal.radical_eq_jacobson]
    unfold Ideal.jacobson
    rw [Submodule.mem_sInf]
    intro M hM
    exact hmax M hM.2
  obtain ⟨k, hk⟩ := hnil
  exact ⟨k, by simpa using hk⟩

/-- Injectivity of the coordinate map `Λ[X] → Λ ⊗_B R'`, `X_j ↦ 1 ⊗ a'_j`, when `a'` is
algebraically independent over `B`. Flatness of `Λ` over the field `B` (Mathlib
`Module.Flat.lTensor_preserves_injective_linearMap`) and `Λ ⊗_B B[X] ≃ Λ[X]`
(`MvPolynomial.algebraTensorAlgEquiv`). -/
theorem aeval_tensor_inj {B Λ κ R' : Type*} [Field B] [Field Λ] [Algebra B Λ] [CommRing R']
    [Algebra B R'] {a' : κ → R'} (hind : AlgebraicIndependent B a') :
    Function.Injective (MvPolynomial.aeval (R := Λ)
      (fun j => (Algebra.TensorProduct.includeRight (R := B) (A := Λ) (a' j)))) := by
  let u : MvPolynomial κ B →ₐ[B] R' := MvPolynomial.aeval a'
  have hu : Function.Injective u := hind
  let v : TensorProduct B Λ (MvPolynomial κ B) →ₐ[B] TensorProduct B Λ R' :=
    Algebra.TensorProduct.map (AlgHom.id B Λ) u
  have hv : Function.Injective v := by
    have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := Λ) u.toLinearMap hu
    intro x y hxy
    exact h1 hxy
  have hcomp : ∀ F : MvPolynomial κ Λ, MvPolynomial.aeval (R := Λ)
      (fun j => (Algebra.TensorProduct.includeRight (R := B) (A := Λ) (a' j))) F =
      v ((MvPolynomial.algebraTensorAlgEquiv (R := B) (A := Λ) (σ := κ)).symm F) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c =>
      have hc : (MvPolynomial.algebraTensorAlgEquiv (R := B) (A := Λ) (σ := κ)).symm
          (MvPolynomial.C c) = c ⊗ₜ[B] 1 := by
        show (MvPolynomial.algebraTensorAlgEquiv (R := B) (A := Λ) (σ := κ)).symm
          (MvPolynomial.monomial 0 c) = c ⊗ₜ[B] 1
        rw [MvPolynomial.algebraTensorAlgEquiv_symm_monomial]
        rfl
      rw [hc, MvPolynomial.aeval_C]
      simp [v, Algebra.TensorProduct.algebraMap_apply]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.algebraTensorAlgEquiv_symm_X,
        Algebra.TensorProduct.includeRight_apply]
      congr 1
      simp [v, u]
  intro F G hFG
  apply (MvPolynomial.algebraTensorAlgEquiv (R := B) (A := Λ) (σ := κ)).symm.injective
  apply hv
  rw [← hcomp, ← hcomp, hFG]

/-- DTd-1 (generic density). Let `B ⊆ Λ` (`Λ` algebraically closed), `P ⊆ B[Y_ι]` prime,
`f ∉ P`, and `Φ = A/f^e : Z(P) ∩ {f ≠ 0} → Λ^κ`. If the images `A_j/f^e` in `Frac(B[Y]/P)` are
algebraically independent over `B`, then no nonzero polynomial over `Λ` vanishes on `Φ(Z_Λ(P) ∩ {f ≠ 0})`
(Nullstellensatz over `Λ`, `B[Y]/P ⊗_B Λ` reduced with minimal primes over `P`, flat base change). -/
theorem dense_image_of_algebraicIndependent {B Λ : Type*} [Field B] [Field Λ] [IsAlgClosed Λ]
    [Algebra B Λ] {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Ideal (MvPolynomial ι B)) [P.IsPrime]
    (f : MvPolynomial ι B) (hf : f ∉ P) (A : κ → MvPolynomial ι B) (e : ℕ)
    (hind : AlgebraicIndependent B (fun j : κ =>
      algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P)) (Ideal.Quotient.mk P (A j)) /
        algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P)) (Ideal.Quotient.mk P f) ^ e))
    (Q : MvPolynomial κ Λ)
    (hQ : ∀ y : ι → Λ, (∀ q ∈ P, MvPolynomial.aeval y q = 0) → MvPolynomial.aeval y f ≠ 0 →
      MvPolynomial.eval (fun j => MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ e) Q = 0) :
    Q = 0 := by
  classical
  let R := MvPolynomial ι B ⧸ P
  let x : R := Ideal.Quotient.mk P f
  have hx : x ≠ 0 := fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hxnz : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx
  let R' := Localization.Away x
  let K0 := FractionRing R
  have hu : IsUnit (algebraMap R K0 x) := IsLocalization.map_units K0 (⟨x, hxnz⟩ : nonZeroDivisors R)
  have hunit : ∀ y : Submonoid.powers x, IsUnit (algebraMap R K0 y) := by
    rintro ⟨_, n, rfl⟩
    simpa [map_pow] using hu.pow n
  let g : R' →ₐ[B] K0 := IsLocalization.liftAlgHom (M := Submonoid.powers x) (S := R')
    (f := IsScalarTower.toAlgHom B R K0) hunit
  let a' : κ → R' := fun j => IsLocalization.mk' R' (Ideal.Quotient.mk P (A j))
    ⟨x ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers x) e⟩
  have hgalg : ∀ r : MvPolynomial ι B ⧸ P, g (algebraMap (MvPolynomial ι B ⧸ P) R' r) =
      algebraMap (MvPolynomial ι B ⧸ P) K0 r :=
    fun r => IsLocalization.lift_eq _ r
  have hne : algebraMap R K0 x ≠ 0 := hu.ne_zero
  have hga : ∀ j, g (a' j) = algebraMap R K0 (Ideal.Quotient.mk P (A j)) /
      algebraMap R K0 (Ideal.Quotient.mk P f) ^ e := by
    intro j
    have hspec := congrArg g (IsLocalization.mk'_spec R' (Ideal.Quotient.mk P (A j))
      (⟨x ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers x) e⟩ : Submonoid.powers x))
    simp only [map_mul, hgalg] at hspec
    have hpow : algebraMap R K0 (x ^ e) = (algebraMap R K0 (Ideal.Quotient.mk P f)) ^ e := by
      rw [map_pow]
    rw [eq_div_iff (pow_ne_zero e (by exact hne))]
    simp only [a']
    rw [← hpow]
    exact hspec
  have hind' : AlgebraicIndependent B a' := by
    intro F G hFG
    have hcomp : ∀ H : MvPolynomial κ B, MvPolynomial.aeval (fun j : κ =>
        algebraMap R K0 (Ideal.Quotient.mk P (A j)) /
          algebraMap R K0 (Ideal.Quotient.mk P f) ^ e) H = g (MvPolynomial.aeval a' H) := by
      intro H
      have : g.comp (MvPolynomial.aeval a') = MvPolynomial.aeval (fun j : κ =>
          algebraMap R K0 (Ideal.Quotient.mk P (A j)) /
            algebraMap R K0 (Ideal.Quotient.mk P f) ^ e) :=
        MvPolynomial.algHom_ext (fun j => by simp [hga])
      exact (congrArg (fun φ => φ H) this).symm
    apply hind
    rw [hcomp, hcomp, hFG]
  have hRB : Algebra.FiniteType B R :=
    Algebra.FiniteType.of_surjective (R := B) (A := MvPolynomial ι B) (Ideal.Quotient.mkₐ B P)
      Ideal.Quotient.mk_surjective
  have hfin : Algebra.FiniteType B R' := Algebra.FiniteType.trans (S := MvPolynomial ι B ⧸ P) hRB inferInstance
  let θ := MvPolynomial.aeval (R := Λ)
    (fun j => (Algebra.TensorProduct.includeRight (R := B) (A := Λ) (a' j)))
  have hθ := aeval_tensor_inj (B := B) (Λ := Λ) (κ := κ) (R' := R') hind'
  have hT : ∀ ψ : (TensorProduct B Λ R') →ₐ[Λ] Λ, ψ (θ Q) = 0 := by
    intro ψ
    let φ : R' →ₐ[B] Λ := (ψ.restrictScalars B).comp Algebra.TensorProduct.includeRight
    let Ψ0 : MvPolynomial ι B →ₐ[B] Λ :=
      φ.comp ((IsScalarTower.toAlgHom B R R').comp (Ideal.Quotient.mkₐ B P))
    let y : ι → Λ := fun i => Ψ0 (MvPolynomial.X i)
    have hΨ : MvPolynomial.aeval y = Ψ0 := MvPolynomial.algHom_ext (fun i => by simp [y])
    have hP : ∀ q ∈ P, MvPolynomial.aeval y q = 0 := by
      intro q hq
      have h0 : (Ideal.Quotient.mkₐ B P) q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
      rw [hΨ]
      simp [Ψ0, h0]
    have hfy' : Ψ0 f ≠ 0 := by
      have h1 : Ψ0 f = φ (algebraMap R R' x) := rfl
      rw [h1]
      exact (IsUnit.map φ.toRingHom (IsLocalization.Away.algebraMap_isUnit x)).ne_zero
    have hfy : MvPolynomial.aeval y f ≠ 0 := by rw [hΨ]; exact hfy'
    have hQ' := hQ y hP hfy
    have hz : (fun j => MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ e) =
        (fun j => φ (a' j)) := by
      funext j
      rw [hΨ]
      have hspec := congrArg φ (IsLocalization.mk'_spec R' (Ideal.Quotient.mk P (A j))
        (⟨x ^ e, Submonoid.pow_mem _ (Submonoid.mem_powers x) e⟩ : Submonoid.powers x))
      have hpow : φ (algebraMap (MvPolynomial ι B ⧸ P) R' ((⟨x ^ e, Submonoid.pow_mem _
          (Submonoid.mem_powers x) e⟩ : Submonoid.powers x) : MvPolynomial ι B ⧸ P)) = Ψ0 f ^ e := by
        rw [map_pow, map_pow]
        rfl
      simp only [map_mul] at hspec
      rw [hpow] at hspec
      rw [div_eq_iff (pow_ne_zero e hfy')]
      exact hspec.symm
    have hval : ψ (θ Q) = MvPolynomial.eval (fun j => φ (a' j)) Q := by
      have hc : ψ.comp θ = MvPolynomial.aeval (fun j => ψ (Algebra.TensorProduct.includeRight (a' j))) :=
        MvPolynomial.comp_aeval (f := fun j => (Algebra.TensorProduct.includeRight (R := B) (A := Λ) (a' j))) ψ
      have hc2 := DFunLike.congr_fun hc Q
      rw [AlgHom.comp_apply] at hc2
      rw [hc2]
      rfl
    rw [hval, ← hz]
    exact hQ'
  obtain ⟨k, hk⟩ := nil_of_points (θ Q) hT
  have hQk : Q ^ k = 0 := hθ (by rw [map_pow, hk, map_zero])
  exact IsNilpotent.eq_zero ⟨k, hQk⟩

/-- Generic transfer: algebraic independence of evaluations `ev (A j)` in a field extension
implies algebraic independence of the classes of `A j` in the fraction field of the quotient
by the kernel of `ev`. -/
private lemma quotient_fraction_algebraicIndependent
    {B L : Type*} [Field B] [Field L] [Algebra B L]
    {ι κ : Type*} (P : Ideal (MvPolynomial ι B)) [P.IsPrime]
    (ev : MvPolynomial ι B →ₐ[B] L)
    (hker : P = RingHom.ker ev.toRingHom)
    (A : κ → MvPolynomial ι B)
    (hind : AlgebraicIndependent B (fun j => ev (A j))) :
    AlgebraicIndependent B (fun j =>
      algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P))
        (Ideal.Quotient.mk P (A j))) := by
  classical
  haveI : IsDomain (MvPolynomial ι B) := inferInstance
  haveI : IsDomain (MvPolynomial ι B ⧸ P) := Ideal.Quotient.isDomain P
  let evQ : (MvPolynomial ι B ⧸ P) →ₐ[B] L :=
    Ideal.Quotient.liftₐ P ev (by
      intro q hq
      have hq' : q ∈ RingHom.ker ev.toRingHom := hker ▸ hq
      simpa using RingHom.mem_ker.mp hq')
  have hevQ_apply : ∀ q, evQ (Ideal.Quotient.mk P q) = ev q := by
    intro q
    change (Ideal.Quotient.lift P ev.toRingHom _) (Ideal.Quotient.mk P q) = ev.toRingHom q
    exact Ideal.Quotient.lift_mk (a := q) P ev.toRingHom _
  have hevQ_inj : Function.Injective evQ := by
    intro x y hxy
    have hzero : evQ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (I := P) (x - y)
    have hq0 : evQ (Ideal.Quotient.mk P q) = 0 := by rw [hq]; exact hzero
    have evq0 : ev q = 0 := by simpa [hevQ_apply] using hq0
    have hqmem : q ∈ P := by
      have : q ∈ RingHom.ker ev.toRingHom := RingHom.mem_ker.mpr evq0
      rwa [← hker] at this
    have hmk0 : Ideal.Quotient.mk P q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqmem
    have hsub0 : x - y = 0 := by rw [← hq]; exact hmk0
    exact sub_eq_zero.mp hsub0
  let ψ : FractionRing (MvPolynomial ι B ⧸ P) →ₐ[B] L :=
    IsFractionRing.liftAlgHom (g := evQ) hevQ_inj
  have hψ_alg : ∀ x : MvPolynomial ι B ⧸ P,
      ψ (algebraMap (MvPolynomial ι B ⧸ P)
          (FractionRing (MvPolynomial ι B ⧸ P)) x) = evQ x := by
    intro x
    rw [IsFractionRing.liftAlgHom_apply]
    exact IsFractionRing.lift_algebraMap hevQ_inj x
  have hcomp : AlgebraicIndependent B
      (⇑ψ ∘ fun j => algebraMap (MvPolynomial ι B ⧸ P)
          (FractionRing (MvPolynomial ι B ⧸ P))
          (Ideal.Quotient.mk P (A j))) := by
    have hfun : (⇑ψ ∘ fun j => algebraMap (MvPolynomial ι B ⧸ P)
          (FractionRing (MvPolynomial ι B ⧸ P))
          (Ideal.Quotient.mk P (A j))) = fun j => ev (A j) := by
      funext j
      rw [Function.comp_apply, hψ_alg, hevQ_apply]
    rw [hfun]
    exact hind
  exact AlgebraicIndependent.of_comp ψ hcomp

set_option synthInstance.maxHeartbeats 1000000 in
/-- T4 (density from `prop:zeroth`, D4). No nonzero polynomial over `Λ` in the constant-term
coordinates vanishes on `π₀(X(Λ))`. -/
theorem pi0_XSet_dense {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u)
    (Q : MvPolynomial (Option (Fin n)) (Lam K))
    (hQ : ∀ x ∈ XSet (Fq := Fq) (N := N) π u, eval (pi0Coords x) Q = 0) : Q = 0 := by
  classical
  let Ψ : Pt n N (LaurentSeries K) := PsiPt (Fq := Fq) (N := N) π u
  let P : Ideal (MvPolynomial (Idx n N) (RatFunc K)) := PIdeal (Fq := Fq) (N := N) π u
  let evY : MvPolynomial (Idx n N) (RatFunc K) →ₐ[RatFunc K] LaurentSeries K :=
    MvPolynomial.aeval (R := RatFunc K) Ψ.coords
  have hPker : P = RingHom.ker evY.toRingHom := rfl
  have hPprime : P.IsPrime := by
    rw [hPker]
    exact RingHom.ker_isPrime evY.toRingHom
  haveI : P.IsPrime := hPprime
  let f : MvPolynomial (Idx n N) (RatFunc K) :=
    MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))
  let A : Option (Fin n) → MvPolynomial (Idx n N) (RatFunc K)
    | none => MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))
    | some i => MvPolynomial.X ((some i : Option (Fin n)), (0 : Fin (N + 1)))
  let eFin : Option (Fin n) → Fin (n + 1)
    | none => 0
    | some i => i.succ
  have heFin_inj : Function.Injective eFin := by
    intro a b hab
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some j =>
            exfalso
            have hv := congrArg Fin.val hab
            simp [eFin] at hv
    | some i =>
        cases b with
        | none =>
            exfalso
            have hv := congrArg Fin.val hab
            simp [eFin] at hv
        | some j =>
            simp only [eFin] at hab
            exact congrArg some (Fin.succ_inj.mp hab)
  have hhasse0 : ∀ f0 : PowerSeries K, hasseT 0 f0 = f0 := fun f0 => by
    ext b
    simp [hasseT]
  have hD4 := zeroth_algebraicIndependent (Fq := Fq) (K := K) π h.ne h.per u h.indep
  have hD4' : AlgebraicIndependent (RatFunc K) (fun j : Option (Fin n) =>
      HahnSeries.ofPowerSeries ℤ K
        ((carlitzData (Fq := Fq) (K := K)).fSeries
          ((Fin.cons π u : Fin (n + 1) → K) (eFin j)))) := by
    exact hD4.comp eFin heFin_inj
  have h_ind_raw : AlgebraicIndependent (RatFunc K) (fun j : Option (Fin n) => evY (A j)) := by
    have hfun : (fun j : Option (Fin n) => evY (A j)) =
        (fun j : Option (Fin n) =>
          HahnSeries.ofPowerSeries ℤ K
            ((carlitzData (Fq := Fq) (K := K)).fSeries
              ((Fin.cons π u : Fin (n + 1) → K) (eFin j)))) := by
      funext j
      cases j with
      | none =>
          change (MvPolynomial.aeval (R := RatFunc K) Ψ.coords)
            (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))) = _
          rw [MvPolynomial.aeval_X]
          change Ψ.α 0 = _
          simp [Ψ, PsiPt, eFin, hhasse0]
      | some i =>
          change (MvPolynomial.aeval (R := RatFunc K) Ψ.coords)
            (MvPolynomial.X ((some i : Option (Fin n)), (0 : Fin (N + 1)))) = _
          rw [MvPolynomial.aeval_X]
          change Ψ.β i 0 = _
          simp [Ψ, PsiPt, eFin, hhasse0]
    rw [hfun]
    exact hD4'
  have hind_noDiv : AlgebraicIndependent (RatFunc K) (fun j : Option (Fin n) =>
      algebraMap (MvPolynomial (Idx n N) (RatFunc K) ⧸ P)
        (FractionRing (MvPolynomial (Idx n N) (RatFunc K) ⧸ P))
        (Ideal.Quotient.mk P (A j))) :=
    quotient_fraction_algebraicIndependent P evY hPker A h_ind_raw
  have hind : AlgebraicIndependent (RatFunc K) (fun j : Option (Fin n) =>
      algebraMap (MvPolynomial (Idx n N) (RatFunc K) ⧸ P)
        (FractionRing (MvPolynomial (Idx n N) (RatFunc K) ⧸ P))
        (Ideal.Quotient.mk P (A j)) /
      algebraMap (MvPolynomial (Idx n N) (RatFunc K) ⧸ P)
        (FractionRing (MvPolynomial (Idx n N) (RatFunc K) ⧸ P))
        (Ideal.Quotient.mk P f) ^ 0) := by
    simpa only [pow_zero, div_one] using hind_noDiv
  have hf_not_mem : f ∉ P := by
    intro hfmem
    have hevy0 : evY f = 0 := by
      have : f ∈ RingHom.ker evY.toRingHom := hPker ▸ hfmem
      exact RingHom.mem_ker.mp this
    have halpha : Ψ.α 0 = 0 := by
      change (MvPolynomial.aeval (R := RatFunc K) Ψ.coords)
        (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))) = 0 at hevy0
      rw [MvPolynomial.aeval_X] at hevy0
      exact hevy0
    exact PsiPt_alpha0_ne_zero (Fq := Fq) (N := N) h.ne u halpha
  have hQdense : ∀ y : Idx n N → Lam K,
      (∀ q ∈ P, MvPolynomial.aeval y q = 0) →
      MvPolynomial.aeval y f ≠ 0 →
      MvPolynomial.eval (fun j : Option (Fin n) =>
        MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ 0) Q = 0 := by
    intro y hyP hyf
    let x : Pt n N (Lam K) := ⟨fun a => y (none, a), fun i a => y (some i, a)⟩
    have hcoords : x.coords = y := by
      funext idx
      rcases idx with ⟨o, a⟩
      cases o <;> rfl
    have hxalpha : x.α 0 ≠ 0 := by
      have h0 : MvPolynomial.aeval y f ≠ 0 := hyf
      simpa [f, x, Pt.coords, MvPolynomial.aeval_X] using h0
    have hxmem : x ∈ XSet (Fq := Fq) (N := N) π u := by
      refine ⟨hxalpha, ?_⟩
      intro q hq
      have hqP : q ∈ P := hq
      have hy0 : MvPolynomial.aeval y q = 0 := hyP q hqP
      rw [hcoords]
      have hmapq : MvPolynomial.map (ratLam (K := K)) q =
          MvPolynomial.map (algebraMap (RatFunc K) (Lam K)) q := rfl
      rw [hmapq]
      have h1 : MvPolynomial.aeval y q =
          MvPolynomial.eval y
            (MvPolynomial.map (algebraMap (RatFunc K) (Lam K)) q) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
      rwa [h1] at hy0
    have hrat : (fun j : Option (Fin n) =>
        MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ 0) = pi0Coords x := by
      funext j
      cases j with
      | none =>
          simp [A, f, pi0Coords, Pt.coords, x, MvPolynomial.aeval_X]
      | some i =>
          simp [A, f, pi0Coords, Pt.coords, x, MvPolynomial.aeval_X]
    have hres := hQ x hxmem
    rwa [hrat]
  exact dense_image_of_algebraicIndependent (B := RatFunc K) (Λ := Lam K)
    P f hf_not_mem A 0 hind Q hQdense

/-- Logarithmic coordinates `W_m(α) = [ε^m] ε α'/α` of a truncated unit (`α_0 ≠ 0`), by the
recursion `W_m = (m α_m - ∑_{0<i<m} α_i W_{m-i}) / α_0`. -/
noncomputable def logVec {R : Type*} [Field R] (α : Fin (N + 1) → R) : ℕ → R := fun m =>
  Nat.strongRecOn m fun m IH =>
    if h : m = 0 ∨ N < m then 0 else
      ((m : R) * α ⟨m, by omega⟩ -
        ∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
          α ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ *
            IH (m - i.1) (by have := Finset.mem_range.mp i.2; omega)
        else 0) / α 0

/-- Index set of the logarithmic coordinates: `1 ≤ m ≤ N`, `p ∤ m`. -/
def LogIdx (p : ℕ) := {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ p ∣ m.1}

/-- `λ(α) = (α_0, (W_m(α))_{m})`. -/
noncomputable def lamCoords {R : Type*} [Field R] (p : ℕ) (α : Fin (N + 1) → R) :
    Option (LogIdx (N := N) p) → R
  | none => α 0
  | some m => logVec α m.1.1

private lemma logVec_eq_rec {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    logVec α m = ((m : Λ) * α ⟨m, by omega⟩ -
      ∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
        α ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ *
          logVec α (m - i.1)
      else 0) / α 0 := by
  unfold logVec
  rw [Nat.strongRecOn_eq]
  have hnot : ¬(m = 0 ∨ N < m) := by omega
  rw [dif_neg hnot]

private lemma logVec_rec_mul {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ) (hα0 : α 0 ≠ 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m : Λ) * α ⟨m, by omega⟩ =
      α 0 * logVec α m +
      ∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
        α ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ * logVec α (m - i.1)
      else 0 := by
  rw [logVec_eq_rec α hm1 hmN]
  field_simp [hα0]
  ring

/-- Polynomial numerator of the logarithmic coordinate `W_m`: on `α_0 ≠ 0`, its evaluation at
`α` is `α_0^m W_m(α)`. -/
private noncomputable def logNumPoly {R : Type*} [Field R] (n N : ℕ) (m : ℕ) :
    MvPolynomial (Idx n N) R :=
  Nat.strongRecOn m fun m IH =>
    if h : m = 0 ∨ N < m then 0 else
      let hm0 : m ≠ 0 := fun hm0 => h (Or.inl hm0)
      let hmle : m ≤ N := le_of_not_gt fun hgt => h (Or.inr hgt)
      MvPolynomial.C (m : R) *
          MvPolynomial.X ((none : Option (Fin n)), (⟨m, by omega⟩ : Fin (N + 1))) *
          MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (m - 1) -
        ∑ i ∈ (Finset.range m).attach,
          if hi : 0 < i.1 then
            MvPolynomial.X ((none : Option (Fin n)),
                (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin (N + 1))) *
              IH (m - i.1) (by have := Finset.mem_range.mp i.2; omega) *
              MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (i.1 - 1)
          else 0

private lemma logNumPoly_eq_rec {R : Type*} [Field R] {n N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    logNumPoly (R := R) (n := n) (N := N) m =
      MvPolynomial.C (m : R) *
          MvPolynomial.X ((none : Option (Fin n)), (⟨m, by omega⟩ : Fin (N + 1))) *
          MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (m - 1) -
        ∑ i ∈ (Finset.range m).attach,
          if hi : 0 < i.1 then
            MvPolynomial.X ((none : Option (Fin n)),
                (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin (N + 1))) *
              logNumPoly (R := R) (n := n) (N := N) (m - i.1) *
              MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (i.1 - 1)
          else 0 := by
  unfold logNumPoly
  rw [Nat.strongRecOn_eq]
  have hnot : ¬(m = 0 ∨ N < m) := by omega
  rw [dif_neg hnot]

private lemma map_logNumPoly {R S : Type*} [Field R] [Field S]
    (f : R →+* S) {n N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    MvPolynomial.map f (logNumPoly (R := R) (n := n) (N := N) m) =
      logNumPoly (R := S) (n := n) (N := N) m := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [logNumPoly_eq_rec (R := R) (n := n) (N := N) (m := m) hm1 hmN,
      logNumPoly_eq_rec (R := S) (n := n) (N := N) (m := m) hm1 hmN]
    rw [map_sub, map_mul, map_mul, map_pow, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.map_X, map_natCast]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi_mem
    have hilt : i.1 < m := Finset.mem_range.mp i.2
    by_cases hpos : 0 < i.1
    · simp only [dif_pos hpos]
      rw [map_mul, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
        ih (m - i.1) (by omega) (by omega) (by omega)]
    · simp [hpos]

private lemma eval_logNumPoly {R : Type*} [Field R] {n N : ℕ} (x : Pt n N R)
    (hx0 : x.α 0 ≠ 0) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    MvPolynomial.eval x.coords (logNumPoly (R := R) (n := n) (N := N) m) =
      logVec x.α m * (x.α 0) ^ m := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rw [logNumPoly_eq_rec (R := R) (n := n) (N := N) (m := m) hm1 hmN]
      simp only [map_sub, map_mul, map_pow, map_sum, MvPolynomial.eval_C]
      have hX : ∀ a : Fin (N + 1), MvPolynomial.eval (R := R) x.coords
          (MvPolynomial.X ((none : Option (Fin n)), a)) = x.α a := by
        intro a; simp [Pt.coords]
      have hX0 : MvPolynomial.eval (R := R) x.coords
          (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))) = x.α 0 := hX 0
      rw [hX ⟨m, by omega⟩, hX0]
      have hsum_eq : (∑ i ∈ (Finset.range m).attach,
            MvPolynomial.eval (R := R) x.coords
              (if hi : 0 < i.1 then
                MvPolynomial.X ((none : Option (Fin n)),
                    (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin (N + 1))) *
                  logNumPoly (R := R) (n := n) (N := N) (m - i.1) *
                  MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (i.1 - 1)
              else 0)) =
          (∑ i ∈ (Finset.range m).attach,
            if hi : 0 < i.1 then
              x.α ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ *
                logVec x.α (m - i.1)
            else 0) * (x.α 0) ^ (m - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < i.1
        · rw [dif_pos hi, dif_pos hi]
          simp only [map_mul, map_pow]
          have hX_i := hX ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩
          rw [hX_i, hX0]
          have hlt : i.1 < m := Finset.mem_range.mp i.2
          have hmi1 : 1 ≤ m - i.1 := by omega
          have hmiN : m - i.1 ≤ N := by omega
          rw [ih (m - i.1) (by omega) hmi1 hmiN]
          have hexp : (x.α 0) ^ (m - i.1) * (x.α 0) ^ (i.1 - 1) =
              (x.α 0) ^ (m - 1) := by
            rw [← pow_add, show m - i.1 + (i.1 - 1) = m - 1 by omega]
          calc
            x.α ⟨i.1, by omega⟩ * (logVec x.α (m - i.1) * (x.α 0) ^ (m - i.1)) *
                (x.α 0) ^ (i.1 - 1)
                = x.α ⟨i.1, by omega⟩ * logVec x.α (m - i.1) *
                    ((x.α 0) ^ (m - i.1) * (x.α 0) ^ (i.1 - 1)) := by ring
            _ = x.α ⟨i.1, by omega⟩ * logVec x.α (m - i.1) * (x.α 0) ^ (m - 1) := by
                rw [hexp]
        · rw [dif_neg hi, dif_neg hi]
          simp
      rw [hsum_eq]
      have hrec := logVec_rec_mul x.α hx0 hm1 hmN
      calc
        (m : R) * x.α ⟨m, by omega⟩ * (x.α 0) ^ (m - 1) -
            (∑ i ∈ (Finset.range m).attach,
              if hi : 0 < i.1 then
                x.α ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ *
                  logVec x.α (m - i.1)
              else 0) * (x.α 0) ^ (m - 1)
            = ((m : R) * x.α ⟨m, by omega⟩ -
              ∑ i ∈ (Finset.range m).attach,
                if hi : 0 < i.1 then
                  x.α ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ *
                    logVec x.α (m - i.1)
                else 0) * (x.α 0) ^ (m - 1) := by ring
        _ = (x.α 0 * logVec x.α m) * (x.α 0) ^ (m - 1) := by rw [hrec]; ring
        _ = logVec x.α m * (x.α 0) ^ m := by
            rw [show m = (m - 1) + 1 by omega, pow_succ,
              show (m - 1) + 1 - 1 = m - 1 by omega]
            ring


private lemma quotient_fraction_algebraicIndependent_div
    {B L : Type*} [Field B] [Field L] [Algebra B L]
    {ι κ : Type*} (P : Ideal (MvPolynomial ι B)) [P.IsPrime]
    (ev : MvPolynomial ι B →ₐ[B] L)
    (hker : P = RingHom.ker ev.toRingHom)
    (f : MvPolynomial ι B)
    (A : κ → MvPolynomial ι B) (e : ℕ)
    (hind : AlgebraicIndependent B (fun j => ev (A j) / ev f ^ e)) :
    AlgebraicIndependent B (fun j =>
      algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P))
        (Ideal.Quotient.mk P (A j)) /
      algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P))
        (Ideal.Quotient.mk P f) ^ e) := by
  classical
  haveI : IsDomain (MvPolynomial ι B) := inferInstance
  haveI : IsDomain (MvPolynomial ι B ⧸ P) := Ideal.Quotient.isDomain P
  let evQ : (MvPolynomial ι B ⧸ P) →ₐ[B] L :=
    Ideal.Quotient.liftₐ P ev (by
      intro q hq
      have hq' : q ∈ RingHom.ker ev.toRingHom := hker ▸ hq
      simpa using RingHom.mem_ker.mp hq')
  have hevQ_apply : ∀ q, evQ (Ideal.Quotient.mk P q) = ev q := by
    intro q
    change (Ideal.Quotient.lift P ev.toRingHom _) (Ideal.Quotient.mk P q) = ev.toRingHom q
    exact Ideal.Quotient.lift_mk (a := q) P ev.toRingHom _
  have hevQ_inj : Function.Injective evQ := by
    intro x y hxy
    have hzero : evQ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (I := P) (x - y)
    have hq0 : evQ (Ideal.Quotient.mk P q) = 0 := by rw [hq]; exact hzero
    have evq0 : ev q = 0 := by simpa [hevQ_apply] using hq0
    have hqmem : q ∈ P := by
      have : q ∈ RingHom.ker ev.toRingHom := RingHom.mem_ker.mpr evq0
      rwa [← hker] at this
    have hmk0 : Ideal.Quotient.mk P q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqmem
    have hsub0 : x - y = 0 := by rw [← hq]; exact hmk0
    exact sub_eq_zero.mp hsub0
  let ψ : FractionRing (MvPolynomial ι B ⧸ P) →ₐ[B] L :=
    IsFractionRing.liftAlgHom (g := evQ) hevQ_inj
  have hψ_alg : ∀ x : MvPolynomial ι B ⧸ P,
      ψ (algebraMap (MvPolynomial ι B ⧸ P)
          (FractionRing (MvPolynomial ι B ⧸ P)) x) = evQ x := by
    intro x
    rw [IsFractionRing.liftAlgHom_apply]
    exact IsFractionRing.lift_algebraMap hevQ_inj x
  have hcomp : AlgebraicIndependent B
      (⇑ψ ∘ fun j => algebraMap (MvPolynomial ι B ⧸ P)
          (FractionRing (MvPolynomial ι B ⧸ P))
          (Ideal.Quotient.mk P (A j)) /
        algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P))
          (Ideal.Quotient.mk P f) ^ e) := by
    have hfun : (⇑ψ ∘ fun j => algebraMap (MvPolynomial ι B ⧸ P)
          (FractionRing (MvPolynomial ι B ⧸ P))
          (Ideal.Quotient.mk P (A j)) /
        algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P))
          (Ideal.Quotient.mk P f) ^ e) = fun j => ev (A j) / ev f ^ e := by
      funext j
      rw [Function.comp_apply, map_div₀, map_pow, hψ_alg, hψ_alg, hevQ_apply, hevQ_apply]
    rw [hfun]
    exact hind
  exact AlgebraicIndependent.of_comp ψ hcomp

/-- The logarithmic coordinates `W_m` of a power series `ω` agree with the truncated vector
`logVec` of its Hasse derivative vector. -/
private lemma logCoord_eq_logVec (ω : PowerSeries K)
    (hω : HahnSeries.ofPowerSeries ℤ K ω ≠ 0) :
    ∀ m : ℕ, m ≤ N →
      logCoord ω m = logVec (fun a : Fin (N + 1) =>
        HahnSeries.ofPowerSeries ℤ K (hasseT a.1 ω)) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmN
    by_cases hm0 : m = 0
    · subst hm0
      unfold logCoord logVec
      rw [Nat.strongRecOn_eq, Nat.strongRecOn_eq]
      simp
    · have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)
      let H : Fin (N + 1) → LaurentSeries K := fun a =>
        HahnSeries.ofPowerSeries ℤ K (hasseT a.1 ω)
      have hcoord_rec : logCoord ω m =
          ((m : K) • HahnSeries.ofPowerSeries ℤ K (hasseT m ω)) /
              HahnSeries.ofPowerSeries ℤ K ω -
            ∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
              (HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) /
                HahnSeries.ofPowerSeries ℤ K ω) * logCoord ω (m - i.1)
            else 0 := by
        unfold logCoord
        rw [Nat.strongRecOn_eq]
        rw [if_neg hm0]
      rw [hcoord_rec, logVec_eq_rec (α := H) hm1 hmN]
      have hsum_congr : (∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
              (HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) /
                HahnSeries.ofPowerSeries ℤ K ω) * logCoord ω (m - i.1)
            else 0) =
          (∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
              (HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) /
                HahnSeries.ofPowerSeries ℤ K ω) * logVec H (m - i.1)
            else 0) := by
        apply Finset.sum_congr rfl
        intro i hi_mem
        have hilt : i.1 < m := Finset.mem_range.mp i.2
        split_ifs with hpos
        · rw [ih (m - i.1) (by omega) (by omega)]
        · rfl
      rw [hsum_congr]
      have hsmul : (m : K) • HahnSeries.ofPowerSeries ℤ K (hasseT m ω) =
          (m : LaurentSeries K) * HahnSeries.ofPowerSeries ℤ K (hasseT m ω) := by
        rw [← HahnSeries.C_mul_eq_smul, HahnSeries.C_eq_algebraMap, map_natCast]
      rw [hsmul]
      have hsum_div : (∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
              (HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) /
                HahnSeries.ofPowerSeries ℤ K ω) * logVec H (m - i.1)
            else 0) =
          (∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
              HahnSeries.ofPowerSeries ℤ K (hasseT i.1 ω) * logVec H (m - i.1)
            else 0) / HahnSeries.ofPowerSeries ℤ K ω := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi_mem
        split_ifs with hpos
        · field_simp [hω]
        · simp
      rw [hsum_div, ← sub_div]
      have hhasse0 : hasseT 0 ω = ω := by
        ext b
        simp [hasseT]
      dsimp [H]
      rw [hhasse0]

set_option synthInstance.maxHeartbeats 1000000 in
/-- T5 (density from `lem:ghost`, D6). No nonzero polynomial over `Λ` vanishes on
`λ(pr_α X(Λ))`. -/
theorem lam_XSet_dense {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u)
    (Q : MvPolynomial (Option (LogIdx (N := N) (ringChar K))) (Lam K))
    (hQ : ∀ x ∈ XSet (Fq := Fq) (N := N) π u, eval (lamCoords (ringChar K) x.α) Q = 0) : Q = 0 := by
  classical
  haveI : Fintype (LogIdx (N := N) (ringChar K)) := by
    dsimp [LogIdx]
    infer_instance
  let Ψ : Pt n N (LaurentSeries K) := PsiPt (Fq := Fq) (N := N) π u
  let P : Ideal (MvPolynomial (Idx n N) (RatFunc K)) := PIdeal (Fq := Fq) (N := N) π u
  let evY : MvPolynomial (Idx n N) (RatFunc K) →ₐ[RatFunc K] LaurentSeries K :=
    MvPolynomial.aeval (R := RatFunc K) Ψ.coords
  have hPker : P = RingHom.ker evY.toRingHom := rfl
  have hPprime : P.IsPrime := by
    rw [hPker]
    exact RingHom.ker_isPrime evY.toRingHom
  haveI : P.IsPrime := hPprime
  let f : MvPolynomial (Idx n N) (RatFunc K) :=
    MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))
  let A : Option (LogIdx (N := N) (ringChar K)) → MvPolynomial (Idx n N) (RatFunc K)
    | none => MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (N + 1)
    | some j => logNumPoly (R := RatFunc K) (n := n) (N := N) j.1.1 *
        MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (N - j.1.1)
  have hhasse0 : ∀ f0 : PowerSeries K, hasseT 0 f0 = f0 := fun f0 => by
    ext b
    simp [hasseT]
  have hΨ0 : Ψ.α 0 ≠ 0 := PsiPt_alpha0_ne_zero (Fq := Fq) (N := N) h.ne u
  have hevYf : evY f = Ψ.α 0 := by
    change (MvPolynomial.aeval (R := RatFunc K) Ψ.coords)
      (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))) = Ψ.α 0
    rw [MvPolynomial.aeval_X]
    rfl
  have hf_eval_ne : evY f ≠ 0 := by
    rw [hevYf]
    exact hΨ0
  have haeval_eval : ∀ (R : MvPolynomial (Idx n N) (RatFunc K)),
      evY R = MvPolynomial.eval Ψ.coords
        (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) R) := by
    intro R
    change (MvPolynomial.aeval (R := RatFunc K) Ψ.coords) R = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  have hlogNum_eval (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
      evY (logNumPoly (R := RatFunc K) (n := n) (N := N) m) =
        logVec Ψ.α m * (Ψ.α 0) ^ m := by
    rw [haeval_eval,
      map_logNumPoly (algebraMap (RatFunc K) (LaurentSeries K)) hm1 hmN]
    exact eval_logNumPoly Ψ hΨ0 hm1 hmN
  let H0 : LaurentSeries K :=
    HahnSeries.ofPowerSeries ℤ K ((carlitzData (Fq := Fq) (K := K)).fSeries π)
  have hH0eq : Ψ.α 0 = H0 := by
    change HahnSeries.ofPowerSeries ℤ K
      (hasseT 0 ((carlitzData (Fq := Fq) (K := K)).fSeries π)) = H0
    rw [hhasse0]
  have hω_ne : (carlitzData (Fq := Fq) (K := K)).fSeries π ≠ 0 := by
    intro h0
    apply hΨ0
    rw [hH0eq]
    simp [H0, h0]
  have hH0ne : H0 ≠ 0 := by
    intro h0
    apply hΨ0
    rw [hH0eq]
    exact h0
  have h_hindL : AlgebraicIndependent (RatFunc K)
      (fun j : Option (LogIdx (N := N) (ringChar K)) => evY (A j) / evY f ^ N) := by
    have hfun : (fun j : Option (LogIdx (N := N) (ringChar K)) =>
          evY (A j) / evY f ^ N) =
        (Option.elim' (HahnSeries.ofPowerSeries ℤ K
            ((carlitzData (Fq := Fq) (K := K)).fSeries π))
          (fun m : LogIdx (N := N) (ringChar K) =>
            logCoord ((carlitzData (Fq := Fq) (K := K)).fSeries π) m.1.1)) := by
      funext j
      cases j with
      | none =>
          rw [Option.elim'_none]
          have hAeval : evY (A none) = (Ψ.α 0) ^ (N + 1) := by
            change evY (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (N + 1)) = _
            rw [map_pow, hevYf]
          rw [hAeval, hevYf, hH0eq]
          rw [pow_succ, mul_comm (H0 ^ N) H0]
          exact mul_div_cancel_right₀ H0 (pow_ne_zero N hH0ne)
      | some j =>
          rw [Option.elim'_some]
          let m := j.1.1
          have hm1 : 1 ≤ m := j.2.1
          have hmN : m ≤ N := by
            have := j.1.2
            omega
          have hlog := hlogNum_eval m hm1 hmN
          have hAeval : evY (A (some j)) =
              (logVec Ψ.α m * (Ψ.α 0) ^ m) * (Ψ.α 0) ^ (N - m) := by
            change evY (logNumPoly (R := RatFunc K) (n := n) (N := N) j.1.1 *
              MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (N - j.1.1)) = _
            rw [map_mul, map_pow, hevYf, hlog]
          rw [hAeval, hevYf, hH0eq]
          have hdiv : ((logVec Ψ.α m * H0 ^ m) * H0 ^ (N - m)) / H0 ^ N =
              logVec Ψ.α m := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN]
            exact mul_div_cancel_right₀ _ (pow_ne_zero N hH0ne)
          rw [hdiv]
          have hbridge := logCoord_eq_logVec (K := K) (N := N)
            ((carlitzData (Fq := Fq) (K := K)).fSeries π) hH0ne m hmN
          exact hbridge.symm
    rw [hfun]
    exact ghost_algebraicIndependent (Fq := Fq) (K := K) π h.ne h.per N
  have hind : AlgebraicIndependent (RatFunc K) (fun j : Option (LogIdx (N := N) (ringChar K)) =>
      algebraMap (MvPolynomial (Idx n N) (RatFunc K) ⧸ P)
        (FractionRing (MvPolynomial (Idx n N) (RatFunc K) ⧸ P))
        (Ideal.Quotient.mk P (A j)) /
      algebraMap (MvPolynomial (Idx n N) (RatFunc K) ⧸ P)
        (FractionRing (MvPolynomial (Idx n N) (RatFunc K) ⧸ P))
        (Ideal.Quotient.mk P f) ^ N) :=
    quotient_fraction_algebraicIndependent_div P evY hPker f A N h_hindL
  have hf_not_mem : f ∉ P := by
    intro hfmem
    have hevy0 : evY f = 0 := by
      have : f ∈ RingHom.ker evY.toRingHom := hPker ▸ hfmem
      exact RingHom.mem_ker.mp this
    exact hf_eval_ne hevy0
  have hQdense : ∀ y : Idx n N → Lam K,
      (∀ q ∈ P, MvPolynomial.aeval y q = 0) →
      MvPolynomial.aeval y f ≠ 0 →
      MvPolynomial.eval (fun j : Option (LogIdx (N := N) (ringChar K)) =>
        MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ N) Q = 0 := by
    intro y hyP hyf
    let x : Pt n N (Lam K) := ⟨fun a => y (none, a), fun i a => y (some i, a)⟩
    have hcoords : x.coords = y := by
      funext idx
      rcases idx with ⟨o, a⟩
      cases o <;> rfl
    have hxalpha : x.α 0 ≠ 0 := by
      have h0 : MvPolynomial.aeval y f ≠ 0 := hyf
      simpa [f, x, MvPolynomial.aeval_X] using h0
    have hxmem : x ∈ XSet (Fq := Fq) (N := N) π u := by
      refine ⟨hxalpha, ?_⟩
      intro q hq
      have hqP : q ∈ P := hq
      have hy0 : MvPolynomial.aeval y q = 0 := hyP q hqP
      rw [hcoords]
      have hmapq : MvPolynomial.map (ratLam (K := K)) q =
          MvPolynomial.map (algebraMap (RatFunc K) (Lam K)) q := rfl
      rw [hmapq]
      have h1 : MvPolynomial.aeval y q =
          MvPolynomial.eval y
            (MvPolynomial.map (algebraMap (RatFunc K) (Lam K)) q) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
      rwa [h1] at hy0
    have hfval : MvPolynomial.aeval y f = x.α 0 := by
      simp [f, x, MvPolynomial.aeval_X]
    have hrat : (fun j : Option (LogIdx (N := N) (ringChar K)) =>
        MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ N) =
        lamCoords (ringChar K) x.α := by
      funext j
      cases j with
      | none =>
          have hAeval : MvPolynomial.aeval y (A none) = (x.α 0) ^ (N + 1) := by
            change MvPolynomial.aeval (R := RatFunc K) y
              (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (N + 1)) = _
            rw [map_pow]
            have hX : MvPolynomial.aeval (R := RatFunc K) y
                (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))) = x.α 0 := by
              simp [x, MvPolynomial.aeval_X]
            rw [hX]
          rw [hAeval, hfval]
          change (x.α 0) ^ (N + 1) / (x.α 0) ^ N = x.α 0
          rw [pow_succ, mul_comm ((x.α 0) ^ N) (x.α 0)]
          exact mul_div_cancel_right₀ (x.α 0) (pow_ne_zero N hxalpha)
      | some j =>
          let m := j.1.1
          have hm1 : 1 ≤ m := j.2.1
          have hmN : m ≤ N := by
            have := j.1.2
            omega
          have hlog : MvPolynomial.aeval y
              (logNumPoly (R := RatFunc K) (n := n) (N := N) m) =
              logVec x.α m * (x.α 0) ^ m := by
            have h1 : MvPolynomial.aeval y (logNumPoly (R := RatFunc K) (n := n) (N := N) m) =
                MvPolynomial.eval y
                  (MvPolynomial.map (algebraMap (RatFunc K) (Lam K))
                    (logNumPoly (R := RatFunc K) (n := n) (N := N) m)) := by
              rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
            rw [h1,
              map_logNumPoly (algebraMap (RatFunc K) (Lam K)) hm1 hmN, ← hcoords]
            exact eval_logNumPoly x hxalpha hm1 hmN
          have hAeval : MvPolynomial.aeval y (A (some j)) =
              (logVec x.α m * (x.α 0) ^ m) * (x.α 0) ^ (N - m) := by
            change MvPolynomial.aeval y
              (logNumPoly (R := RatFunc K) (n := n) (N := N) j.1.1 *
                MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1))) ^ (N - j.1.1)) = _
            rw [map_mul, map_pow]
            have hX : MvPolynomial.aeval (R := RatFunc K) y
                (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))) = x.α 0 := by
              simp [x, MvPolynomial.aeval_X]
            rw [hX, hlog]
          rw [hAeval, hfval]
          change ((logVec x.α m * (x.α 0) ^ m) * (x.α 0) ^ (N - m)) /
              (x.α 0) ^ N = logVec x.α m
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmN]
          exact mul_div_cancel_right₀ _ (pow_ne_zero N hxalpha)
    have hres := hQ x hxmem
    rw [hrat]
    exact hres
  exact dense_image_of_algebraicIndependent (B := RatFunc K) (Λ := Lam K)
    P f hf_not_mem A N hind Q hQdense

/-- T6-1 (Chevalley for points). Let `Λ` be algebraically closed, `Z = Z(I) ∩ {f ≠ 0} ⊆ Λ^ι`
(`ι` finite) and `Φ : Z → Λ^κ` given by `Φ_j = A_j / f^e`. If `Φ(Z)` is Zariski dense, it
contains a nonempty basic open set `{g ≠ 0}`. (Mathlib: `PrimeSpectrum` Chevalley theorem.) -/
theorem image_contains_basicOpen {Λ : Type*} [Field Λ] [IsAlgClosed Λ] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (I : Ideal (MvPolynomial ι Λ)) (f : MvPolynomial ι Λ) (e : ℕ)
    (A : κ → MvPolynomial ι Λ)
    (hdense : ∀ Q : MvPolynomial κ Λ, (∀ y : ι → Λ, (∀ P ∈ I, eval y P = 0) → eval y f ≠ 0 →
      eval (fun j => eval y (A j) / eval y f ^ e) Q = 0) → Q = 0) :
    ∃ g : MvPolynomial κ Λ, g ≠ 0 ∧ ∀ z : κ → Λ, eval z g ≠ 0 →
      ∃ y : ι → Λ, (∀ P ∈ I, eval y P = 0) ∧ eval y f ≠ 0 ∧ (fun j => eval y (A j) / eval y f ^ e) = z := by
  classical
  let I' : Ideal (MvPolynomial (Option ι) Λ) := Ideal.span
    ((rename (R := Λ) some '' (I : Set (MvPolynomial ι Λ))) ∪
      {rename (R := Λ) some f * X none - 1})
  let ψ : MvPolynomial κ Λ →+* MvPolynomial (Option ι) Λ :=
    eval₂Hom (C : Λ →+* _) (fun j => rename (R := Λ) some (A j) * X none ^ e)
  let φ : MvPolynomial κ Λ →+* (MvPolynomial (Option ι) Λ ⧸ I') :=
    (Ideal.Quotient.mk I').comp ψ
  have hcomp : ∀ (y' : Option ι → Λ) (q : MvPolynomial κ Λ),
      eval y' (ψ q) = eval (fun j => eval y' (rename (R := Λ) some (A j) * X none ^ e)) q := by
    intro y' q
    have : (eval y').comp ψ = eval (fun j => eval y' (rename (R := Λ) some (A j) * X none ^ e)) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [ψ]
      · intro j; simp [ψ]
    exact congrArg (fun F => F q) this
  have hev : ∀ (y' : Option ι → Λ) (P : MvPolynomial ι Λ),
      eval y' (rename (R := Λ) some P) = eval (y' ∘ some) P := by
    intro y' P
    simp [eval_rename]
  have hft : φ.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := (C : Λ →+* MvPolynomial κ Λ))
    have : (φ.comp C) = algebraMap Λ (MvPolynomial (Option ι) Λ ⧸ I') := by
      ext a; simp [φ, ψ]; rfl
    rw [this]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hfp : φ.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp hft
  have hT := PrimeSpectrum.isConstructible_range_comap hfp
  -- points of the closed set I'
  have hpt : ∀ y : ι → Λ, (∀ P ∈ I, eval y P = 0) → eval y f ≠ 0 →
      ∃ y' : Option ι → Λ, (∀ p ∈ I', eval y' p = 0) ∧ y' ∘ some = y ∧ y' none = (eval y f)⁻¹ := by
    intro y hyI hyf
    refine ⟨fun o => o.elim (eval y f)⁻¹ y, ?_, rfl, rfl⟩
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      rcases hp with ⟨P, hP, rfl⟩ | hp
      · rw [hev]; exact hyI P hP
      · rw [Set.mem_singleton_iff.mp hp]
        simp only [map_sub, map_mul, hev, eval_X, map_one]
        show eval y f * (eval y f)⁻¹ - 1 = 0
        rw [mul_inv_cancel₀ hyf]; simp
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]
  have hdens : DenseRange (PrimeSpectrum.comap φ) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro q hq
    have hq0 : q = 0 := by
      apply hdense q
      intro y hyI hyf
      obtain ⟨y', hy', h1, h2⟩ := hpt y hyI hyf
      have hmem : ψ q ∈ I' := by
        have : Ideal.Quotient.mk I' (ψ q) = 0 := hq
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      have := hy' _ hmem
      rw [hcomp] at this
      have hF : (fun j => eval y (A j) / eval y f ^ e) =
          fun j => eval y' (rename (R := Λ) some (A j) * X none ^ e) := by
        funext j
        simp only [map_mul, hev, map_pow, eval_X, h1, h2]
        rw [div_eq_mul_inv, inv_pow]
      rw [hF]; exact this
    rw [hq0]; exact zero_mem _
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  have hirr : IsIrreducible (Set.univ : Set (PrimeSpectrum (MvPolynomial κ Λ))) :=
    IrreducibleSpace.isIrreducible_univ _
  have hcl : closure (Set.range (PrimeSpectrum.comap φ)) = Set.univ := hdens.closure_range
  have hsub : (Set.univ : Set (PrimeSpectrum (MvPolynomial κ Λ))) ⊆
      ⋃₀ ((S.image (fun C => closure C.toSet) : Finset _) : Set (Set _)) := by
    intro p _
    have hp : p ∈ closure (⋃ C ∈ (S : Set (PrimeSpectrum.BasicConstructibleSetData
        (MvPolynomial κ Λ))), C.toSet) := by
      have : (⋃ C ∈ (S : Set (PrimeSpectrum.BasicConstructibleSetData
        (MvPolynomial κ Λ))), C.toSet) = Set.range (PrimeSpectrum.comap φ) := hS
      rw [this, hcl]; trivial
    rw [(Finset.finite_toSet S).closure_biUnion] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨C, hC, hpC⟩ := hp
    exact ⟨closure C.toSet, by simpa using ⟨C, hC, rfl⟩, hpC⟩
  obtain ⟨zc, hzc, hzu⟩ := isIrreducible_iff_sUnion_isClosed.mp hirr _ (by
    intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨C, _, rfl⟩ := hz
    exact isClosed_closure) hsub
  simp only [Finset.mem_image] at hzc
  obtain ⟨D, hCS, rfl⟩ := hzc
  have hCuniv : closure D.toSet = Set.univ := Set.univ_subset_iff.mp hzu
  have hCg : ∀ i, D.g i = 0 := by
    intro i
    have h1 : closure D.toSet ⊆ PrimeSpectrum.zeroLocus (Set.range D.g) :=
      closure_minimal (fun p hp => hp.1) (PrimeSpectrum.isClosed_zeroLocus _)
    have h2 : (⟨⊥, inferInstance⟩ : PrimeSpectrum (MvPolynomial κ Λ)) ∈
        PrimeSpectrum.zeroLocus (Set.range D.g) := h1 (by rw [hCuniv]; trivial)
    rw [PrimeSpectrum.mem_zeroLocus] at h2
    exact h2 ⟨i, rfl⟩
  have hCf : D.f ≠ 0 := by
    intro h0
    have : D.toSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun p hp =>
      hp.2 (by rw [PrimeSpectrum.mem_zeroLocus, h0]; simp))
    rw [this, closure_empty] at hCuniv
    exact (Set.empty_ne_univ hCuniv)
  refine ⟨D.f, hCf, fun z hz => ?_⟩
  let mz : PrimeSpectrum (MvPolynomial κ Λ) := ⟨RingHom.ker (eval z), RingHom.ker_isPrime _⟩
  have hmz : mz ∈ D.toSet := by
    refine ⟨?_, ?_⟩
    · rw [PrimeSpectrum.mem_zeroLocus]
      rintro _ ⟨i, rfl⟩
      rw [hCg i]; exact zero_mem _
    · rw [PrimeSpectrum.mem_zeroLocus]
      intro h
      exact hz (h (Set.mem_singleton _))
  have hmz' : mz ∈ Set.range (PrimeSpectrum.comap φ) := by
    rw [← hS]; exact Set.mem_biUnion hCS hmz
  obtain ⟨q, hq⟩ := hmz'
  let 𝔓 : Ideal (MvPolynomial (Option ι) Λ) := q.asIdeal.comap (Ideal.Quotient.mk I')
  have h𝔓 : 𝔓.IsPrime := Ideal.comap_isPrime _ _
  have hI𝔓 : I' ≤ 𝔓 := by
    intro p hp
    show Ideal.Quotient.mk I' p ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact zero_mem _
  have hψ𝔓 : ∀ x, ψ x ∈ 𝔓 ↔ eval z x = 0 := by
    intro x
    have := congrArg (fun r => x ∈ r.asIdeal) hq
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at this
    show φ x ∈ q.asIdeal ↔ _
    rw [this]; show x ∈ RingHom.ker (eval z) ↔ _; rfl
  obtain ⟨𝔪, h𝔪, h𝔓𝔪⟩ := Ideal.exists_le_maximal 𝔓 h𝔓.ne_top
  obtain ⟨y', hy'⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp h𝔪
  have hz𝔪 : ∀ p ∈ 𝔪, eval y' p = 0 := by
    intro p hp
    rw [hy', MvPolynomial.mem_vanishingIdeal_singleton_iff] at hp
    simpa [coe_aeval_eq_eval] using hp
  have hf1 := hz𝔪 _ (h𝔓𝔪 (hI𝔓 (Ideal.subset_span (Or.inr (Set.mem_singleton _)))))
  simp only [map_sub, map_mul, hev, eval_X, map_one] at hf1
  have hfne : eval (y' ∘ some) f ≠ 0 := by
    intro h; rw [h] at hf1; simp at hf1
  have hs : y' none = (eval (y' ∘ some) f)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (by linear_combination hf1)
  refine ⟨y' ∘ some, fun P hP => ?_, hfne, ?_⟩
  · have := hz𝔪 _ (h𝔓𝔪 (hI𝔓 (Ideal.subset_span (Or.inl ⟨P, hP, rfl⟩))))
    rwa [hev] at this
  · funext j
    have h1 : ψ (X j - C (z j)) ∈ 𝔓 := (hψ𝔓 _).mpr (by simp)
    have h2 := hz𝔪 _ (h𝔓𝔪 h1)
    rw [map_sub] at h2
    have h3 : ψ (X j) = rename (R := Λ) some (A j) * X none ^ e := by simp [ψ]
    have h4 : ψ (C (z j)) = C (z j) := by simp [ψ]
    rw [h3, h4] at h2
    simp only [map_sub, map_mul, hev, map_pow, eval_X, eval_C] at h2
    rw [hs] at h2
    show eval (y' ∘ some) (A j) / eval (y' ∘ some) f ^ e = z j
    rw [div_eq_mul_inv, ← inv_pow]
    linear_combination h2

/-- Helper: a nonzero multivariate polynomial over an infinite field has a nonzero value. -/
private lemma exists_eval_ne_zero_of_ne_zero {Λ σ : Type*} [Field Λ] [Infinite Λ]
    {P : MvPolynomial σ Λ} (hP : P ≠ 0) : ∃ y : σ → Λ, eval y P ≠ 0 := by
  by_contra h
  push_neg at h
  exact hP (MvPolynomial.funext (p := P) (q := 0) fun y => by simp [h y])

/-- T6-2a. A subset of `Λ^× ⋉ Λ^n` closed under the semidirect product and inverses and containing
`{g ≠ 0} ∩ {a ≠ 0}` for a nonzero polynomial `g` is everything. -/
theorem semidirect_eq_univ {Λ : Type*} [Field Λ] [IsAlgClosed Λ] {n : ℕ}
    (Γ : Set (Λ × (Fin n → Λ))) (hΓ1 : ∀ x ∈ Γ, x.1 ≠ 0)
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, (x.1 * y.1, fun i => x.2 i + x.1 * y.2 i) ∈ Γ)
    (hinv : ∀ x ∈ Γ, (x.1⁻¹, fun i => -(x.1⁻¹ * x.2 i)) ∈ Γ)
    (g : MvPolynomial (Option (Fin n)) Λ) (hg : g ≠ 0)
    (hopen : ∀ x : Λ × (Fin n → Λ), x.1 ≠ 0 → eval (Option.elim' x.1 x.2) g ≠ 0 → x ∈ Γ) :
    ∀ x : Λ × (Fin n → Λ), x.1 ≠ 0 → x ∈ Γ := by
  classical
  rintro ⟨a, b⟩ ha
  -- the substitution `y ↦ y * x`
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) Λ :=
    Option.elim' (X none * C a) (fun i => X (some i) + X none * C (b i))
  let φ : MvPolynomial (Option (Fin n)) Λ →ₐ[Λ] MvPolynomial (Option (Fin n)) Λ := aeval f
  have hφ_ne : φ g ≠ 0 := by
    intro h0
    let f' : Option (Fin n) → MvPolynomial (Option (Fin n)) Λ :=
      Option.elim' (X none * C a⁻¹) (fun i => X (some i) - X none * C (a⁻¹ * b i))
    let ψ : MvPolynomial (Option (Fin n)) Λ →ₐ[Λ] MvPolynomial (Option (Fin n)) Λ := aeval f'
    have hcomp : ψ.comp φ = AlgHom.id Λ (MvPolynomial (Option (Fin n)) Λ) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      cases o with
      | none =>
        have hφX : φ (X (none : Option (Fin n))) = X none * C a := by simp [φ, f]
        have hψ : ψ (X none * C a) = (X none * C a⁻¹) * C a := by simp [ψ, f']
        rw [hφX, hψ, mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, mul_one]
      | some i =>
        have hφX : φ (X (some i : Option (Fin n))) =
            X (some i) + X none * C (b i) := by simp [φ, f]
        have hψ : ψ (X (some i) + X none * C (b i)) =
            (X (some i) - X none * C (a⁻¹ * b i)) + (X none * C a⁻¹) * C (b i) := by
          simp [ψ, f', map_add, map_mul]
        rw [hφX, hψ, show C (a⁻¹ * b i) = C a⁻¹ * C (b i) by rw [map_mul]]
        ring
    have hleft : Function.LeftInverse ψ φ := fun P => by
      have := congrArg (fun F => F P) hcomp
      simpa [AlgHom.comp_apply] using this
    have hinj : Function.Injective φ := hleft.injective
    exact hg (hinj (by simpa using h0))
  have hP : (X (none : Option (Fin n)) * g * φ g) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero none) hg) hφ_ne
  obtain ⟨y, hyP⟩ := exists_eval_ne_zero_of_ne_zero hP
  have hy_mul : y none * eval y g * eval y (φ g) ≠ 0 := by
    simpa [map_mul] using hyP
  have hy1 : y none ≠ 0 := by
    intro h0; apply hy_mul; simp [h0]
  have hgy : eval y g ≠ 0 := by
    intro h0; apply hy_mul; simp [h0]
  have hφy : eval y (φ g) ≠ 0 := by
    intro h0; apply hy_mul; simp [h0]
  -- the point `y` itself is in the open set, hence in `Γ`
  let ypt : Λ × (Fin n → Λ) := (y none, fun i => y (some i))
  have hy_elim : (Option.elim' ypt.1 ypt.2 : Option (Fin n) → Λ) = y := by
    funext o; cases o <;> rfl
  have hypt_mem : ypt ∈ Γ := by
    apply hopen ypt hy1
    simpa [hy_elim] using hgy
  -- the point `z = y * x` in coordinates
  let zpoly : Option (Fin n) → Λ :=
    Option.elim' (y none * a) (fun i => y (some i) + y none * b i)
  have hφ_eval : eval y (φ g) = eval zpoly g := by
    change eval y (MvPolynomial.aeval f g) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := f)
      (φ := (MvPolynomial.aeval (R := Λ) y)) g
    have h2 : eval y (MvPolynomial.aeval f g) =
        MvPolynomial.aeval (fun o => eval y (f o)) g := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hfun : (fun o => eval y (f o)) = zpoly := by
      funext o
      cases o with
      | none => simp [f, zpoly, eval]
      | some i => simp [f, zpoly, eval]
    rw [hfun]
    exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Λ) (f := zpoly)) g
  have hz1 : y none * a ≠ 0 := mul_ne_zero hy1 ha
  have hzmem : (⟨y none * a, fun i => y (some i) + y none * b i⟩ : Λ × (Fin n → Λ)) ∈ Γ := by
    apply hopen _ hz1
    rw [← hφ_eval]
    exact hφy
  have hyinv_mem : (⟨(y none)⁻¹, fun i => -((y none)⁻¹ * y (some i))⟩ : Λ × (Fin n → Λ)) ∈ Γ :=
    hinv ypt hypt_mem
  have hprod := hmul _ hyinv_mem _ hzmem
  have hxeq : ((y none)⁻¹ * (y none * a),
      fun i => -((y none)⁻¹ * y (some i)) +
        (y none)⁻¹ * (y (some i) + y none * b i)) = (a, b) := by
    rw [Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, inv_mul_cancel₀ hy1, one_mul]
    · funext i
      have hb : (y none)⁻¹ * (y (some i) + y none * b i) =
          (y none)⁻¹ * y (some i) + b i := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hy1, one_mul]
      rw [hb]
      ring
  rwa [hxeq] at hprod

/-- T6-2b. Same for the direct product `Λ^× × Λ^K` (additive second factor). -/
theorem direct_eq_univ {Λ : Type*} [Field Λ] [IsAlgClosed Λ] {κ : Type*} [Fintype κ]
    (Γ : Set (Λ × (κ → Λ))) (hΓ1 : ∀ x ∈ Γ, x.1 ≠ 0)
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, (x.1 * y.1, x.2 + y.2) ∈ Γ)
    (hinv : ∀ x ∈ Γ, (x.1⁻¹, -x.2) ∈ Γ)
    (g : MvPolynomial (Option κ) Λ) (hg : g ≠ 0)
    (hopen : ∀ x : Λ × (κ → Λ), x.1 ≠ 0 → eval (Option.elim' x.1 x.2) g ≠ 0 → x ∈ Γ) :
    ∀ x : Λ × (κ → Λ), x.1 ≠ 0 → x ∈ Γ := by
  classical
  rintro ⟨a, b⟩ ha
  let f : Option κ → MvPolynomial (Option κ) Λ :=
    Option.elim' (X none * C a) (fun j => X (some j) + C (b j))
  let φ : MvPolynomial (Option κ) Λ →ₐ[Λ] MvPolynomial (Option κ) Λ := aeval f
  have hφ_ne : φ g ≠ 0 := by
    intro h0
    let f' : Option κ → MvPolynomial (Option κ) Λ :=
      Option.elim' (X none * C a⁻¹) (fun j => X (some j) - C (b j))
    let ψ : MvPolynomial (Option κ) Λ →ₐ[Λ] MvPolynomial (Option κ) Λ := aeval f'
    have hcomp : ψ.comp φ = AlgHom.id Λ (MvPolynomial (Option κ) Λ) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      cases o with
      | none =>
        have hφX : φ (X (none : Option κ)) = X none * C a := by simp [φ, f]
        have hψ : ψ (X none * C a) = (X none * C a⁻¹) * C a := by simp [ψ, f']
        rw [hφX, hψ, mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, mul_one]
      | some j =>
        have hφX : φ (X (some j : Option κ)) = X (some j) + C (b j) := by simp [φ, f]
        have hψ : ψ (X (some j) + C (b j)) = (X (some j) - C (b j)) + C (b j) := by
          simp [ψ, f', map_add]
        rw [hφX, hψ]
        ring
    have hleft : Function.LeftInverse ψ φ := fun P => by
      have := congrArg (fun F => F P) hcomp
      simpa [AlgHom.comp_apply] using this
    have hinj : Function.Injective φ := hleft.injective
    exact hg (hinj (by simpa using h0))
  have hP : (X (none : Option κ) * g * φ g) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero none) hg) hφ_ne
  obtain ⟨y, hyP⟩ := exists_eval_ne_zero_of_ne_zero hP
  have hy_mul : y none * eval y g * eval y (φ g) ≠ 0 := by
    simpa [map_mul] using hyP
  have hy1 : y none ≠ 0 := by
    intro h0; apply hy_mul; simp [h0]
  have hgy : eval y g ≠ 0 := by
    intro h0; apply hy_mul; simp [h0]
  have hφy : eval y (φ g) ≠ 0 := by
    intro h0; apply hy_mul; simp [h0]
  let ypt : Λ × (κ → Λ) := (y none, fun j => y (some j))
  have hy_elim : (Option.elim' ypt.1 ypt.2 : Option κ → Λ) = y := by
    funext o; cases o <;> rfl
  have hypt_mem : ypt ∈ Γ := by
    apply hopen ypt hy1
    simpa [hy_elim] using hgy
  let zpoly : Option κ → Λ :=
    Option.elim' (y none * a) (fun j => y (some j) + b j)
  have hφ_eval : eval y (φ g) = eval zpoly g := by
    change eval y (MvPolynomial.aeval f g) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := f)
      (φ := (MvPolynomial.aeval (R := Λ) y)) g
    have h2 : eval y (MvPolynomial.aeval f g) =
        MvPolynomial.aeval (fun o => eval y (f o)) g := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hfun : (fun o => eval y (f o)) = zpoly := by
      funext o
      cases o with
      | none => simp [f, zpoly, eval]
      | some j => simp [f, zpoly, eval]
    rw [hfun]
    exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Λ) (f := zpoly)) g
  have hz1 : y none * a ≠ 0 := mul_ne_zero hy1 ha
  have hzmem : (⟨y none * a, fun j => y (some j) + b j⟩ : Λ × (κ → Λ)) ∈ Γ := by
    apply hopen _ hz1
    rw [← hφ_eval]
    exact hφy
  have hyinv_mem : ((y none)⁻¹, -(fun j => y (some j))) ∈ Γ := by
    have h := hinv ypt hypt_mem
    simpa [ypt] using h
  have hprod := hmul _ hyinv_mem _ hzmem
  have hxeq : ((y none)⁻¹ * (y none * a),
      (-(fun j => y (some j))) + (fun j => y (some j) + b j)) = (a, b) := by
    rw [Prod.mk.injEq]
    constructor
    · rw [← mul_assoc, inv_mul_cancel₀ hy1, one_mul]
    · funext j
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
  rwa [hxeq] at hprod

/-- T6-3. Consequences for `G`: `π₀(G) = Λ^× ⋉ Λ^n` and `λ(pr_α G) = λ(U) = Λ^× × Λ^{LogIdx}`
(from T3b, T3c, T4, T5, T6-1, T6-2; `λ` is a homomorphism from truncated units to
`Λ^× × Λ^K`, and onto, by the factorization `∏ (1 - c_d ε^d)`). -/
theorem pi0_GSet_surj {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u)
    (a : Lam K) (ha : a ≠ 0) (b : Fin n → Lam K) :
    ∃ g ∈ GSet (Fq := Fq) (N := N) π u, g.α 0 = a ∧ ∀ i, g.β i 0 = b i := by
  classical
  let ΨΛ := PsiLam (Fq := Fq) (N := N) π u
  let ψ : Lam K × (Fin n → Lam K) := Pt.pi0 ΨΛ
  have hψ1 : ψ.1 ≠ 0 := PsiLam_alpha0_ne_zero (Fq := Fq) h.ne u
  let Γ : Set (Lam K × (Fin n → Lam K)) :=
    { x | x.1 ≠ 0 ∧ ∃ g ∈ GSet (Fq := Fq) (N := N) π u, Pt.pi0 g = x }
  have hΓ1 : ∀ x ∈ Γ, x.1 ≠ 0 := fun x hx => hx.1
  have hsub := GSet_subgroup (Fq := Fq) (N := N) h
  have hmul : ∀ x ∈ Γ, ∀ y ∈ Γ,
      (x.1 * y.1, fun i => x.2 i + x.1 * y.2 i) ∈ Γ := by
    rintro x ⟨hx1, g, hg, rfl⟩ y ⟨hy1, g', hg', rfl⟩
    refine ⟨mul_ne_zero hx1 hy1, g.mul g', hsub.2.1 g hg g' hg', ?_⟩
    rw [Pt.pi0, Pt.pi0, Pt.pi0]
    refine Prod.ext ?_ ?_
    · dsimp [Pt.mul]
      rw [tmul_zero_idx]
    · funext i
      dsimp [Pt.mul]
      rw [tmul_zero_idx]
  have hinv : ∀ x ∈ Γ, (x.1⁻¹, fun i => -(x.1⁻¹ * x.2 i)) ∈ Γ := by
    rintro x ⟨hx1, g, hg, rfl⟩
    obtain ⟨gi, -, hgi1, -⟩ := Pt.exists_inv g (by simpa [Pt.pi0] using hx1)
    have hgiG : gi ∈ GSet (Fq := Fq) (N := N) π u := hsub.2.2 g hg gi hgi1
    refine ⟨inv_ne_zero hx1, gi, hgiG, ?_⟩
    have hα : g.α 0 * gi.α 0 = 1 := by
      have h0 := congr_fun (congr_arg Pt.α hgi1) 0
      simpa [Pt.mul, Pt.one, tmul_zero_idx] using h0
    have hβ : ∀ i, g.β i 0 + g.α 0 * gi.β i 0 = 0 := by
      intro i
      have h0 := congr_fun (congr_fun (congr_arg Pt.β hgi1) i) 0
      simpa [Pt.mul, Pt.one, tmul_zero_idx] using h0
    rw [Pt.pi0, Pt.pi0]
    refine Prod.ext ?_ ?_
    · dsimp
      exact eq_inv_of_mul_eq_one_right hα
    · funext i
      dsimp
      have hxne : g.α 0 ≠ 0 := by
        intro h0; exact hx1 (by simpa [Pt.pi0] using h0)
      have hneg : gi.β i 0 = -(g.α 0)⁻¹ * g.β i 0 := by
        apply mul_left_cancel₀ hxne
        calc
          g.α 0 * gi.β i 0 = -g.β i 0 := by linear_combination hβ i
          _ = g.α 0 * (-(g.α 0)⁻¹ * g.β i 0) := by field_simp [hxne]
      rw [hneg]
      ring
  let I : Ideal (MvPolynomial (Idx n N) (Lam K)) :=
    Ideal.map (MvPolynomial.map (ratLam (K := K))) (PIdeal (Fq := Fq) (N := N) π u)
  let f : MvPolynomial (Idx n N) (Lam K) := X (none, 0)
  let A : Option (Fin n) → MvPolynomial (Idx n N) (Lam K) :=
    fun j => match j with
      | none => X (none, 0)
      | some i => X (some i, 0)
  have hdense : ∀ Q : MvPolynomial (Option (Fin n)) (Lam K),
      (∀ y : Idx n N → Lam K, (∀ P ∈ I, eval y P = 0) → eval y f ≠ 0 →
        eval (fun j => eval y (A j) / eval y f ^ 0) Q = 0) → Q = 0 := by
    intro Q hQ
    refine pi0_XSet_dense (Fq := Fq) (N := N) h Q ?_
    intro x hx
    let y : Idx n N → Lam K := x.coords
    have hyI : ∀ P ∈ I, eval y P = 0 := by
      intro P hP
      let ev : MvPolynomial (Idx n N) (Lam K) →+* Lam K :=
        (MvPolynomial.aeval (R := Lam K) y).toRingHom
      have hle : Ideal.map (MvPolynomial.map (ratLam (K := K)))
          (PIdeal (Fq := Fq) (N := N) π u) ≤ RingHom.ker ev := by
        rw [Ideal.map_le_iff_le_comap]
        intro R hR
        change ev (MvPolynomial.map (ratLam (K := K)) R) = 0
        have h0 := hx.2 R hR
        simpa [ev, y, MvPolynomial.aeval_eq_eval] using h0
      have h0 := RingHom.mem_ker.mp (hle (by simpa [I] using hP))
      simpa [ev, MvPolynomial.aeval_eq_eval] using h0
    have hyf : eval y f ≠ 0 := by
      simpa [y, f, Pt.coords] using hx.1
    have hrat : (fun j => eval y (A j) / eval y f ^ 0) = pi0Coords x := by
      funext j
      cases j with
      | none =>
          simp [A, f, Pi.zero_apply, pi0Coords, Pt.coords, y]
      | some i =>
          simp [A, f, Pi.zero_apply, pi0Coords, Pt.coords, y]
    have hres := hQ y hyI hyf
    rw [hrat] at hres
    exact hres
  obtain ⟨gpol, hgne, hopen_poly⟩ :=
    image_contains_basicOpen (Λ := Lam K) I f 0 A hdense
  have hX_of_z : ∀ z : Option (Fin n) → Lam K, eval z gpol ≠ 0 →
      ∃ x ∈ XSet (Fq := Fq) (N := N) π u, Pt.pi0 x = (z none, fun i => z (some i)) := by
    intro z hz
    obtain ⟨y, hyI, hyf, hmap⟩ := hopen_poly z hz
    let xy : Pt n N (Lam K) := ⟨fun a => y (none, a), fun i a => y (some i, a)⟩
    have hcoords : xy.coords = y := by
      funext idx
      rcases idx with ⟨o, a⟩
      cases o <;> rfl
    have hxyX : xy ∈ XSet (Fq := Fq) (N := N) π u := by
      refine ⟨?_, fun P hP => ?_⟩
      · have hf0 : eval y f ≠ 0 := hyf
        simpa [f, xy, Pt.coords] using hf0
      · have hmem : MvPolynomial.map (ratLam (K := K)) P ∈ I :=
          Ideal.mem_map_of_mem _ hP
        have h0 := hyI _ hmem
        rw [hcoords]
        exact h0
    have hrat : (fun j => eval y (A j) / eval y f ^ 0) =
        Option.elim' (xy.α 0) (fun i => xy.β i 0) := by
      funext j
      cases j with
      | none => simp [A, f, xy, Pt.coords]
      | some i => simp [A, f, xy, Pt.coords]
    rw [hrat] at hmap
    refine ⟨xy, hxyX, ?_⟩
    rw [Pt.pi0]
    refine Prod.ext ?_ ?_
    · simpa using congrFun hmap none
    · funext i
      simpa using congrFun hmap (some i)
  let fsub : Option (Fin n) → MvPolynomial (Option (Fin n)) (Lam K) :=
    Option.elim' (X none * C ψ.1) (fun i => C (ψ.2 i) + X (some i) * C ψ.1)
  let g0 : MvPolynomial (Option (Fin n)) (Lam K) := MvPolynomial.aeval fsub gpol
  have hg0 : g0 ≠ 0 := by
    intro h0
    let finv : Option (Fin n) → MvPolynomial (Option (Fin n)) (Lam K) :=
      Option.elim' (X none * C ψ.1⁻¹)
        (fun i => (X (some i) - C (ψ.2 i)) * C ψ.1⁻¹)
    let ψalg : MvPolynomial (Option (Fin n)) (Lam K) →ₐ[Lam K]
        MvPolynomial (Option (Fin n)) (Lam K) := MvPolynomial.aeval finv
    have hcomp : ψalg.comp (MvPolynomial.aeval fsub) =
        AlgHom.id (Lam K) (MvPolynomial (Option (Fin n)) (Lam K)) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      cases o with
      | none =>
          change ψalg (MvPolynomial.aeval fsub (X none)) = X none
          rw [MvPolynomial.aeval_X]
          change ψalg (X none * C ψ.1) = X none
          rw [map_mul, show ψalg (X none) = finv none from MvPolynomial.aeval_X _ _]
          rw [show ψalg (C ψ.1) = C ψ.1 from MvPolynomial.aeval_C _ _]
          rw [show finv none = X none * C ψ.1⁻¹ from rfl]
          rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hψ1, map_one, mul_one]
      | some i =>
          change ψalg (MvPolynomial.aeval fsub (X (some i))) = X (some i)
          rw [MvPolynomial.aeval_X]
          change ψalg (C (ψ.2 i) + X (some i) * C ψ.1) = X (some i)
          rw [map_add, map_mul, show ψalg (X (some i)) = finv (some i) from MvPolynomial.aeval_X _ _,
            show ψalg (C (ψ.2 i)) = C (ψ.2 i) from MvPolynomial.aeval_C _ _,
            show ψalg (C ψ.1) = C ψ.1 from MvPolynomial.aeval_C _ _]
          rw [show finv (some i) = (X (some i) - C (ψ.2 i)) * C ψ.1⁻¹ from rfl]
          rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hψ1, map_one, mul_one]
          ring
    have hinj : Function.Injective (MvPolynomial.aeval (R := Lam K) fsub) := by
      have hleft : Function.LeftInverse ψalg (MvPolynomial.aeval (R := Lam K) fsub) := fun P => by
        have := congrArg (fun F => F P) hcomp
        simpa [AlgHom.comp_apply] using this
      exact hleft.injective
    exact hgne (hinj (by simpa [g0] using h0))
  have h_eval_g0 : ∀ x : Lam K × (Fin n → Lam K),
      eval (Option.elim' x.1 x.2) g0 =
        eval (Option.elim' (ψ.1 * x.1) (fun i => ψ.2 i + ψ.1 * x.2 i)) gpol := by
    intro x
    change eval (Option.elim' x.1 x.2) (MvPolynomial.aeval fsub gpol) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := fsub)
      (φ := MvPolynomial.aeval (R := Lam K) (Option.elim' x.1 x.2)) gpol
    have h2 : eval (Option.elim' x.1 x.2) (MvPolynomial.aeval fsub gpol) =
        MvPolynomial.aeval (fun o => eval (Option.elim' x.1 x.2) (fsub o)) gpol := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hzfun : (fun o => eval (Option.elim' x.1 x.2) (fsub o)) =
        Option.elim' (ψ.1 * x.1) (fun i => ψ.2 i + ψ.1 * x.2 i) := by
      funext o
      cases o with
      | none => simp [fsub, mul_comm]
      | some i => simp [fsub, mul_comm]
    have h3 : MvPolynomial.aeval (fun o => eval (Option.elim' x.1 x.2) (fsub o)) gpol =
        eval (Option.elim' (ψ.1 * x.1) (fun i => ψ.2 i + ψ.1 * x.2 i)) gpol := by
      rw [hzfun]
      exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Lam K)
        (f := Option.elim' (ψ.1 * x.1) (fun i => ψ.2 i + ψ.1 * x.2 i))) gpol
    exact h3
  have hopen : ∀ x : Lam K × (Fin n → Lam K), x.1 ≠ 0 →
      eval (Option.elim' x.1 x.2) g0 ≠ 0 → x ∈ Γ := by
    intro x hx1 hgx
    let z : Option (Fin n) → Lam K :=
      Option.elim' (ψ.1 * x.1) (fun i => ψ.2 i + ψ.1 * x.2 i)
    have hz : eval z gpol ≠ 0 := by
      rw [← h_eval_g0 x]
      exact hgx
    obtain ⟨xy, hxyX, hpi0xy⟩ := hX_of_z z hz
    have hz1 : z none ≠ 0 := by
      simp only [z, Option.elim']; exact mul_ne_zero hψ1 hx1
    have hmem : ∃ g ∈ GSet (Fq := Fq) (N := N) π u, ΨΛ.mul g = xy := by
      have hXeq := hxyX
      rw [XSet_eq (Fq := Fq) (N := N) h] at hXeq
      exact hXeq
    obtain ⟨g, hgG, hgxy⟩ := hmem
    have hpi0_mul : Pt.pi0 (ΨΛ.mul g) =
        (ψ.1 * x.1, fun i => ψ.2 i + ψ.1 * x.2 i) := by
      rw [hgxy, hpi0xy]
      refine Prod.ext ?_ ?_
      · simp [z]
      · funext i
        simp [z]
    have h1 : ψ.1 * g.α 0 = ψ.1 * x.1 := by
      have := congrArg Prod.fst hpi0_mul
      dsimp [Pt.pi0, Pt.mul, ψ, Pt.pi0] at this ⊢
      rw [tmul_zero_idx] at this
      exact this
    have h2 : ∀ i, ψ.2 i + ψ.1 * g.β i 0 = ψ.2 i + ψ.1 * x.2 i := by
      intro i
      have := congrFun (congrArg Prod.snd hpi0_mul) i
      dsimp [Pt.pi0, Pt.mul, ψ, Pt.pi0] at this ⊢
      rw [tmul_zero_idx] at this
      exact this
    have hgα : g.α 0 = x.1 := mul_left_cancel₀ hψ1 h1
    have hgβ : ∀ i, g.β i 0 = x.2 i := by
      intro i
      have := add_left_cancel (h2 i)
      exact mul_left_cancel₀ hψ1 this
    refine ⟨hx1, g, hgG, ?_⟩
    rw [Pt.pi0]
    exact Prod.ext hgα (funext hgβ)
  have hall := semidirect_eq_univ (Λ := Lam K) Γ hΓ1 hmul hinv g0 hg0 hopen
  have hab : (a, b) ∈ Γ := hall (a, b) ha
  obtain ⟨-, g, hgG, hpi0g⟩ := hab
  rw [Pt.pi0] at hpi0g
  refine ⟨g, hgG, ?_, ?_⟩
  · exact congrArg Prod.fst hpi0g
  · intro i
    exact congrFun (congrArg Prod.snd hpi0g) i


/-- Helper for DT7a: encode a truncated vector as a polynomial of degree at most `N`. -/
private noncomputable def polyTrunc {R : Type*} [CommRing R] (α : Fin (N + 1) → R) : Polynomial R :=
  ∑ a : Fin (N + 1), Polynomial.C (α a) * Polynomial.X ^ (a.1)

private lemma coeff_polyTrunc {R : Type*} [CommRing R] (α : Fin (N + 1) → R)
    {m : ℕ} (hm : m ≤ N) :
    (polyTrunc α).coeff m = α ⟨m, by omega⟩ := by
  classical
  unfold polyTrunc
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (N + 1))]
  · rw [Polynomial.coeff_C_mul_X_pow]
    simp
  · intro a _ hane
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : m ≠ a.1 := fun h => hane (Fin.ext h.symm)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma tmul_eq_sum_range {R : Type*} [CommRing R] (α β : Fin (N + 1) → R)
    {m : ℕ} (hm : m ≤ N) :
    tmul α β ⟨m, by omega⟩ =
      ∑ i : Fin (m + 1),
        α ⟨i.1, by have := i.2; omega⟩ * β ⟨m - i.1, by have := i.2; omega⟩ := by
  classical
  unfold tmul
  have h1 : (∑ c : Fin (N + 1),
      if c.1 ≤ m then α c * β ⟨m - c.1, by omega⟩ else 0) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => c.1 ≤ m),
        α c * β ⟨m - c.1, by omega⟩ := by
    rw [Finset.sum_filter]
  rw [h1]
  symm
  refine Finset.sum_bij
    (fun i _ => (⟨i.1, by have := i.2; omega⟩ : Fin (N + 1))) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.2; omega
  · intro i₁ _ i₂ _ heq
    apply Fin.ext
    simpa using congr_arg (fun z : Fin (N + 1) => z.1) heq
  · intro c hc
    have hc' : c.1 ≤ m := (Finset.mem_filter.mp hc).2
    refine ⟨⟨c.1, Nat.lt_succ_of_le hc'⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext; rfl
  · intro i _
    congr 2 <;> (apply Fin.ext; dsimp; omega)

private lemma poly_mul_coeff_eq_tmul {R : Type*} [CommRing R] (P Q : Polynomial R)
    {m : ℕ} (hm : m ≤ N) :
    (P * Q).coeff m =
      tmul (fun a : Fin (N + 1) => P.coeff a.1)
        (fun a : Fin (N + 1) => Q.coeff a.1) ⟨m, by omega⟩ := by
  classical
  rw [Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j)]
  rw [tmul_eq_sum_range (α := fun a : Fin (N + 1) => P.coeff a.1)
    (β := fun a : Fin (N + 1) => Q.coeff a.1) hm]
  have hrange : (∑ i ∈ Finset.range (m + 1), P.coeff i * Q.coeff (m - i)) =
      ∑ i : Fin (m + 1), P.coeff i.1 * Q.coeff (m - i.1) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.mem_range.mp hi]
  rw [hrange]

private lemma coeff_polyTrunc_mul {R : Type*} [CommRing R] (α β : Fin (N + 1) → R)
    {m : ℕ} (hm : m ≤ N) :
    (polyTrunc α * polyTrunc β).coeff m = tmul α β ⟨m, by omega⟩ := by
  rw [poly_mul_coeff_eq_tmul _ _ hm]
  congr 1
  · funext a
    exact coeff_polyTrunc α (by omega)
  · funext a
    exact coeff_polyTrunc β (by omega)

private lemma polyTrunc_pow_coeff {R : Type*} [CommRing R] (α : Fin (N + 1) → R) (k : ℕ)
    {m : ℕ} (hm : m ≤ N) :
    ((polyTrunc α) ^ k).coeff m = truncPow α k ⟨m, by omega⟩ := by
  induction k generalizing m with
  | zero =>
      rw [pow_zero, Polynomial.coeff_one]
      simp [truncPow]
  | succ k ih =>
      have hpow : ((polyTrunc α) ^ (k + 1)).coeff m =
          tmul (fun a : Fin (N + 1) => ((polyTrunc α) ^ k).coeff a.1)
            (fun a : Fin (N + 1) => (polyTrunc α).coeff a.1) ⟨m, by omega⟩ := by
        rw [pow_succ]
        exact poly_mul_coeff_eq_tmul _ _ hm
      rw [hpow]
      have h1 : (fun a : Fin (N + 1) => ((polyTrunc α) ^ k).coeff a.1) = truncPow α k := by
        funext a
        exact ih (by have := a.2; omega)
      have h2 : (fun a : Fin (N + 1) => (polyTrunc α).coeff a.1) = α := by
        funext a
        exact coeff_polyTrunc α (by have := a.2; omega)
      rw [h1, h2, tmul_comm, truncPow]

private lemma coeff_polyTrunc_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (α : Fin (N + 1) → R) {m : ℕ} (hm : m ≤ N) :
    ((polyTrunc α) ^ p).coeff m =
      if h : p ∣ m then (α ⟨m / p, by have := Nat.div_le_self m p; omega⟩) ^ p else 0 := by
  classical
  unfold polyTrunc
  rw [sum_pow_char]
  have hterm : ∀ a : Fin (N + 1),
      (Polynomial.C (α a) * Polynomial.X ^ (a.1) : Polynomial R) ^ p =
        Polynomial.C ((α a) ^ p) * Polynomial.X ^ (a.1 * p) := by
    intro a
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul]
  simp_rw [hterm]
  rw [Polynomial.finsetSum_coeff]
  by_cases hdiv : p ∣ m
  · rw [dif_pos hdiv]
    rw [Finset.sum_eq_single (⟨m / p, by have := Nat.div_le_self m p; omega⟩ : Fin (N + 1))]
    · rw [Polynomial.coeff_C_mul_X_pow]
      have hmul : m / p * p = m := Nat.div_mul_cancel hdiv
      simp [hmul]
    · intro a _ hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne' : m ≠ a.1 * p := by
        intro h
        apply hne
        apply Fin.ext
        have : a.1 = m / p := by
          have := congr_arg (fun x => x / p) h
          simpa [Nat.mul_div_cancel _ (Fact.out : p.Prime).pos] using this.symm
        exact this
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hdiv]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : m ≠ a.1 * p := by
      intro h
      exact hdiv ⟨a.1, by rw [mul_comm]; exact h⟩
    simp [hne]

private lemma truncPow_prime {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (α : Fin (N + 1) → R) {m : ℕ} (hm : m ≤ N) :
    truncPow α p ⟨m, by omega⟩ =
      if h : p ∣ m then (α ⟨m / p, by have := Nat.div_le_self m p; omega⟩) ^ p else 0 := by
  rw [← polyTrunc_pow_coeff α p hm]
  exact coeff_polyTrunc_pow_char p α hm

private lemma truncPow_add {R : Type*} [CommRing R] (α : Fin (N + 1) → R) (m k : ℕ) :
    truncPow α (m + k) = tmul (truncPow α m) (truncPow α k) := by
  induction k with
  | zero =>
      rw [add_zero, truncPow]
      exact (tmul_one _).symm
  | succ k ih =>
      calc truncPow α (m + (k + 1))
          = truncPow α ((m + k) + 1) := by rw [Nat.add_assoc]
        _ = tmul α (truncPow α (m + k)) := rfl
        _ = tmul α (tmul (truncPow α m) (truncPow α k)) := by rw [ih]
        _ = tmul (tmul α (truncPow α m)) (truncPow α k) := (tmul_assoc _ _ _).symm
        _ = tmul (tmul (truncPow α m) α) (truncPow α k) := by
            rw [tmul_comm α (truncPow α m)]
        _ = tmul (truncPow α m) (tmul α (truncPow α k)) := tmul_assoc _ _ _
        _ = tmul (truncPow α m) (truncPow α (k + 1)) := rfl

private lemma truncPow_tmul {R : Type*} [CommRing R] (α β : Fin (N + 1) → R) (k : ℕ) :
    truncPow (tmul α β) k = tmul (truncPow α k) (truncPow β k) := by
  induction k with
  | zero =>
      rw [truncPow, truncPow, truncPow]
      symm
      rw [one_tmul]
  | succ k ih =>
      rw [truncPow, ih, truncPow, truncPow]
      calc tmul (tmul α β) (tmul (truncPow α k) (truncPow β k))
          = tmul α (tmul β (tmul (truncPow α k) (truncPow β k))) := by rw [tmul_assoc]
        _ = tmul α (tmul (truncPow α k) (tmul β (truncPow β k))) := by
            congr 1
            rw [← tmul_assoc, tmul_comm β (truncPow α k), tmul_assoc]
        _ = tmul (tmul α (truncPow α k)) (tmul β (truncPow β k)) := by
            rw [tmul_assoc]

private lemma truncPow_truncPow {R : Type*} [CommRing R] (α : Fin (N + 1) → R) (m k : ℕ) :
    truncPow (truncPow α m) k = truncPow α (m * k) := by
  induction k with
  | zero =>
      simp [truncPow]
  | succ k ih =>
      rw [truncPow, ih]
      have hmul : m * (k + 1) = m + m * k := by ring
      rw [hmul, truncPow_add]

private lemma truncPow_pow_char_apply {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (α : Fin (N + 1) → R) :
    ∀ a : ℕ,
      truncPow α (p ^ a) ⟨0, Nat.succ_pos N⟩ = (α ⟨0, Nat.succ_pos N⟩) ^ (p ^ a) ∧
      ∀ {m : ℕ} (hm : m ≤ N), 0 < m → m < p ^ a →
        truncPow α (p ^ a) ⟨m, by omega⟩ = 0 := by
  intro a
  induction a with
  | zero =>
      refine ⟨?_, ?_⟩
      · rw [pow_zero, pow_one]
        have h1 : truncPow α 1 = α := by
          change tmul α (truncPow α 0) = α
          exact tmul_one α
        rw [h1]
      · intro m hm hpos hlt
        rw [pow_zero] at hlt
        omega
  | succ a ih =>
      have hppos : 0 < p := (Fact.out : p.Prime).pos
      refine ⟨?_, ?_⟩
      · have hstep : truncPow α (p ^ (a + 1)) ⟨0, Nat.succ_pos N⟩ =
            truncPow (truncPow α (p ^ a)) p ⟨0, Nat.succ_pos N⟩ := by
          rw [pow_succ, ← truncPow_truncPow]
        rw [hstep, truncPow_prime p (truncPow α (p ^ a)) (Nat.zero_le N)]
        rw [dif_pos (dvd_zero p)]
        have hidx : (⟨0 / p, by rw [Nat.zero_div]; omega⟩ : Fin (N + 1)) =
            ⟨0, Nat.succ_pos N⟩ := by
          apply Fin.ext; simp
        rw [hidx]
        change (truncPow α (p ^ a) ⟨0, Nat.succ_pos N⟩) ^ p = _
        rw [ih.1, ← pow_mul, ← pow_succ]
      · intro m hm hpos hlt
        have hstep : truncPow α (p ^ (a + 1)) ⟨m, by omega⟩ =
            truncPow (truncPow α (p ^ a)) p ⟨m, by omega⟩ := by
          rw [pow_succ, ← truncPow_truncPow]
        rw [hstep, truncPow_prime p (truncPow α (p ^ a)) hm]
        by_cases hdiv : p ∣ m
        · rw [dif_pos hdiv]
          obtain ⟨q, hq⟩ := hdiv
          have hqpos : 0 < q := by
            have : 0 < p * q := by rw [← hq]; exact hpos
            exact Nat.pos_of_mul_pos_left this
          have hq_le_m : q ≤ m := by
            rw [hq]
            exact Nat.le_mul_of_pos_left q hppos
          have hqN : q ≤ N := le_trans hq_le_m hm
          have hlt' : m < p * p ^ a := by
            calc m < p ^ (a + 1) := hlt
              _ = p ^ a * p := by rw [pow_succ]
              _ = p * p ^ a := by rw [mul_comm]
          have hq_lt : q < p ^ a := by
            have : p * q < p * p ^ a := by rw [← hq]; exact hlt'
            exact Nat.lt_of_mul_lt_mul_left this
          have hmp : m / p = q := by
            rw [hq, Nat.mul_div_cancel_left q hppos]
          have hqzero : truncPow α (p ^ a) ⟨q, by omega⟩ = 0 := ih.2 hqN hqpos hq_lt
          have hidx : (⟨m / p, by have := Nat.div_le_self m p; omega⟩ : Fin (N + 1)) =
              ⟨q, by omega⟩ := by
            apply Fin.ext; exact hmp
          rw [hidx, hqzero, zero_pow hppos.ne']
        · rw [dif_neg hdiv]

private lemma sum_fin_pred_eq_attach {Λ : Type*} [AddCommMonoid Λ] (m : ℕ) (f : Fin m → Λ) :
    (∑ j : Fin (m - 1), f ⟨j.1 + 1, by have := j.2; omega⟩) =
      ∑ i ∈ (Finset.range m).attach, if hi : 0 < i.1 then
        f ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ else 0 := by
  classical
  simp_rw [dite_eq_ite]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ =>
    (⟨j.1 + 1, Finset.mem_range.mpr (by have := j.2; omega)⟩ :
      {i : ℕ // i ∈ Finset.range m})) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_attach]
    exact ⟨trivial, Nat.succ_pos j.1⟩
  · intro j₁ _ j₂ _ heq
    apply Fin.ext
    have := congr_arg (fun x : {i : ℕ // i ∈ Finset.range m} => x.1) heq
    dsimp at this
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_attach] at hi
    have hmem : i.1 ∈ Finset.range m := i.2
    have hpos : 0 < i.1 := hi.2
    refine ⟨⟨i.1 - 1, by have := Finset.mem_range.mp hmem; omega⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    dsimp
    omega
  · intro j _
    apply congr_arg f
    apply Fin.ext
    rfl

private lemma logVec_rec_mul_fin {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ)
    (hα0 : α 0 ≠ 0) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m : Λ) * α ⟨m, by omega⟩ =
      α 0 * logVec α m +
        ∑ j : Fin (m - 1),
          α ⟨j.1 + 1, by have := j.2; omega⟩ * logVec α (m - (j.1 + 1)) := by
  rw [logVec_rec_mul α hα0 hm1 hmN]
  congr 1
  exact (sum_fin_pred_eq_attach m
    (fun i : Fin m => α ⟨i.1, by have := i.2; omega⟩ * logVec α (m - i.1))).symm

private noncomputable def truncSeries {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ) :
    PowerSeries Λ :=
  (polyTrunc α : PowerSeries Λ)

private lemma coeff_truncSeries {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ) {m : ℕ}
    (hm : m ≤ N) :
    PowerSeries.coeff m (truncSeries α) = α ⟨m, by omega⟩ := by
  unfold truncSeries
  rw [Polynomial.coeff_coe]
  exact coeff_polyTrunc α hm

private lemma constantCoeff_truncSeries {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ) :
    PowerSeries.constantCoeff (truncSeries α) = α 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_truncSeries α (Nat.zero_le N)

private noncomputable def logSeries {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ) :
    PowerSeries Λ :=
  PowerSeries.X * PowerSeries.derivative (truncSeries α) * (truncSeries α)⁻¹

private lemma coeff_zero_logSeries {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ) :
    PowerSeries.coeff 0 (logSeries α) = 0 := by
  unfold logSeries
  rw [mul_assoc, PowerSeries.coeff_zero_X_mul]

private lemma coeff_truncSeries_mul {Λ : Type*} [Field Λ] (α β : Fin (N + 1) → Λ)
    {m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (truncSeries α * truncSeries β) = tmul α β ⟨m, by omega⟩ := by
  unfold truncSeries
  rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
  exact coeff_polyTrunc_mul α β hm

private lemma coeff_mul_congr {Λ : Type*} [Field Λ] (U V W Z : PowerSeries Λ)
    {m : ℕ}
    (hU : ∀ n ≤ m, PowerSeries.coeff n U = PowerSeries.coeff n V)
    (hW : ∀ n ≤ m, PowerSeries.coeff n W = PowerSeries.coeff n Z) :
    PowerSeries.coeff m (U * W) = PowerSeries.coeff m (V * Z) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i U * PowerSeries.coeff j W)]
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i V * PowerSeries.coeff j Z)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hU i him, hW (m - i) (by omega)]

private lemma coeff_inv_congr {Λ : Type*} [Field Λ] (U V : PowerSeries Λ)
    (h0 : PowerSeries.constantCoeff U = PowerSeries.constantCoeff V)
    (hU : ∀ n ≤ N, PowerSeries.coeff n U = PowerSeries.coeff n V) :
    ∀ m ≤ N, PowerSeries.coeff m U⁻¹ = PowerSeries.coeff m V⁻¹ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv]
      by_cases hm0 : m = 0
      · subst hm0
        simp [h0]
      · rw [if_neg hm0, if_neg hm0]
        rw [h0]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxsum : x.1 + x.2 = m := by simpa using hx
        have hx1 : x.1 ≤ N := by omega
        have hx2 : x.2 ≤ N := by omega
        by_cases hlt : x.2 < m
        · rw [if_pos hlt, if_pos hlt, hU x.1 hx1, ih x.2 (by omega) hx2]
        · rw [if_neg hlt, if_neg hlt]

private lemma truncSeries_mul_inv {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ)
    (hα0 : α 0 ≠ 0) :
    truncSeries α * (truncSeries α)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [constantCoeff_truncSeries]
  exact hα0

private lemma truncSeries_mul_logSeries {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ)
    (hα0 : α 0 ≠ 0) :
    truncSeries α * logSeries α =
      PowerSeries.X * PowerSeries.derivative (truncSeries α) := by
  unfold logSeries
  have h := truncSeries_mul_inv α hα0
  calc truncSeries α * (PowerSeries.X * PowerSeries.derivative (truncSeries α) *
        (truncSeries α)⁻¹)
      = (truncSeries α * (truncSeries α)⁻¹) *
          (PowerSeries.X * PowerSeries.derivative (truncSeries α)) := by ring
    _ = PowerSeries.X * PowerSeries.derivative (truncSeries α) := by rw [h, one_mul]

private lemma coeff_logSeries_eq_logVec {Λ : Type*} [Field Λ] (α : Fin (N + 1) → Λ)
    (hα0 : α 0 ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      PowerSeries.coeff m (logSeries α) = logVec α m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm1 hmN
      have hAL := congr_arg (fun f => PowerSeries.coeff m f)
        (truncSeries_mul_logSeries α hα0)
      rw [PowerSeries.coeff_mul] at hAL
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (truncSeries α) *
          PowerSeries.coeff j (logSeries α))] at hAL
      rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative] at hAL
      have hsucc : m - 1 + 1 = m := by omega
      rw [hsucc, coeff_truncSeries α hmN] at hAL
      have hALrhs : α ⟨m, by omega⟩ * (((m - 1 : ℕ) : Λ) + 1) =
          (m : Λ) * α ⟨m, by omega⟩ := by
        have hcast : (((m - 1 : ℕ) : Λ) + 1) = (m : Λ) := by
          have h := congrArg (Nat.cast (R := Λ)) (Nat.sub_add_cancel hm1)
          simpa [Nat.cast_add] using h
        rw [hcast, mul_comm]
      rw [hALrhs] at hAL
      -- drop the last term i = m
      rw [Finset.sum_range_succ] at hAL
      have hlast : PowerSeries.coeff m (truncSeries α) *
          PowerSeries.coeff (m - m) (logSeries α) = 0 := by
        rw [Nat.sub_self, coeff_zero_logSeries, mul_zero]
      rw [hlast, add_zero] at hAL
      -- split off i = 0 and pass to Fin (m - 1)
      have hstep : (∑ i ∈ Finset.range m, PowerSeries.coeff i (truncSeries α) *
            PowerSeries.coeff (m - i) (logSeries α)) =
          α 0 * PowerSeries.coeff m (logSeries α) +
            ∑ j : Fin (m - 1),
              α ⟨j.1 + 1, by have := j.2; omega⟩ *
                PowerSeries.coeff (m - (j.1 + 1)) (logSeries α) := by
        have hsplit : (∑ i ∈ Finset.range m, PowerSeries.coeff i (truncSeries α) *
              PowerSeries.coeff (m - i) (logSeries α)) =
            PowerSeries.coeff 0 (truncSeries α) * PowerSeries.coeff m (logSeries α) +
              ∑ i ∈ Finset.range (m - 1),
                PowerSeries.coeff (i + 1) (truncSeries α) *
                  PowerSeries.coeff (m - (i + 1)) (logSeries α) := by
          have hrange : Finset.range m = Finset.range ((m - 1) + 1) := by
            rw [Nat.sub_add_cancel hm1]
          rw [hrange, Finset.sum_range_succ']
          simp only [Nat.sub_zero]
          ring
        rw [hsplit, coeff_truncSeries α (Nat.zero_le N)]
        congr 1
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < m - 1 := Finset.mem_range.mp hj
        simp only [hjlt, dif_pos]
        rw [coeff_truncSeries α (by omega)]
      rw [hstep] at hAL
      have hrec := logVec_rec_mul_fin α hα0 hm1 hmN
      have hsum : (∑ j : Fin (m - 1),
            α ⟨j.1 + 1, by have := j.2; omega⟩ *
              PowerSeries.coeff (m - (j.1 + 1)) (logSeries α)) =
          ∑ j : Fin (m - 1),
            α ⟨j.1 + 1, by have := j.2; omega⟩ *
              logVec α (m - (j.1 + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih (m - (j.1 + 1)) (by have := j.2; omega) (by have := j.2; omega) (by omega)]
      rw [hsum] at hAL
      have hcancel : α 0 * PowerSeries.coeff m (logSeries α) =
          α 0 * logVec α m := by
        apply add_right_cancel (b := ∑ j : Fin (m - 1),
            α ⟨j.1 + 1, by have := j.2; omega⟩ * logVec α (m - (j.1 + 1)))
        rw [hAL, hrec]
      exact mul_left_cancel₀ hα0 hcancel

private lemma logVec_one {Λ : Type*} [Field Λ] :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      logVec (fun a : Fin (N + 1) => if a.1 = 0 then (1 : Λ) else 0) m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm1 hmN
      rw [logVec_eq_rec _ hm1 hmN]
      have hmne : m ≠ 0 := by omega
      have hsum0 : (∑ i ∈ (Finset.range m).attach,
          if hi : 0 < i.1 then
            (if (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ : Fin (N + 1)).1 = 0
              then (1 : Λ) else 0) *
              logVec (fun a : Fin (N + 1) => if a.1 = 0 then (1 : Λ) else 0) (m - i.1)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : 0 < i.1
        · rw [dif_pos hi]
          have hz : (if (⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ :
                Fin (N + 1)).1 = 0 then (1 : Λ) else 0) = 0 := by
            simp [Nat.ne_of_gt hi]
          rw [hz, zero_mul]
        · exact dif_neg hi
      rw [hsum0]
      simp [hmne]

private lemma logVec_kernel_coeff_zero {Λ : Type*} [Field Λ] (p : ℕ) [Fact p.Prime]
    [CharP Λ p] (γ : Fin (N + 1) → Λ) (hγ0 : γ 0 ≠ 0)
    (hlog : ∀ m : ℕ, 1 ≤ m → m ≤ N → ¬ p ∣ m → logVec γ m = 0) :
    ∀ m : ℕ, 0 < m → (hmN : m ≤ N) → ¬ p ∣ m → γ ⟨m, Nat.lt_succ_of_le hmN⟩ = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hpos hmN hnd
      have hm1 : 1 ≤ m := hpos
      have hrec := logVec_rec_mul_fin γ hγ0 hm1 hmN
      have hlogm : logVec γ m = 0 := hlog m hm1 hmN hnd
      rw [hlogm, mul_zero, zero_add] at hrec
      have hsum : (∑ j : Fin (m - 1),
          γ ⟨j.1 + 1, by have := j.2; omega⟩ * logVec γ (m - (j.1 + 1))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjlt : j.1 + 1 < m := by have := j.2; omega
        have hjpos : 0 < j.1 + 1 := Nat.succ_pos _
        have hjN : j.1 + 1 ≤ N := by omega
        by_cases hpi : p ∣ j.1 + 1
        · have hsubnd : ¬ p ∣ m - (j.1 + 1) := by
            intro hsub
            apply hnd
            have hile : j.1 + 1 ≤ m := le_of_lt hjlt
            have hadd := Nat.add_sub_of_le hile
            rw [← hadd]
            exact dvd_add hpi hsub
          have hsubpos : 0 < m - (j.1 + 1) := by omega
          have hsuble : m - (j.1 + 1) ≤ N := by omega
          have hzero : logVec γ (m - (j.1 + 1)) = 0 :=
            hlog _ (by omega) hsuble hsubnd
          rw [hzero, mul_zero]
        · have hcoeff : γ ⟨j.1 + 1, by omega⟩ = 0 :=
            ih (j.1 + 1) hjlt hjpos hjN hpi
          rw [hcoeff, zero_mul]
      rw [hsum] at hrec
      have hcast : (m : Λ) ≠ 0 := by
        intro h0
        apply hnd
        exact (CharP.cast_eq_zero_iff Λ p m).mp h0
      exact (mul_eq_zero.mp hrec).resolve_left hcast

private noncomputable def logOf {Λ : Type*} [Field Λ] (F : PowerSeries Λ) : PowerSeries Λ :=
  PowerSeries.X * PowerSeries.derivative F * F⁻¹

private lemma coeff_logOf_congr {Λ : Type*} [Field Λ] (F G : PowerSeries Λ)
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hFG : ∀ n ≤ N, PowerSeries.coeff n F = PowerSeries.coeff n G) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      PowerSeries.coeff m (logOf F) = PowerSeries.coeff m (logOf G) := by
  intro m hm1 hmN
  have hF : logOf F = PowerSeries.X * (PowerSeries.derivative F * F⁻¹) := by
    unfold logOf; ring
  have hG : logOf G = PowerSeries.X * (PowerSeries.derivative G * G⁻¹) := by
    unfold logOf; ring
  rw [hF, hG]
  rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul]
  have hder : ∀ n ≤ m - 1,
      PowerSeries.coeff n (PowerSeries.derivative F) =
        PowerSeries.coeff n (PowerSeries.derivative G) := by
    intro n hn
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    have hle : n + 1 ≤ N := by omega
    rw [hFG (n + 1) hle]
  have hinv : ∀ n ≤ m - 1,
      PowerSeries.coeff n F⁻¹ = PowerSeries.coeff n G⁻¹ := by
    intro n hn
    exact coeff_inv_congr F G h0 hFG n (by omega)
  exact coeff_mul_congr _ _ _ _ hder hinv

private lemma logOf_mul {Λ : Type*} [Field Λ] (A B : PowerSeries Λ)
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0) :
    logOf (A * B) = logOf A + logOf B := by
  have hAB0 : PowerSeries.constantCoeff (A * B) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hA hB
  have hrev : (A * B)⁻¹ = A⁻¹ * B⁻¹ := by
    rw [PowerSeries.mul_inv_rev, mul_comm]
  have hAI : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA
  have hBJ : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B hB
  have hder : PowerSeries.derivative (A * B) =
      A * PowerSeries.derivative B + B * PowerSeries.derivative A := by
    simpa [smul_eq_mul] using (PowerSeries.derivative).leibniz A B
  unfold logOf
  rw [hder, hrev]
  calc PowerSeries.X * (A * PowerSeries.derivative B +
          B * PowerSeries.derivative A) * (A⁻¹ * B⁻¹)
      = PowerSeries.X * ((A * A⁻¹) * (PowerSeries.derivative B * B⁻¹) +
          (B * B⁻¹) * (PowerSeries.derivative A * A⁻¹)) := by ring
    _ = PowerSeries.X * (PowerSeries.derivative B * B⁻¹ +
          PowerSeries.derivative A * A⁻¹) := by rw [hAI, hBJ]; ring
    _ = PowerSeries.X * PowerSeries.derivative A * A⁻¹ +
          PowerSeries.X * PowerSeries.derivative B * B⁻¹ := by ring

private lemma logVec_tmul {Λ : Type*} [Field Λ] (α β : Fin (N + 1) → Λ)
    (hα0 : α 0 ≠ 0) (hβ0 : β 0 ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      logVec (tmul α β) m = logVec α m + logVec β m := by
  intro m hm1 hmN
  have h0eq : tmul α β ⟨0, Nat.succ_pos N⟩ =
      α ⟨0, Nat.succ_pos N⟩ * β ⟨0, Nat.succ_pos N⟩ := by
    have h := tmul_eq_sum_range α β (m := 0) (Nat.zero_le N)
    simpa using h
  have hγ0 : (tmul α β) 0 ≠ 0 := by
    have h0 : (tmul α β) 0 = tmul α β ⟨0, Nat.succ_pos N⟩ := rfl
    rw [h0, h0eq]
    exact mul_ne_zero hα0 hβ0
  let A := truncSeries α
  let B := truncSeries β
  let Γ := truncSeries (tmul α β)
  let P := A * B
  have hA0 : PowerSeries.constantCoeff A ≠ 0 := by
    change PowerSeries.constantCoeff (truncSeries α) ≠ 0
    rw [constantCoeff_truncSeries]
    exact hα0
  have hB0 : PowerSeries.constantCoeff B ≠ 0 := by
    change PowerSeries.constantCoeff (truncSeries β) ≠ 0
    rw [constantCoeff_truncSeries]
    exact hβ0
  have hCeq : ∀ n ≤ N, PowerSeries.coeff n Γ = PowerSeries.coeff n P := by
    intro n hn
    change PowerSeries.coeff n (truncSeries (tmul α β)) =
      PowerSeries.coeff n (truncSeries α * truncSeries β)
    rw [coeff_truncSeries _ hn, coeff_truncSeries_mul α β hn]
  have hconst : PowerSeries.constantCoeff Γ = PowerSeries.constantCoeff P := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCeq 0 (Nat.zero_le N)]
  calc logVec (tmul α β) m
      = PowerSeries.coeff m (logSeries (tmul α β)) :=
        (coeff_logSeries_eq_logVec (tmul α β) hγ0 m hm1 hmN).symm
    _ = PowerSeries.coeff m (logOf Γ) := rfl
    _ = PowerSeries.coeff m (logOf P) :=
        coeff_logOf_congr Γ P hconst hCeq m hm1 hmN
    _ = PowerSeries.coeff m (logOf A + logOf B) := by
        rw [logOf_mul A B hA0 hB0]
    _ = PowerSeries.coeff m (logOf A) + PowerSeries.coeff m (logOf B) :=
        (PowerSeries.coeff m).map_add (logOf A) (logOf B)
    _ = PowerSeries.coeff m (logSeries α) + PowerSeries.coeff m (logSeries β) := rfl
    _ = logVec α m + logVec β m := by
        rw [coeff_logSeries_eq_logVec α hα0 m hm1 hmN,
          coeff_logSeries_eq_logVec β hβ0 m hm1 hmN]

private lemma lamCoords_tmul_eq {R : Type*} [Field R] {N : ℕ} (p : ℕ)
    (α β : Fin (N + 1) → R) (hα0 : α 0 ≠ 0) (hβ0 : β 0 ≠ 0) :
    lamCoords (N := N) p (tmul α β) =
      Option.elim' (α 0 * β 0)
        (fun j : LogIdx (N := N) p => logVec α j.1.1 + logVec β j.1.1) := by
  funext o
  cases o with
  | none =>
      simp [lamCoords, tmul_zero_idx]
  | some j =>
      simp only [lamCoords, Option.elim']
      exact logVec_tmul α β hα0 hβ0 j.1.1 j.2.1 (by have := j.1.2; omega)

private lemma lamCoords_one {R : Type*} [Field R] (N p : ℕ) :
    lamCoords (N := N) p (fun a : Fin (N + 1) => if a.1 = 0 then (1 : R) else 0) =
      Option.elim' 1 (fun _ : LogIdx (N := N) p => (0 : R)) := by
  funext o
  cases o with
  | none => simp [lamCoords]
  | some j =>
      simp only [lamCoords, Option.elim']
      exact logVec_one j.1.1 j.2.1 (by have := j.1.2; omega)

private lemma lamCoords_inv_eq {R : Type*} [Field R] {N : ℕ} (p : ℕ)
    (α β : Fin (N + 1) → R) (hα0 : α 0 ≠ 0) (hβ0 : β 0 ≠ 0)
    (hid : tmul α β = fun a : Fin (N + 1) => if a.1 = 0 then 1 else 0) :
    lamCoords (N := N) p β =
      Option.elim' (α 0)⁻¹ (fun j : LogIdx (N := N) p => - logVec α j.1.1) := by
  funext o
  cases o with
  | none =>
      have h0 := congr_fun hid (0 : Fin (N + 1))
      rw [tmul_zero_idx] at h0
      simp [lamCoords, eq_inv_of_mul_eq_one_right h0]
  | some j =>
      have hm1 := j.2.1
      have hmN : j.1.1 ≤ N := by have := j.1.2; omega
      have hlog := logVec_tmul α β hα0 hβ0 j.1.1 hm1 hmN
      have hsum : logVec α j.1.1 + logVec β j.1.1 = 0 := by
        rw [← hlog]
        have hid_log : logVec (tmul α β) j.1.1 =
            logVec (fun a : Fin (N + 1) => if a.1 = 0 then (1 : R) else 0) j.1.1 := by
          rw [hid]
        rw [hid_log, logVec_one j.1.1 hm1 hmN]
      simp only [lamCoords, Option.elim']
      linear_combination hsum

theorem lam_GSet_surj {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u)
    (α : Fin (N + 1) → Lam K) (hα : α 0 ≠ 0) :
    ∃ g ∈ GSet (Fq := Fq) (N := N) π u,
      lamCoords (ringChar K) g.α = lamCoords (ringChar K) α := by
  classical
  let p : ℕ := ringChar K
  let κ := LogIdx (N := N) p
  haveI : Fintype κ := by
    dsimp [κ, LogIdx]
    infer_instance
  let ΨΛ := PsiLam (Fq := Fq) (N := N) π u
  let ψ : Lam K × (κ → Lam K) := (ΨΛ.α 0, fun j : κ => logVec ΨΛ.α j.1.1)
  have hψ1 : ψ.1 ≠ 0 := PsiLam_alpha0_ne_zero (Fq := Fq) h.ne u
  have hψlam : lamCoords p ΨΛ.α = Option.elim' ψ.1 ψ.2 := by
    funext o; cases o <;> rfl
  let I : Ideal (MvPolynomial (Idx n N) (Lam K)) :=
    Ideal.map (MvPolynomial.map (ratLam (K := K))) (PIdeal (Fq := Fq) (N := N) π u)
  let f : MvPolynomial (Idx n N) (Lam K) := X (none, 0)
  let A : Option κ → MvPolynomial (Idx n N) (Lam K)
    | none => X (none, 0) ^ (N + 1)
    | some j => logNumPoly (R := Lam K) (n := n) (N := N) j.1.1 *
        X (none, 0) ^ (N - j.1.1)
  have hrat_x : ∀ x : Pt n N (Lam K), x.α 0 ≠ 0 →
      (fun j => eval x.coords (A j) / eval x.coords f ^ N) = lamCoords p x.α := by
    intro x hx0
    funext j
    have hX0 : MvPolynomial.eval (R := Lam K) x.coords
        (MvPolynomial.X ((none : Option (Fin n)), (0 : Fin (N + 1)))) = x.α 0 := by
      simp [Pt.coords]
    cases j with
    | none =>
        simp only [A, f, lamCoords]
        rw [map_pow, hX0, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero N hx0)]
    | some j =>
        have hm1 : 1 ≤ j.1.1 := j.2.1
        have hmN : j.1.1 ≤ N := by have := j.1.2; omega
        simp only [A, f, lamCoords]
        simp_rw [map_mul, map_pow, hX0]
        rw [eval_logNumPoly x hx0 hm1 hmN]
        have hpow : (x.α 0) ^ j.1.1 * (x.α 0) ^ (N - j.1.1) = (x.α 0) ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hmN]
        rw [mul_assoc, hpow, mul_div_cancel_right₀ _ (pow_ne_zero N hx0)]
  have hdense : ∀ Q : MvPolynomial (Option κ) (Lam K),
      (∀ y : Idx n N → Lam K, (∀ P ∈ I, eval y P = 0) → eval y f ≠ 0 →
        eval (fun j => eval y (A j) / eval y f ^ N) Q = 0) → Q = 0 := by
    intro Q hQ
    refine lam_XSet_dense (Fq := Fq) (N := N) h Q ?_
    intro x hx
    let y : Idx n N → Lam K := x.coords
    have hyI : ∀ P ∈ I, eval y P = 0 := by
      intro P hP
      let ev : MvPolynomial (Idx n N) (Lam K) →+* Lam K :=
        (MvPolynomial.aeval (R := Lam K) y).toRingHom
      have hle : Ideal.map (MvPolynomial.map (ratLam (K := K)))
          (PIdeal (Fq := Fq) (N := N) π u) ≤ RingHom.ker ev := by
        rw [Ideal.map_le_iff_le_comap]
        intro R hR
        change ev (MvPolynomial.map (ratLam (K := K)) R) = 0
        have h0 := hx.2 R hR
        simpa [ev, y, MvPolynomial.aeval_eq_eval] using h0
      have h0 := RingHom.mem_ker.mp (hle (by simpa [I] using hP))
      simpa [ev, MvPolynomial.aeval_eq_eval] using h0
    have hyf : eval y f ≠ 0 := by
      simpa [y, f, Pt.coords] using hx.1
    have hres := hQ y hyI hyf
    have hrat' : (fun j => eval y (A j) / eval y f ^ N) =
        lamCoords (ringChar K) x.α := by
      simpa [y, p] using hrat_x x hx.1
    rwa [hrat'] at hres
  obtain ⟨gpol, hgne, hopen_poly⟩ :=
    image_contains_basicOpen (Λ := Lam K) I f N A hdense
  have hX_of_z : ∀ z : Option κ → Lam K, eval z gpol ≠ 0 →
      ∃ x ∈ XSet (Fq := Fq) (N := N) π u, lamCoords p x.α = z := by
    intro z hz
    obtain ⟨y, hyI, hyf, hmap⟩ := hopen_poly z hz
    let xy : Pt n N (Lam K) := ⟨fun a => y (none, a), fun i a => y (some i, a)⟩
    have hcoords : xy.coords = y := by
      funext idx
      rcases idx with ⟨o, a⟩
      cases o <;> rfl
    have hxyX : xy ∈ XSet (Fq := Fq) (N := N) π u := by
      refine ⟨?_, fun P hP => ?_⟩
      · have hf0 : eval y f ≠ 0 := hyf
        simpa [f, xy, Pt.coords] using hf0
      · have hmem : MvPolynomial.map (ratLam (K := K)) P ∈ I :=
          Ideal.mem_map_of_mem _ hP
        have h0 := hyI _ hmem
        rw [hcoords]
        exact h0
    refine ⟨xy, hxyX, ?_⟩
    have hmap' : (fun j => eval xy.coords (A j) / eval xy.coords f ^ N) = z := by
      simpa [hcoords] using hmap
    rw [hrat_x xy hxyX.1] at hmap'
    exact hmap'
  let Γ : Set (Lam K × (κ → Lam K)) :=
    { x | x.1 ≠ 0 ∧ ∃ g ∈ GSet (Fq := Fq) (N := N) π u,
        lamCoords p g.α = Option.elim' x.1 x.2 }
  have hΓ1 : ∀ x ∈ Γ, x.1 ≠ 0 := fun x hx => hx.1
  have hsub := GSet_subgroup (Fq := Fq) (N := N) h
  have hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, (x.1 * y.1, x.2 + y.2) ∈ Γ := by
    rintro x ⟨hx1, g, hg, hxlam⟩ y ⟨hy1, g', hg', hylam⟩
    have hg0eq : g.α 0 = x.1 := by
      simpa [lamCoords] using congrFun hxlam none
    have hg'0eq : g'.α 0 = y.1 := by
      simpa [lamCoords] using congrFun hylam none
    have hg0 : g.α 0 ≠ 0 := by rw [hg0eq]; exact hx1
    have hg'0 : g'.α 0 ≠ 0 := by rw [hg'0eq]; exact hy1
    refine ⟨mul_ne_zero hx1 hy1, g.mul g', hsub.2.1 g hg g' hg', ?_⟩
    change lamCoords p (tmul g.α g'.α) = Option.elim' (x.1 * y.1) (x.2 + y.2)
    rw [lamCoords_tmul_eq p g.α g'.α hg0 hg'0]
    funext o
    cases o with
    | none =>
        simp only [Option.elim']
        exact congrArg₂ (· * ·) (by simpa [lamCoords] using congrFun hxlam none)
          (by simpa [lamCoords] using congrFun hylam none)
    | some j =>
        simp only [Option.elim', Pi.add_apply]
        rw [show logVec g.α j.1.1 = x.2 j by
              simpa [lamCoords] using congrFun hxlam (some j),
            show logVec g'.α j.1.1 = y.2 j by
              simpa [lamCoords] using congrFun hylam (some j)]
  have hinv : ∀ x ∈ Γ, (x.1⁻¹, -x.2) ∈ Γ := by
    rintro x ⟨hx1, g, hg, hxlam⟩
    have hg0eq : g.α 0 = x.1 := by
      simpa [lamCoords] using congrFun hxlam none
    have hg0 : g.α 0 ≠ 0 := by rw [hg0eq]; exact hx1
    obtain ⟨gi, hgi0, hgi1, -⟩ := Pt.exists_inv g hg0
    have hgiG : gi ∈ GSet (Fq := Fq) (N := N) π u := hsub.2.2 g hg gi hgi1
    refine ⟨inv_ne_zero hx1, gi, hgiG, ?_⟩
    have hid : tmul g.α gi.α = fun a : Fin (N + 1) => if a.1 = 0 then (1 : Lam K) else 0 :=
      congr_arg Pt.α hgi1
    rw [lamCoords_inv_eq p g.α gi.α hg0 hgi0 hid]
    funext o
    cases o with
    | none =>
        simp only [Option.elim']
        have h0 : g.α 0 = x.1 := by simpa [lamCoords] using congrFun hxlam none
        rw [h0]
    | some j =>
        simp only [Option.elim', Pi.neg_apply]
        have h0 : logVec g.α j.1.1 = x.2 j := by
          simpa [lamCoords] using congrFun hxlam (some j)
        rw [h0]
  let fsub : Option κ → MvPolynomial (Option κ) (Lam K) :=
    Option.elim' (X none * C ψ.1) (fun j => C (ψ.2 j) + X (some j))
  let g0 : MvPolynomial (Option κ) (Lam K) := MvPolynomial.aeval fsub gpol
  have hg0 : g0 ≠ 0 := by
    intro h0
    let finv : Option κ → MvPolynomial (Option κ) (Lam K) :=
      Option.elim' (X none * C ψ.1⁻¹) (fun j => X (some j) - C (ψ.2 j))
    let ψalg : MvPolynomial (Option κ) (Lam K) →ₐ[Lam K]
        MvPolynomial (Option κ) (Lam K) := MvPolynomial.aeval finv
    have hcomp : ψalg.comp (MvPolynomial.aeval fsub) =
        AlgHom.id (Lam K) (MvPolynomial (Option κ) (Lam K)) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      cases o with
      | none =>
          change ψalg (MvPolynomial.aeval fsub (X none)) = X none
          rw [MvPolynomial.aeval_X]
          change ψalg (X none * C ψ.1) = X none
          rw [map_mul, show ψalg (X none) = finv none from MvPolynomial.aeval_X _ _,
            show ψalg (C ψ.1) = C ψ.1 from MvPolynomial.aeval_C _ _,
            show finv none = X none * C ψ.1⁻¹ from rfl]
          rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hψ1, map_one, mul_one]
      | some j =>
          change ψalg (MvPolynomial.aeval fsub (X (some j))) = X (some j)
          rw [MvPolynomial.aeval_X]
          change ψalg (C (ψ.2 j) + X (some j)) = X (some j)
          rw [map_add, show ψalg (X (some j)) = finv (some j) from MvPolynomial.aeval_X _ _,
            show ψalg (C (ψ.2 j)) = C (ψ.2 j) from MvPolynomial.aeval_C _ _,
            show finv (some j) = X (some j) - C (ψ.2 j) from rfl]
          ring
    have hinj : Function.Injective (MvPolynomial.aeval (R := Lam K) fsub) := by
      have hleft : Function.LeftInverse ψalg (MvPolynomial.aeval (R := Lam K) fsub) := fun P => by
        have := congrArg (fun F => F P) hcomp
        simpa [AlgHom.comp_apply] using this
      exact hleft.injective
    exact hgne (hinj (by simpa [g0] using h0))
  have h_eval_g0 : ∀ x : Lam K × (κ → Lam K),
      eval (Option.elim' x.1 x.2) g0 =
        eval (Option.elim' (ψ.1 * x.1) (ψ.2 + x.2)) gpol := by
    intro x
    change eval (Option.elim' x.1 x.2) (MvPolynomial.aeval fsub gpol) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := fsub)
      (φ := MvPolynomial.aeval (R := Lam K) (Option.elim' x.1 x.2)) gpol
    have h2 : eval (Option.elim' x.1 x.2) (MvPolynomial.aeval fsub gpol) =
        MvPolynomial.aeval (fun o => eval (Option.elim' x.1 x.2) (fsub o)) gpol := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hzfun : (fun o => eval (Option.elim' x.1 x.2) (fsub o)) =
        Option.elim' (ψ.1 * x.1) (ψ.2 + x.2) := by
      funext o
      cases o with
      | none => simp [fsub, mul_comm]
      | some j => simp [fsub]
    have h3 : MvPolynomial.aeval (fun o => eval (Option.elim' x.1 x.2) (fsub o)) gpol =
        eval (Option.elim' (ψ.1 * x.1) (ψ.2 + x.2)) gpol := by
      rw [hzfun]
      exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Lam K)
        (f := Option.elim' (ψ.1 * x.1) (ψ.2 + x.2))) gpol
    exact h3
  have hopen : ∀ x : Lam K × (κ → Lam K), x.1 ≠ 0 →
      eval (Option.elim' x.1 x.2) g0 ≠ 0 → x ∈ Γ := by
    intro x hx1 hgx
    let zpair : Lam K × (κ → Lam K) := (ψ.1 * x.1, ψ.2 + x.2)
    let z : Option κ → Lam K := Option.elim' zpair.1 zpair.2
    have hz : eval z gpol ≠ 0 := by
      have hval := h_eval_g0 x
      have : eval (Option.elim' x.1 x.2) g0 = eval z gpol := by
        rw [hval]
      rw [← this]
      exact hgx
    obtain ⟨xy, hxyX, hlamxy⟩ := hX_of_z z hz
    have hmem : ∃ g ∈ GSet (Fq := Fq) (N := N) π u, ΨΛ.mul g = xy := by
      have hXeq := hxyX
      rw [XSet_eq (Fq := Fq) (N := N) h] at hXeq
      exact hXeq
    obtain ⟨g, hgG, hgxy⟩ := hmem
    have hg0 : g.α 0 ≠ 0 := hgG.1
    have hαeq : tmul ΨΛ.α g.α = xy.α := congr_arg Pt.α hgxy
    have hlammul : lamCoords p (tmul ΨΛ.α g.α) = Option.elim' zpair.1 zpair.2 := by
      rw [hαeq, hlamxy]
    rw [lamCoords_tmul_eq p ΨΛ.α g.α hψ1 hg0] at hlammul
    have h1 : ψ.1 * g.α 0 = ψ.1 * x.1 := by
      have h0 := congrFun hlammul none
      simpa [Option.elim', zpair, ψ] using h0
    have h2 : ∀ j : κ, logVec g.α j.1.1 = x.2 j := by
      intro j
      have h0 := congrFun hlammul (some j)
      simp only [Option.elim'] at h0
      have hz2 : ψ.2 j + x.2 j = ψ.2 j + x.2 j := rfl
      -- h0 : logVec Ψ + logVec g = ψ.2 j + x.2 j
      have hψ2 : logVec ΨΛ.α j.1.1 = ψ.2 j := rfl
      rw [hψ2] at h0
      exact add_left_cancel h0
    have hgα : g.α 0 = x.1 := mul_left_cancel₀ hψ1 h1
    refine ⟨hx1, g, hgG, ?_⟩
    funext o
    cases o with
    | none => simp [lamCoords, hgα]
    | some j => simp [lamCoords, h2 j]
  have hall := direct_eq_univ (Λ := Lam K) Γ hΓ1 hmul hinv g0 hg0 hopen
  let xpair : Lam K × (κ → Lam K) := (α 0, fun j : κ => logVec α j.1.1)
  have hxpair1 : xpair.1 ≠ 0 := by dsimp [xpair]; exact hα
  have hxΓ : xpair ∈ Γ := hall xpair hxpair1
  obtain ⟨-, g, hgG, hlamg⟩ := hxΓ
  refine ⟨g, hgG, ?_⟩
  rw [hlamg]
  funext o
  cases o with
  | none => rfl
  | some j => simp [xpair, lamCoords]

private lemma exists_pth_root_of_kernel {Λ : Type*} [Field Λ] [IsAlgClosed Λ] (p : ℕ)
    [Fact p.Prime] [CharP Λ p] (γ : Fin (N + 1) → Λ) (hγ0 : γ ⟨0, Nat.succ_pos N⟩ = 1)
    (hzero : ∀ m : ℕ, 0 < m → (hm : m ≤ N) → ¬ p ∣ m →
      γ ⟨m, Nat.lt_succ_of_le hm⟩ = 0) :
    ∃ η : Fin (N + 1) → Λ, η ⟨0, Nat.succ_pos N⟩ = 1 ∧ truncPow η p = γ := by
  classical
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hex : ∀ (j : Fin (N + 1)), j.1 ≠ 0 → (hp : p * j.1 ≤ N) →
      ∃ y : Λ, y ^ p = γ ⟨p * j.1, by omega⟩ := by
    intro j _ hp
    exact IsAlgClosed.exists_pow_nat_eq (γ ⟨p * j.1, by omega⟩) hppos
  let η : Fin (N + 1) → Λ := fun j =>
    if hj : j.1 = 0 then 1
    else if hp : p * j.1 ≤ N then Classical.choose (hex j hj hp)
    else 0
  have hη0 : η ⟨0, Nat.succ_pos N⟩ = 1 := by
    simp [η]
  refine ⟨η, hη0, ?_⟩
  funext mFin
  rw [truncPow_prime p η (by have := mFin.2; omega)]
  by_cases hm0 : mFin.1 = 0
  · have hmfin : mFin = ⟨0, Nat.succ_pos N⟩ := Fin.ext hm0
    rw [hmfin]
    rw [dif_pos (dvd_zero p)]
    have hidx : (⟨(0 : ℕ) / p, by rw [Nat.zero_div]; omega⟩ : Fin (N + 1)) =
        ⟨0, Nat.succ_pos N⟩ := by
      apply Fin.ext; simp
    rw [hidx, hη0, one_pow]
    exact hγ0.symm
  · have hmpos : 0 < mFin.1 := Nat.pos_of_ne_zero hm0
    by_cases hdiv : p ∣ mFin.1
    · rw [dif_pos hdiv]
      obtain ⟨q, hq⟩ := hdiv
      have hqpos : 0 < q := by
        have : 0 < p * q := by rw [← hq]; exact hmpos
        exact Nat.pos_of_mul_pos_left this
      have hq_le : q ≤ mFin.1 := by
        rw [hq]
        exact Nat.le_mul_of_pos_left q hppos
      have hqN : q ≤ N := le_trans hq_le (by have := mFin.2; omega)
      have hpqN : p * q ≤ N := by rw [← hq]; omega
      have hmp : mFin.1 / p = q := by
        rw [hq, Nat.mul_div_cancel_left q hppos]
      have hidx : (⟨mFin.1 / p, by have := Nat.div_le_self mFin.1 p; omega⟩ :
            Fin (N + 1)) = ⟨q, Nat.lt_succ_of_le hqN⟩ := by
        apply Fin.ext; exact hmp
      rw [hidx]
      have hηj : η ⟨q, Nat.lt_succ_of_le hqN⟩ =
          Classical.choose (hex ⟨q, Nat.lt_succ_of_le hqN⟩ (ne_of_gt hqpos) hpqN) := by
        simp only [η]
        rw [dif_neg (ne_of_gt hqpos), dif_pos hpqN]
      rw [hηj]
      have hspec := Classical.choose_spec (hex ⟨q, Nat.lt_succ_of_le hqN⟩ (ne_of_gt hqpos) hpqN)
      rw [hspec]
      congr 1
      apply Fin.ext
      exact hq.symm
    · rw [dif_neg hdiv]
      have hz := hzero mFin.1 hmpos (by have := mFin.2; omega) hdiv
      simpa using hz.symm

private lemma kernel_unit_step {Λ : Type*} [Field Λ] [IsAlgClosed Λ] (p : ℕ)
    [Fact p.Prime] [CharP Λ p] (P : Set (Fin (N + 1) → Λ))
    (hP0 : ∀ α ∈ P, α 0 ≠ 0)
    (hmul : ∀ α ∈ P, ∀ β ∈ P, tmul α β ∈ P)
    (hinv : ∀ α ∈ P, ∃ β ∈ P, tmul α β = fun a => if a.1 = 0 then 1 else 0)
    (hlam : ∀ α : Fin (N + 1) → Λ, α 0 ≠ 0 → ∃ β ∈ P, lamCoords p β = lamCoords p α)
    (δ : Fin (N + 1) → Λ) (hδ0 : δ 0 ≠ 0) :
    ∃ β ∈ P, ∃ η : Fin (N + 1) → Λ,
      η 0 = 1 ∧ δ = tmul β (truncPow η p) := by
  classical
  obtain ⟨β, hβP, hβlam⟩ := hlam δ hδ0
  obtain ⟨β', hβ'P, hββ'⟩ := hinv β hβP
  have hβ0 : β 0 ≠ 0 := hP0 β hβP
  have hβ'0 : β' 0 ≠ 0 := hP0 β' hβ'P
  have hβ0eq : β 0 = δ 0 := by
    have h := congr_fun hβlam none
    simpa [lamCoords] using h
  have hββ'0 : β 0 * β' 0 = 1 := by
    have h0 := tmul_eq_sum_range β β' (m := 0) (Nat.zero_le N)
    have hid : tmul β β' (0 : Fin (N + 1)) = 1 := by
      have := congr_fun hββ' (0 : Fin (N + 1))
      simpa using this
    have hsum : tmul β β' ⟨0, Nat.succ_pos N⟩ = β 0 * β' 0 := by
      simpa using h0
    have hfin : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
    calc β 0 * β' 0 = tmul β β' ⟨0, Nat.succ_pos N⟩ := hsum.symm
      _ = tmul β β' 0 := by rw [hfin]
      _ = 1 := hid
  let γ : Fin (N + 1) → Λ := tmul β' δ
  have hγ0 : γ ⟨0, Nat.succ_pos N⟩ = 1 := by
    have h0 := tmul_eq_sum_range β' δ (m := 0) (Nat.zero_le N)
    have hsum : tmul β' δ ⟨0, Nat.succ_pos N⟩ = β' 0 * δ 0 := by
      simpa using h0
    calc γ ⟨0, Nat.succ_pos N⟩ = tmul β' δ ⟨0, Nat.succ_pos N⟩ := rfl
      _ = β' 0 * δ 0 := hsum
      _ = β' 0 * β 0 := by rw [hβ0eq]
      _ = 1 := by rw [mul_comm, hββ'0]
  have hlogγ : ∀ m : ℕ, 1 ≤ m → m ≤ N → ¬ p ∣ m → logVec γ m = 0 := by
    intro m hm1 hmN hnd
    have hadd := logVec_tmul β' δ hβ'0 hδ0 m hm1 hmN
    have hneg : logVec β' m = -logVec β m := by
      have hββ'log : logVec (tmul β β') m = 0 := by
        rw [hββ']
        exact logVec_one m hm1 hmN
      have hsum := logVec_tmul β β' hβ0 hβ'0 m hm1 hmN
      rw [hββ'log] at hsum
      have hzero : logVec β m + logVec β' m = 0 := hsum.symm
      exact (eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hzero))
    have hβδ : logVec β m = logVec δ m := by
      let idx : LogIdx (N := N) p := ⟨⟨m, by omega⟩, hm1, hnd⟩
      have h := congr_fun hβlam (some idx)
      simpa [lamCoords, idx] using h
    rw [show γ = tmul β' δ from rfl, hadd, hneg, hβδ, neg_add_cancel]
  have hcoeff : ∀ m : ℕ, 0 < m → (hm : m ≤ N) → ¬ p ∣ m →
      γ ⟨m, Nat.lt_succ_of_le hm⟩ = 0 := by
    intro m hpos hm hnd
    have hγ0ne : γ 0 ≠ 0 := by
      rw [show (0 : Fin (N + 1)) = ⟨0, Nat.succ_pos N⟩ from rfl, hγ0]
      exact one_ne_zero
    exact logVec_kernel_coeff_zero p γ hγ0ne hlogγ m hpos hm hnd
  obtain ⟨η, hη0, htrunc⟩ := exists_pth_root_of_kernel p γ hγ0 hcoeff
  refine ⟨β, hβP, η, hη0, ?_⟩
  rw [htrunc]
  change δ = tmul β (tmul β' δ)
  rw [← tmul_assoc, hββ', one_tmul]

/-- T7a (units). A set `P` of truncated units (`α_0 ≠ 0`) closed under `tmul` and inverses with
`λ(P) = λ(U)` is all of `U` (kernel of `λ` = `p`-th powers of units with `α_0 = 1`;
`p`-power iteration; `(U_1)^{p^a} = 1` for `p^a > N`). -/
theorem units_eq_of_lam {Λ : Type*} [Field Λ] [IsAlgClosed Λ] (p : ℕ) [Fact p.Prime] [CharP Λ p]
    (P : Set (Fin (N + 1) → Λ)) (hP0 : ∀ α ∈ P, α 0 ≠ 0)
    (hmul : ∀ α ∈ P, ∀ β ∈ P, tmul α β ∈ P)
    (hinv : ∀ α ∈ P, ∃ β ∈ P, tmul α β = fun a => if a.1 = 0 then 1 else 0)
    (hlam : ∀ α : Fin (N + 1) → Λ, α 0 ≠ 0 → ∃ β ∈ P, lamCoords p β = lamCoords p α) :
    ∀ α : Fin (N + 1) → Λ, α 0 ≠ 0 → α ∈ P := by
  classical
  intro α hα0
  let idv : Fin (N + 1) → Λ := fun a => if a.1 = 0 then 1 else 0
  have hidmem : idv ∈ P := by
    have hid0 : idv 0 ≠ 0 := by simp [idv]
    obtain ⟨β, hβP, _⟩ := hlam idv hid0
    obtain ⟨β', hβ'P, hprod⟩ := hinv β hβP
    have hid_eq : idv = tmul β β' := by simpa [idv] using hprod.symm
    rw [hid_eq]
    exact hmul β hβP β' hβ'P
  have hpowmem : ∀ (β : Fin (N + 1) → Λ), β ∈ P → ∀ k : ℕ, truncPow β k ∈ P := by
    intro β hβ k
    induction k with
    | zero =>
        have hzero : truncPow β 0 = idv := rfl
        rw [hzero]
        exact hidmem
    | succ k ih =>
        change tmul β (truncPow β k) ∈ P
        exact hmul β hβ (truncPow β k) ih
  obtain ⟨ρ0, hρ0P, δ0, hδ00, hαeq0⟩ :=
    kernel_unit_step p P hP0 hmul hinv hlam α hα0
  have hiter : ∀ k : ℕ, 1 ≤ k → ∃ ρ ∈ P, ∃ δ : Fin (N + 1) → Λ,
      δ 0 = 1 ∧ α = tmul ρ (truncPow δ (p ^ k)) := by
    intro k
    induction k with
    | zero =>
        intro hk0
        omega
    | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨ρ0, hρ0P, δ0, hδ00, ?_⟩
          rw [pow_one]
          exact hαeq0
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          obtain ⟨ρ, hρP, δ, hδ0, hαeq⟩ := ih hk1
          obtain ⟨β, hβP, η, hη0, hδeq⟩ :=
            kernel_unit_step p P hP0 hmul hinv hlam δ (by rw [hδ0]; exact one_ne_zero)
          refine ⟨tmul ρ (truncPow β (p ^ k)), ?_, η, hη0, ?_⟩
          · exact hmul ρ hρP (truncPow β (p ^ k)) (hpowmem β hβP (p ^ k))
          · rw [hαeq, hδeq]
            have htp : truncPow (tmul β (truncPow η p)) (p ^ k) =
                tmul (truncPow β (p ^ k)) (truncPow (truncPow η p) (p ^ k)) :=
              truncPow_tmul β (truncPow η p) (p ^ k)
            rw [htp, truncPow_truncPow η p (p ^ k)]
            have hexp : p * p ^ k = p ^ (k + 1) := by
              rw [pow_succ']
            rw [hexp, tmul_assoc]
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (N : ℝ) (by norm_num : (1 : ℝ) < (2 : ℝ))
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).two_le
  have h2p : (2 : ℝ) ^ a ≤ (p : ℝ) ^ a := pow_le_pow_left₀ (by norm_num) hp2 a
  have hN : N < p ^ a := by
    have hreal : (N : ℝ) < (p : ℝ) ^ a := lt_of_lt_of_le ha h2p
    exact_mod_cast hreal
  have hNbig : N < p ^ (a + 1) :=
    lt_of_lt_of_le hN (Nat.pow_le_pow_right hppos (Nat.le_succ a))
  obtain ⟨ρ, hρP, δ, hδ0, hαeq⟩ := hiter (a + 1) (Nat.succ_le_succ (Nat.zero_le a))
  have htriv : truncPow δ (p ^ (a + 1)) = idv := by
    funext mFin
    by_cases hm0 : mFin.1 = 0
    · have h0 := (truncPow_pow_char_apply p δ (a + 1)).1
      have heq : mFin = ⟨0, Nat.succ_pos N⟩ := Fin.ext hm0
      rw [heq, h0, show (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 from rfl,
        hδ0, one_pow]
      simp [idv]
    · have hpos : 0 < mFin.1 := Nat.pos_of_ne_zero hm0
      have hlt : mFin.1 < p ^ (a + 1) := by
        have := mFin.2
        omega
      have hz := (truncPow_pow_char_apply p δ (a + 1)).2
        (by have := mFin.2; omega) hpos hlt
      rw [hz]
      simp [idv, hm0]
      intro hmfin
      apply hm0
      rw [hmfin]
      rfl
  have hαρ : α = ρ := by
    rw [hαeq, htriv, tmul_one]
  rw [hαρ]
  exact hρP

/-- T7b (translations; conjugation, commutators, Nakayama). A subgroup `G ⊆ H(Λ)` with
`π₀(G) = Λ^× ⋉ Λ^n` and `pr_α(G) = U` is all of `H(Λ)`. -/
theorem subgroup_eq_univ {Λ : Type*} [Field Λ] [IsAlgClosed Λ] (G : Set (Pt n N Λ))
    (hG0 : ∀ g ∈ G, g.α 0 ≠ 0) (hone : Pt.one ∈ G)
    (hmul : ∀ g ∈ G, ∀ g' ∈ G, g.mul g' ∈ G) (hinv : ∀ g ∈ G, ∀ g', g.mul g' = Pt.one → g' ∈ G)
    (hpi0 : ∀ a : Λ, a ≠ 0 → ∀ b : Fin n → Λ, ∃ g ∈ G, g.α 0 = a ∧ ∀ i, g.β i 0 = b i)
    (hα : ∀ α : Fin (N + 1) → Λ, α 0 ≠ 0 → ∃ g ∈ G, g.α = α) :
    ∀ g : Pt n N Λ, g.α 0 ≠ 0 → g ∈ G := by
  classical
  -- Translation embedding
  let tr : (Fin n → Fin (N + 1) → Λ) → Pt n N Λ :=
    fun v => ⟨fun a => if a.1 = 0 then 1 else 0, v⟩
  have htr_add : ∀ v w, (tr v).mul (tr w) = tr (v + w) := by
    intro v w
    ext i a
    · exact congr_fun (one_tmul (fun b : Fin (N + 1) => if b.1 = 0 then (1 : Λ) else 0)) i
    · dsimp [tr, Pt.mul]
      rw [congr_fun (one_tmul (w i)) a]
  have htr_zero : tr 0 = Pt.one := by ext i a <;> rfl
  have htr_neg_mem : ∀ v, tr v ∈ G → tr (-v) ∈ G := by
    intro v hv
    apply hinv (tr v) hv (tr (-v))
    rw [htr_add, add_neg_cancel, htr_zero]
  -- Helper: given `g ∈ G`, its two-sided inverse lies in `G`.
  have hex_inv_mem : ∀ g ∈ G, ∃ gi ∈ G, g.mul gi = Pt.one ∧ gi.mul g = Pt.one := by
    intro g hg
    obtain ⟨gi, _, h1, h2⟩ := Pt.exists_inv g (hG0 g hg)
    exact ⟨gi, hinv g hg gi h1, h1, h2⟩
  -- Helper: conjugating `tr v` by `g ∈ G` gives `tr (fun i => tmul g.α (v i))`.
  have hconj : ∀ g ∈ G, ∀ v, tr v ∈ G → tr (fun i => tmul g.α (v i)) ∈ G := by
    intro g hg v hv
    obtain ⟨gi, hgi, hg_gi, _⟩ := hex_inv_mem g hg
    have heq : (g.mul (tr v)).mul gi = tr (fun i => tmul g.α (v i)) := by
      ext i a
      · dsimp [tr, Pt.mul]
        rw [tmul_one]
        exact congr_fun (congr_arg Pt.α hg_gi) i
      · dsimp [tr, Pt.mul]
        rw [tmul_one]
        have hβ0 : g.β i a + tmul g.α (gi.β i) a = 0 := by
          have := congr_fun (congr_fun (congr_arg Pt.β hg_gi) i) a
          simpa [Pt.mul, Pt.one] using this
        calc (g.β i a + tmul g.α (v i) a) + tmul g.α (gi.β i) a
            = tmul g.α (v i) a + (g.β i a + tmul g.α (gi.β i) a) := by ring
          _ = tmul g.α (v i) a := by rw [hβ0, add_zero]
    rw [← heq]
    exact hmul _ (hmul g hg (tr v) hv) gi hgi
  -- Step 1: for any `b : Fin n → Λ`, there is `tr v ∈ G` with `v i 0 = b i`.
  have hstep1 : ∀ b : Fin n → Λ, ∃ v, tr v ∈ G ∧ ∀ i, v i 0 = b i := by
    intro b
    have hex_a : ∃ a : Λ, a ≠ 0 ∧ a ≠ 1 := by
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset Λ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, ha.1, ha.2⟩
    obtain ⟨a, ha0, ha1⟩ := hex_a
    have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    obtain ⟨g₁, hg₁, hg₁α, hg₁β⟩ := hpi0 a ha0 (fun _ => 0)
    obtain ⟨g₂, hg₂, hg₂α, hg₂β⟩ := hpi0 1 one_ne_zero (fun i => (a - 1)⁻¹ * b i)
    obtain ⟨g₁i, hg₁i, hg₁_inv, _⟩ := hex_inv_mem g₁ hg₁
    obtain ⟨g₂i, hg₂i, hg₂_inv, _⟩ := hex_inv_mem g₂ hg₂
    let comm := ((g₁.mul g₂).mul g₁i).mul g₂i
    have hcomm_mem : comm ∈ G := hmul _ (hmul _ (hmul g₁ hg₁ g₂ hg₂) g₁i hg₁i) g₂i hg₂i
    have hcomm_α : comm.α = fun c => if c.1 = 0 then 1 else 0 := by
      dsimp [comm, Pt.mul]
      rw [tmul_assoc g₁.α g₂.α g₁i.α, tmul_comm g₂.α g₁i.α, ← tmul_assoc g₁.α g₁i.α g₂.α]
      have h1 : tmul g₁.α g₁i.α = fun c => if c.1 = 0 then 1 else 0 :=
        congr_arg Pt.α hg₁_inv
      have h2 : tmul g₂.α g₂i.α = fun c => if c.1 = 0 then 1 else 0 :=
        congr_arg Pt.α hg₂_inv
      rw [h1, one_tmul, h2]
    have hcomm_eq : comm = tr comm.β := by
      ext i c
      · exact congr_fun hcomm_α i
      · rfl
    refine ⟨comm.β, hcomm_eq ▸ hcomm_mem, fun i => ?_⟩
    have hg₁iα : g₁i.α 0 = a⁻¹ := by
      have := congr_fun (congr_arg Pt.α hg₁_inv) 0
      dsimp [Pt.mul, Pt.one] at this
      rw [tmul_zero_idx, hg₁α] at this
      exact eq_inv_of_mul_eq_one_right this
    have hg₁iβ : g₁i.β i 0 = 0 := by
      have := congr_fun (congr_fun (congr_arg Pt.β hg₁_inv) i) 0
      dsimp [Pt.mul, Pt.one] at this
      rw [tmul_zero_idx, hg₁α, hg₁β i, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left ha0
    have hg₂iβ : g₂i.β i 0 = -((a - 1)⁻¹ * b i) := by
      have := congr_fun (congr_fun (congr_arg Pt.β hg₂_inv) i) 0
      dsimp [Pt.mul, Pt.one] at this
      rw [tmul_zero_idx, hg₂α, hg₂β i, one_mul] at this
      exact eq_neg_of_add_eq_zero_right this
    dsimp [comm, Pt.mul]
    rw [tmul_zero_idx, tmul_zero_idx, tmul_zero_idx, tmul_zero_idx, tmul_zero_idx, tmul_zero_idx]
    rw [hg₁α, hg₁β i, hg₂α, hg₂β i, hg₁iα, hg₁iβ, hg₂iβ]
    field_simp [ha0, ha1']
    ring
  -- Step 2: for `1 ≤ m ≤ N` and `tr v ∈ G`, shifting `v` by `ε^m` keeps it in `G`.
  have hshift : ∀ (m : ℕ), 1 ≤ m → m ≤ N → ∀ v, tr v ∈ G →
      tr (fun i a => if m ≤ a.1 then v i ⟨a.1 - m, by have := a.2; omega⟩ else 0) ∈ G := by
    intro m hm1 hmN v hv
    let γ : Fin (N + 1) → Λ := fun c => if c.1 = 0 ∨ c.1 = m then 1 else 0
    have hγ0 : γ 0 ≠ 0 := by simp [γ]
    obtain ⟨g, hg, hgα⟩ := hα γ hγ0
    have hc : tr (fun i => tmul γ (v i)) ∈ G := hgα ▸ hconj g hg v hv
    have hdiff : tr (fun i => tmul γ (v i) - v i) ∈ G := by
      have heq : (tr (fun i => tmul γ (v i))).mul (tr (-v)) =
          tr (fun i => tmul γ (v i) - v i) := by
        rw [htr_add]
        congr 1; funext i a; simp [sub_eq_add_neg]
      rw [← heq]
      exact hmul _ hc _ (htr_neg_mem v hv)
    have htmul_γ : ∀ (i : Fin n) (a : Fin (N + 1)),
        tmul γ (v i) a - v i a = if m ≤ a.1 then v i ⟨a.1 - m, by have := a.2; omega⟩ else 0 := by
      intro i a
      have hm_ne0 : m ≠ 0 := by omega
      have hsum : tmul γ (v i) a =
          v i a + (if m ≤ a.1 then v i ⟨a.1 - m, by have := a.2; omega⟩ else 0) := by
        unfold tmul
        have h0_mem : (0 : Fin (N + 1)) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have ht0 : (if (0 : Fin (N + 1)).1 ≤ a.1 then γ 0 * v i ⟨a.1 - (0 : Fin (N + 1)).1, by have := a.2; omega⟩ else 0) = v i a := by
          simp [γ]
        rw [ht0]
        congr 1
        by_cases hma : m ≤ a.1
        · rw [ite_eq_left hma]
          have hm_mem : (⟨m, by omega⟩ : Fin (N + 1)) ∈ Finset.univ.erase 0 := by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            intro h; exact hm_ne0 (congr_arg Fin.val h)
          rw [Finset.sum_eq_single ⟨m, by omega⟩]
          · simp [γ, hma]
          · intro c hc hne
            have hcm : c.1 ≠ m := fun h => hne (Fin.ext h)
            have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
            simp [γ, hcm, hc_ne]
          · intro hnot; exact (hnot hm_mem).elim
        · rw [ite_eq_right hma]
          apply Finset.sum_eq_zero
          intro c hc
          have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
          split_ifs with hca
          · have hcm : c.1 ≠ m := by omega
            simp [γ, hcm, hc_ne]
          · rfl
      rw [hsum]; ring
    convert hdiff using 1
    ext i a
    · rfl
    · exact (htmul_γ i a).symm
  -- Step 3: every translation `tr w` lies in `G`, by induction on the number of active degrees.
  have hall_tr : ∀ (k : ℕ) (w : Fin n → Fin (N + 1) → Λ),
      (∀ i (a : Fin (N + 1)), a.1 < N + 1 - k → w i a = 0) → tr w ∈ G := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have hw0 : w = 0 := by
        funext i a
        exact hw i a (by have := a.2; omega)
      rw [hw0, htr_zero]
      exact hone
    | succ k ih =>
      intro w hw
      by_cases hk : N + 1 ≤ k
      · exact ih w (fun i a ha => hw i a (by omega))
      · let m : ℕ := N - k
        have hmN : m ≤ N := by omega
        obtain ⟨v, hvG, hv0⟩ := hstep1 (fun i => w i ⟨m, by omega⟩)
        let t : Fin n → Fin (N + 1) → Λ :=
          if m = 0 then v
          else fun i a => if m ≤ a.1 then v i ⟨a.1 - m, by have := a.2; omega⟩ else 0
        have htG : tr t ∈ G := by
          by_cases hm0 : m = 0
          · simp only [t, ite_eq_left hm0]; exact hvG
          · simp only [t, ite_eq_right hm0]; exact hshift m (by omega) hmN v hvG
        let w' : Fin n → Fin (N + 1) → Λ := w - t
        have hw'_van : ∀ i (a : Fin (N + 1)), a.1 < N + 1 - k → w' i a = 0 := by
          intro i a ha
          have ham_le : a.1 ≤ m := by omega
          by_cases hlt : a.1 < m
          · have hwa : w i a = 0 := hw i a (by omega)
            have hta : t i a = 0 := by
              by_cases hm0 : m = 0
              · omega
              · simp [t, ite_eq_right hm0, show ¬ m ≤ a.1 by omega]
            simp [w', hwa, hta]
          · have ham : a.1 = m := by omega
            have hta : t i a = w i ⟨m, by omega⟩ := by
              by_cases hm0 : m = 0
              · simp only [t, ite_eq_left hm0]
                have ha0 : a = 0 := Fin.ext (show a.1 = 0 by omega)
                rw [congr_arg (v i) ha0, hv0 i]
              · simp only [t, ite_eq_right hm0, ite_eq_left (by omega : m ≤ a.1)]
                have h0 : (⟨a.1 - m, by have := a.2; omega⟩ : Fin (N + 1)) = 0 :=
                  Fin.ext (by simp; omega)
                rw [h0, hv0 i]
            have hwa_eq : w i a = w i ⟨m, by omega⟩ := congr_arg (w i) (Fin.ext ham)
            show w i a - t i a = 0
            rw [hta, hwa_eq, sub_self]
        have hw'G : tr w' ∈ G := ih w' hw'_van
        have heq : (tr w').mul (tr t) = tr w := by
          rw [htr_add]
          congr 1; funext i a; simp [w']
        rw [← heq]
        exact hmul _ hw'G _ htG
  -- Step 4: conclude for any `g` with `g.α 0 ≠ 0`.
  intro g hg
  obtain ⟨g₁, hg₁, hg₁α⟩ := hα g.α hg
  obtain ⟨g₁i, hg₁i, hmul_id, hinv₁⟩ := hex_inv_mem g₁ hg₁
  let t : Pt n N Λ := g₁i.mul g
  have ht_α : t.α = fun c => if c.1 = 0 then 1 else 0 := by
    dsimp [t, Pt.mul]
    rw [← hg₁α]
    exact congr_arg Pt.α hinv₁
  have ht_eq : t = tr t.β := by
    ext i c
    · exact congr_fun ht_α i
    · rfl
  have htG : t ∈ G := ht_eq ▸ hall_tr (N + 1) t.β (fun i a ha => by omega)
  have hg_eq : g₁.mul t = g := by
    dsimp [t]
    rw [← Pt.mul_assoc, hmul_id, Pt.one_mul]
  rw [← hg_eq]
  exact hmul g₁ hg₁ t htG

/-- T8 (Case 1 of `thm:functional`). The coordinates of `Ψ` (all `𝒟^{[a]} ω` and
`𝒟^{[a]} f_{u_i}`, `a ≤ N`) are algebraically independent over `K(t)`. -/
theorem case1_algebraicIndependent {π : K} {u : Fin n → K} (h : Case1 (Fq := Fq) π u) :
    AlgebraicIndependent (RatFunc K) (PsiPt (Fq := Fq) (N := N) π u).coords := by
  classical
  have hKp : CharP K (ringChar Fq) := by
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    exact (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
  have hring : ringChar K = ringChar Fq := ringChar.eq K (ringChar Fq)
  have hprime : (ringChar K).Prime := by
    rw [hring]; exact CharP.char_is_prime Fq (ringChar Fq)
  haveI : Fact (ringChar K).Prime := ⟨hprime⟩
  haveI hcharL : CharP (Lam K) (ringChar K) := by
    rw [hring]
    have hR : CharP (RatFunc K) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap K (RatFunc K)) (ringChar Fq)).mp hKp
    exact (RingHom.charP_iff_charP (ratLam (K := K)) (ringChar Fq)).mp hR
  obtain ⟨hone, hmulG, hinvG⟩ := GSet_subgroup (Fq := Fq) (N := N) h
  let P : Set (Fin (N + 1) → Lam K) :=
    {α | ∃ g ∈ GSet (Fq := Fq) (N := N) π u, g.α = α}
  have hP0 : ∀ α ∈ P, α 0 ≠ 0 := by
    rintro α ⟨g, hg, rfl⟩; exact hg.1
  have hPmul : ∀ α ∈ P, ∀ β ∈ P, tmul α β ∈ P := by
    rintro α ⟨g, hg, rfl⟩ β ⟨g', hg', rfl⟩
    exact ⟨g.mul g', hmulG g hg g' hg', rfl⟩
  have hPinv : ∀ α ∈ P, ∃ β ∈ P, tmul α β = fun a => if a.1 = 0 then 1 else 0 := by
    rintro α ⟨g, hg, rfl⟩
    obtain ⟨gi, _, hgi1, _⟩ := Pt.exists_inv g hg.1
    refine ⟨gi.α, ⟨gi, hinvG g hg gi hgi1, rfl⟩, ?_⟩
    have := congr_arg Pt.α hgi1
    exact this
  have hPlam : ∀ α : Fin (N + 1) → Lam K, α 0 ≠ 0 →
      ∃ β ∈ P, lamCoords (ringChar K) β = lamCoords (ringChar K) α := by
    intro α hα
    obtain ⟨g, hg, hgl⟩ := lam_GSet_surj h α hα
    exact ⟨g.α, ⟨g, hg, rfl⟩, hgl⟩
  have hPall := units_eq_of_lam (Λ := Lam K) (ringChar K) P hP0 hPmul hPinv hPlam
  have hG : ∀ g : Pt n N (Lam K), g.α 0 ≠ 0 → g ∈ GSet (Fq := Fq) (N := N) π u :=
    subgroup_eq_univ (GSet (Fq := Fq) (N := N) π u) (fun g hg => hg.1) hone hmulG hinvG
      (fun a ha b => pi0_GSet_surj h a ha b)
      (fun α hα => hPall α hα)
  have hbot := PIdeal_eq_bot_of_GSet h hG
  exact (RingHom.injective_iff_ker_eq_bot _).mpr hbot

private lemma charP_K_ringChar_fq : CharP K (ringChar Fq) := by
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  exact (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch

private lemma Q0_eq_ringChar_pow (φ : DrinfeldData Fq K) :
    ∃ k, φ.Q0 = (ringChar Fq) ^ k := by
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
  refine ⟨k * φ.s, ?_⟩
  unfold DrinfeldData.Q0
  rw [hk, ← pow_mul, mul_comm]

private lemma two_le_Q0_aux (φ : DrinfeldData Fq K) : 2 ≤ φ.Q0 := by
  unfold DrinfeldData.Q0
  have hq : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ Fintype.card Fq ^ 1 := Nat.pow_le_pow_left hq 1
    _ ≤ Fintype.card Fq ^ φ.s := Nat.pow_le_pow_right (by omega) φ.s_pos

private noncomputable def constHom : Fq →+* K :=
  (algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))

private lemma constHom_pow_Q0_pow (φ : DrinfeldData Fq K) (c : Fq) (m : ℕ) :
    constHom (Fq := Fq) (K := K) c ^ (φ.Q0 ^ m) = constHom c := by
  have hinner : (algebraMap Fq (RatFunc Fq) c) ^ (Fintype.card Fq ^ (φ.s * m)) =
      algebraMap Fq (RatFunc Fq) c := by
    rw [← map_pow (algebraMap Fq (RatFunc Fq))]
    congr 1
    exact FiniteField.pow_card_pow (φ.s * m) c
  have hmap := map_pow (algebraMap (RatFunc Fq) K) (algebraMap Fq (RatFunc Fq) c)
    (Fintype.card Fq ^ (φ.s * m))
  calc constHom (Fq := Fq) (K := K) c ^ (φ.Q0 ^ m)
      = (algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) ^
          (Fintype.card Fq ^ (φ.s * m)) := by
          change (algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) ^
            (φ.Q0 ^ m) = _
          rw [DrinfeldData.Q0, ← pow_mul]
    _ = algebraMap (RatFunc Fq) K ((algebraMap Fq (RatFunc Fq) c) ^
          (Fintype.card Fq ^ (φ.s * m))) := hmap.symm
    _ = algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) := by rw [hinner]

private lemma addConst_const_mul (φ : DrinfeldData Fq K) (a : ℕ → K) (c : Fq) (x : K) :
    addConst φ.Q0 a (constHom (Fq := Fq) (K := K) c * x) =
      constHom c * addConst φ.Q0 a x := by
  unfold addConst
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [mul_pow, constHom_pow_Q0_pow φ c m]
  ring

private lemma carlitz_expVal_add (x y : K) :
    (carlitzData (Fq := Fq) (K := K)).expVal (x + y) =
      (carlitzData (Fq := Fq) (K := K)).expVal x +
        (carlitzData (Fq := Fq) (K := K)).expVal y := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : CharP K (ringChar Fq) := charP_K_ringChar_fq
  let φ := carlitzData (Fq := Fq) (K := K)
  obtain ⟨C₂, hC₂⟩ := DrinfeldData.exists_norm_expCoeff_le (φ := φ)
  have hx := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := K)
    (Q := φ.Q0) (r := φ.r) (a := φ.expCoeff) (C := C₂)
    (two_le_Q0_aux φ) φ.r_pos hC₂ x
  have hy := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := K)
    (Q := φ.Q0) (r := φ.r) (a := φ.expCoeff) (C := C₂)
    (two_le_Q0_aux φ) φ.r_pos hC₂ y
  exact DrinfeldData.addConst_add (Fq := Fq) (K := K) (p := ringChar Fq)
    (Q := φ.Q0) (Q0_eq_ringChar_pow φ) hx hy

private lemma carlitz_fSeries_add (x y : K) :
    (carlitzData (Fq := Fq) (K := K)).fSeries (x + y) =
      (carlitzData (Fq := Fq) (K := K)).fSeries x +
        (carlitzData (Fq := Fq) (K := K)).fSeries y := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : CharP K (ringChar Fq) := charP_K_ringChar_fq
  let φ := carlitzData (Fq := Fq) (K := K)
  ext b
  simp only [DrinfeldData.fSeries, PowerSeries.coeff_mk, map_add]
  obtain ⟨C, hC⟩ := DrinfeldData.exists_growth_funCoeff (φ := φ) b
  have hx := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := K)
    (Q := φ.Q0) (r := φ.r) (a := φ.funCoeff b) (C := C)
    (two_le_Q0_aux φ) φ.r_pos hC x
  have hy := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := K)
    (Q := φ.Q0) (r := φ.r) (a := φ.funCoeff b) (C := C)
    (two_le_Q0_aux φ) φ.r_pos hC y
  exact DrinfeldData.addConst_add (Fq := Fq) (K := K) (p := ringChar Fq)
    (Q := φ.Q0) (Q0_eq_ringChar_pow φ) hx hy

private lemma carlitz_fSeries_const_mul (c : Fq) (x : K) :
    (carlitzData (Fq := Fq) (K := K)).fSeries
        (constHom (Fq := Fq) (K := K) c * x) =
      PowerSeries.C (constHom c) *
        (carlitzData (Fq := Fq) (K := K)).fSeries x := by
  let φ := carlitzData (Fq := Fq) (K := K)
  ext b
  simp only [DrinfeldData.fSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  exact addConst_const_mul φ (φ.funCoeff b) c x

private lemma carlitz_fSeries_poly_monomial (a : Fq) (u : K) : ∀ n : ℕ,
    ∃ q : Polynomial K,
      (carlitzData (Fq := Fq) (K := K)).fSeries
          (Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K)
              (Polynomial.monomial n a) * u) =
        (((Polynomial.monomial n a).map (constHom (Fq := Fq) (K := K)) : Polynomial K) :
            PowerSeries K) *
          (carlitzData (Fq := Fq) (K := K)).fSeries u + (q : PowerSeries K) := by
  intro n
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      simp [Polynomial.monomial_zero_left, carlitz_fSeries_const_mul]
  | succ n ih =>
      letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
      let φ := carlitzData (Fq := Fq) (K := K)
      obtain ⟨q, hq⟩ := ih
      let w : K := Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K)
        (Polynomial.monomial n a) * u
      refine ⟨Polynomial.X * q + Polynomial.C (φ.expVal w), ?_⟩
      have hscalar : Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K)
          (Polynomial.monomial (n + 1) a) * u = theta Fq K * w := by
        rw [← Polynomial.monomial_mul_X n a, Polynomial.eval₂_mul, Polynomial.eval₂_X]
        simp only [w]
        ring
      have hmap : (((Polynomial.monomial (n + 1) a).map
            (constHom (Fq := Fq) (K := K)) : Polynomial K) : PowerSeries K) =
          PowerSeries.X * (((Polynomial.monomial n a).map
            (constHom (Fq := Fq) (K := K)) : Polynomial K) : PowerSeries K) := by
        rw [← Polynomial.monomial_mul_X n a]
        simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.coe_mul, Polynomial.coe_X,
          Polynomial.map_monomial, Polynomial.coe_monomial]
        ring
      rw [hscalar, DrinfeldData.fSeries_theta_mul (φ := φ) w]
      have hq' : φ.fSeries w =
          (((Polynomial.monomial n a).map (constHom (Fq := Fq) (K := K)) : Polynomial K) :
            PowerSeries K) * φ.fSeries u + (q : PowerSeries K) := hq
      rw [hq']
      rw [hmap]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
      ring

private lemma carlitz_fSeries_poly_mul (p : Polynomial Fq) (u : K) :
    ∃ q : Polynomial K,
      (carlitzData (Fq := Fq) (K := K)).fSeries
          (Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K) p * u) =
        (((p.map (constHom (Fq := Fq) (K := K)) : Polynomial K)) : PowerSeries K) *
          (carlitzData (Fq := Fq) (K := K)).fSeries u + (q : PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
      obtain ⟨q₁, hq₁⟩ := h₁
      obtain ⟨q₂, hq₂⟩ := h₂
      refine ⟨q₁ + q₂, ?_⟩
      have hsum : Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K)
          (p₁ + p₂) * u =
          Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K) p₁ * u +
            Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K) p₂ * u := by
        rw [Polynomial.eval₂_add, add_mul]
      rw [hsum, carlitz_fSeries_add, hq₁, hq₂]
      have hmap : ((((p₁ + p₂).map (constHom (Fq := Fq) (K := K)) : Polynomial K)) :
            PowerSeries K) =
          (((p₁.map (constHom (Fq := Fq) (K := K)) : Polynomial K)) : PowerSeries K) +
            (((p₂.map (constHom (Fq := Fq) (K := K)) : Polynomial K)) : PowerSeries K) := by
        simp [Polynomial.map_add, Polynomial.coe_add]
      rw [hmap]
      simp only [Polynomial.coe_add]
      ring
  | monomial n a =>
      exact carlitz_fSeries_poly_monomial a u n

private lemma eval₂_constHom_eq (p : Polynomial Fq) :
    Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K) p =
      algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) p) := by
  have h1 : Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K) p =
      algebraMap (RatFunc Fq) K
        (p.eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X) := by
    have h := Polynomial.hom_eval₂ (f := algebraMap Fq (RatFunc Fq))
      (g := algebraMap (RatFunc Fq) K) (p := p) (x := RatFunc.X)
    simpa [constHom, theta] using h.symm
  rw [h1]
  congr 1
  rw [← RatFunc.aeval_X_left_eq_algebraMap (K := Fq) p, Polynomial.aeval_def]

private lemma exists_common_denom {n : ℕ} (c : Fin n → RatFunc Fq) :
    ∃ (a : Fin n → Polynomial Fq) (d : Polynomial Fq), d ≠ 0 ∧
      ∀ i, algebraMap (Polynomial Fq) (RatFunc Fq) (a i) =
        c i * algebraMap (Polynomial Fq) (RatFunc Fq) d := by
  classical
  let den : Fin n → Polynomial Fq := fun i => RatFunc.denom (c i)
  let q : Fin n → Polynomial Fq := fun i => ∏ j ∈ Finset.univ.erase i, den j
  refine ⟨fun i => RatFunc.num (c i) * q i, ∏ j, den j, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (c i)
  · intro i
    have hd : (∏ j, den j) = den i * q i := by
      change (∏ j, den j) = den i * ∏ j ∈ Finset.univ.erase i, den j
      rw [← Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)]
    have hden_ne : den i ≠ 0 := RatFunc.denom_ne_zero (c i)
    have hq_ne : q i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (c j)
    have hdenK : algebraMap (Polynomial Fq) (RatFunc Fq) (den i) ≠ 0 := by
      intro h0
      exact hden_ne (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) (by simpa using h0))
    calc algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.num (c i) * q i)
        = algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.num (c i)) *
            algebraMap (Polynomial Fq) (RatFunc Fq) (q i) := map_mul _ _ _
      _ = (algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.num (c i)) /
            algebraMap (Polynomial Fq) (RatFunc Fq) (den i)) *
            (algebraMap (Polynomial Fq) (RatFunc Fq) (den i) *
              algebraMap (Polynomial Fq) (RatFunc Fq) (q i)) := by
            field_simp [hdenK]
      _ = c i * (algebraMap (Polynomial Fq) (RatFunc Fq) (den i) *
            algebraMap (Polynomial Fq) (RatFunc Fq) (q i)) := by
            rw [RatFunc.num_div_denom (c i)]
      _ = c i * algebraMap (Polynomial Fq) (RatFunc Fq) (den i * q i) := by
            rw [map_mul]
      _ = c i * algebraMap (Polynomial Fq) (RatFunc Fq) (∏ j, den j) := by
            rw [hd]

private lemma hasseT_zero_aux (f : PowerSeries K) : hasseT 0 f = f := by
  ext b; simp

private lemma hasseT_add_aux (a : ℕ) (f g : PowerSeries K) :
    hasseT a (f + g) = hasseT a f + hasseT a g := by
  ext b; simp [mul_add]

private lemma carlitz_fSeries_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → K) :
    (carlitzData (Fq := Fq) (K := K)).fSeries (∑ i ∈ s, v i) =
      ∑ i ∈ s, (carlitzData (Fq := Fq) (K := K)).fSeries (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 := carlitz_fSeries_add (Fq := Fq) (K := K) (0 : K) 0
      simp only [zero_add] at h0
      have h1 := congr_arg (fun x => x - (carlitzData (Fq := Fq) (K := K)).fSeries 0) h0
      simpa using h1.symm
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, carlitz_fSeries_add, ih]

private lemma hasseT_poly_coe_aux (b : ℕ) (p : Polynomial K) :
    ∃ q : Polynomial K, hasseT b (p : PowerSeries K) = (q : PowerSeries K) := by
  classical
  let q : Polynomial K := ∑ n ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (((n + b).choose b : ℕ) * p.coeff (n + b)) * Polynomial.X ^ n
  refine ⟨q, ?_⟩
  ext n
  rw [coeff_hasseT, Polynomial.coeff_coe, Polynomial.coeff_coe]
  change ((n + b).choose b : K) * p.coeff (n + b) =
    Polynomial.lcoeff K n (∑ m ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (((m + b).choose b : ℕ) * p.coeff (m + b)) * Polynomial.X ^ m)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [Ne.symm hm]
  · intro hn
    have hgt : p.natDegree < n := by
      rw [Finset.mem_range, not_lt] at hn
      omega
    have h0 : p.coeff (n + b) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]

private lemma H_poly_scalar (q : Polynomial K) :
    HahnSeries.ofPowerSeries ℤ K (q : PowerSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) q) := by
  rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  rfl

private lemma H_poly_mem (T : Subalgebra (RatFunc K) (LaurentSeries K))
    (p : Polynomial K) :
    HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K) ∈ T := by
  rw [H_poly_scalar]
  exact Subalgebra.algebraMap_mem T _

/-- Modulo lower derivatives, `hasseT r (A f)` is `A * hasseT r f`. -/
private lemma hasseT_mul_sub_mem
    (T : Subalgebra (RatFunc K) (LaurentSeries K))
    (r : ℕ) (A : Polynomial K) (f : PowerSeries K)
    (hf : ∀ b, b < r → HahnSeries.ofPowerSeries ℤ K (hasseT b f) ∈ T) :
    HahnSeries.ofPowerSeries ℤ K (hasseT r ((A : PowerSeries K) * f)) -
      algebraMap (RatFunc K) (LaurentSeries K)
          (algebraMap (Polynomial K) (RatFunc K) A) *
        HahnSeries.ofPowerSeries ℤ K (hasseT r f) ∈ T := by
  rw [hasseT_mul]
  have hHsum : HahnSeries.ofPowerSeries ℤ K
      (∑ i ∈ Finset.range (r + 1),
        hasseT i (A : PowerSeries K) * hasseT (r - i) f) =
      ∑ i ∈ Finset.range (r + 1),
        HahnSeries.ofPowerSeries ℤ K (hasseT i (A : PowerSeries K)) *
          HahnSeries.ofPowerSeries ℤ K (hasseT (r - i) f) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
  rw [hHsum, Finset.sum_range_succ']
  rw [Nat.sub_zero]
  have hterm0 : HahnSeries.ofPowerSeries ℤ K (hasseT 0 (A : PowerSeries K)) =
      algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) A) := by
    rw [hasseT_zero_aux, H_poly_scalar]
  rw [hterm0, add_sub_cancel_right]
  refine T.sum_mem fun i hi => ?_
  rw [Finset.mem_range] at hi
  refine T.mul_mem ?_ (hf (r - (i + 1)) (by omega))
  obtain ⟨q, hq⟩ := hasseT_poly_coe_aux (i + 1) A
  rw [hq]
  exact H_poly_mem T q

private lemma hasseT_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ℕ)
    (f : ι → PowerSeries K) :
    hasseT a (∑ i ∈ s, f i) = ∑ i ∈ s, hasseT a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasseT]; ext b; simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hasseT_add_aux, ih]

/-- A polynomial relation yields a relation among leading Hasse derivatives modulo lower order terms. -/
private lemma relation_mod_subalgebra
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Subalgebra (RatFunc K) (LaurentSeries K))
    (r : ℕ) (D : Polynomial K) (A : ι → Polynomial K)
    (fπ : PowerSeries K) (f : ι → PowerSeries K) (qD qS : Polynomial K)
    (hrel : (D : PowerSeries K) * fπ + (qD : PowerSeries K) =
      (∑ i, (A i : PowerSeries K) * f i) + (qS : PowerSeries K))
    (hπ : ∀ b, b < r → HahnSeries.ofPowerSeries ℤ K (hasseT b fπ) ∈ T)
    (hf : ∀ i, ∀ b, b < r → HahnSeries.ofPowerSeries ℤ K (hasseT b (f i)) ∈ T) :
    algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) D) *
        HahnSeries.ofPowerSeries ℤ K (hasseT r fπ) -
      (∑ i, algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) (A i)) *
        HahnSeries.ofPowerSeries ℤ K (hasseT r (f i))) ∈ T := by
  classical
  let H : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K
  let scD : LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K)
    (algebraMap (Polynomial K) (RatFunc K) D)
  let scA : ι → LaurentSeries K := fun i =>
    algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) (A i))
  let X : LaurentSeries K := H (hasseT r ((D : PowerSeries K) * fπ))
  let Y : LaurentSeries K := ∑ i, H (hasseT r ((A i : PowerSeries K) * f i))
  let QD : LaurentSeries K := H (hasseT r (qD : PowerSeries K))
  let QS : LaurentSeries K := H (hasseT r (qS : PowerSeries K))
  let leadπ : LaurentSeries K := scD * H (hasseT r fπ)
  let leadSum : LaurentSeries K := ∑ i, scA i * H (hasseT r (f i))
  have hstep : hasseT r ((D : PowerSeries K) * fπ + (qD : PowerSeries K)) =
      hasseT r ((∑ i, (A i : PowerSeries K) * f i) + (qS : PowerSeries K)) := by
    rw [hrel]
  rw [hasseT_add_aux, hasseT_add_aux, hasseT_sum_aux] at hstep
  have hstepH : X + QD = Y + QS := by
    have hmap := congrArg H hstep
    simpa [H, X, Y, QD, QS, map_add, map_sum] using hmap
  have hDmem : X - leadπ ∈ T := by
    simpa [H, X, leadπ, scD] using hasseT_mul_sub_mem T r D fπ hπ
  have hAmem : ∀ i, H (hasseT r ((A i : PowerSeries K) * f i)) -
      scA i * H (hasseT r (f i)) ∈ T := fun i => by
    simpa [H, scA] using hasseT_mul_sub_mem T r (A i) (f i) (hf i)
  have hQDmem : QD ∈ T := by
    obtain ⟨q, hq⟩ := hasseT_poly_coe_aux r qD
    have hq' : QD = H (q : PowerSeries K) := by
      simp [QD, H, hq]
    rw [hq']
    exact H_poly_mem T q
  have hQSmem : QS ∈ T := by
    obtain ⟨q, hq⟩ := hasseT_poly_coe_aux r qS
    have hq' : QS = H (q : PowerSeries K) := by
      simp [QS, H, hq]
    rw [hq']
    exact H_poly_mem T q
  have hXY : X - Y = QS - QD := by
    linear_combination hstepH
  have hYdiff : Y - leadSum ∈ T := by
    have hsum : Y - leadSum =
        ∑ i, (H (hasseT r ((A i : PowerSeries K) * f i)) -
          scA i * H (hasseT r (f i))) := by
      simp [Y, leadSum, Finset.sum_sub_distrib]
    rw [hsum]
    exact T.sum_mem fun i _ => hAmem i
  have heq : leadπ - leadSum =
      (leadπ - X) + (QS - QD) + (Y - leadSum) := by
    have h1 : leadπ - leadSum = (leadπ - X) + (X - Y) + (Y - leadSum) := by ring
    rw [h1, hXY]
  change leadπ - leadSum ∈ T
  rw [heq]
  refine T.add_mem (T.add_mem ?_ ?_) hYdiff
  · have hneg : leadπ - X = -(X - leadπ) := by ring
    rw [hneg]
    exact T.neg_mem hDmem
  · exact T.sub_mem hQSmem hQDmem

/-- After clearing denominators, `fSeries` satisfies a finite polynomial relation over `Fq`. -/
private lemma carlitz_fSeries_common_relation
    {n : ℕ} (π : K) (u : Fin n → K) (c : Fin n → RatFunc Fq)
    (hπ : π = ∑ i, algebraMap (RatFunc Fq) K (c i) * u i)
    (a : Fin n → Polynomial Fq) (d : Polynomial Fq) (hd_ne : d ≠ 0)
    (hden : ∀ i, algebraMap (Polynomial Fq) (RatFunc Fq) (a i) =
      c i * algebraMap (Polynomial Fq) (RatFunc Fq) d) :
    ∃ qD qS : Polynomial K,
      (((d.map (constHom (Fq := Fq) (K := K)) : Polynomial K) : PowerSeries K)) *
          (carlitzData (Fq := Fq) (K := K)).fSeries π + (qD : PowerSeries K) =
        (∑ i, (((a i).map (constHom (Fq := Fq) (K := K)) : Polynomial K) :
            PowerSeries K) *
          (carlitzData (Fq := Fq) (K := K)).fSeries (u i)) + (qS : PowerSeries K) := by
  classical
  let φ := carlitzData (Fq := Fq) (K := K)
  let dEval : K := Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K) d
  let aEval : Fin n → K := fun i =>
    Polynomial.eval₂ (constHom (Fq := Fq) (K := K)) (theta Fq K) (a i)
  let D : Polynomial K := d.map (constHom (Fq := Fq) (K := K))
  let A : Fin n → Polynomial K := fun i => (a i).map (constHom (Fq := Fq) (K := K))
  have hdK : dEval = algebraMap (RatFunc Fq) K
      (algebraMap (Polynomial Fq) (RatFunc Fq) d) := eval₂_constHom_eq d
  have haK : ∀ i, aEval i = algebraMap (RatFunc Fq) K
      (algebraMap (Polynomial Fq) (RatFunc Fq) (a i)) := fun i => eval₂_constHom_eq (a i)
  have hscaled : dEval * π = ∑ i, aEval i * u i := by
    rw [hπ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdenK := congrArg (algebraMap (RatFunc Fq) K) (hden i)
    rw [map_mul] at hdenK
    rw [haK i, hdK, hdenK]
    ring
  obtain ⟨qD, hqD⟩ := carlitz_fSeries_poly_mul d π
  choose q hq using fun i => carlitz_fSeries_poly_mul (a i) (u i)
  refine ⟨qD, ∑ i, q i, ?_⟩
  have hleft : φ.fSeries (dEval * π) =
      (D : PowerSeries K) * φ.fSeries π + (qD : PowerSeries K) := by
    simpa [φ, dEval, D] using hqD
  have hqi : ∀ i, φ.fSeries (aEval i * u i) =
      (A i : PowerSeries K) * φ.fSeries (u i) + (q i : PowerSeries K) := fun i => by
    simpa [φ, aEval, A] using hq i
  have hsum := carlitz_fSeries_sum (Fq := Fq) (K := K) (Finset.univ : Finset (Fin n))
    (fun i => aEval i * u i)
  have hfs := congrArg φ.fSeries hscaled
  rw [hleft, hsum] at hfs
  have hsumq : ((∑ i, q i : Polynomial K) : PowerSeries K) =
      ∑ i, (q i : PowerSeries K) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    change Polynomial.coeToPowerSeries.ringHom (∑ i, q i) = _
    rw [map_sum]
    rfl
  calc (D : PowerSeries K) * φ.fSeries π + (qD : PowerSeries K)
      = ∑ i, φ.fSeries (aEval i * u i) := hfs
    _ = ∑ i, ((A i : PowerSeries K) * φ.fSeries (u i) + (q i : PowerSeries K)) := by
        refine Finset.sum_congr rfl fun i _ => hqi i
    _ = (∑ i, (A i : PowerSeries K) * φ.fSeries (u i)) +
          ∑ i, (q i : PowerSeries K) := Finset.sum_add_distrib
    _ = (∑ i, (A i : PowerSeries K) * φ.fSeries (u i)) +
          ((∑ i, q i : Polynomial K) : PowerSeries K) := by rw [hsumq]

/-- If `S` and `Y` generate the same `L`-subalgebra and `S` is independent, then `Y` is independent. -/
private lemma algebraicIndependent_of_subalgebra_span
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Y : ι → LaurentSeries K)
    (hS : AlgebraicIndependent (RatFunc K) S)
    (hS_mem : ∀ i, S i ∈ Algebra.adjoin (RatFunc K) (Set.range Y))
    (hY_mem : ∀ i, Y i ∈ Algebra.adjoin (RatFunc K) (Set.range S)) :
    AlgebraicIndependent (RatFunc K) Y := by
  classical
  let L := RatFunc K
  let A : Subalgebra L (LaurentSeries K) := Algebra.adjoin L (Set.range S)
  have hAS_le_AY : A ≤ Algebra.adjoin L (Set.range Y) := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases hx with ⟨i, rfl⟩
    exact hS_mem i
  have hAY_le_AS : Algebra.adjoin L (Set.range Y) ≤ A := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases hx with ⟨i, rfl⟩
    exact hY_mem i
  have hAY_eq : Algebra.adjoin L (Set.range Y) = A := le_antisymm hAY_le_AS hAS_le_AY
  let sA : ι → A := fun i => ⟨S i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let yA : ι → A := fun i => ⟨Y i, by
    have h : Y i ∈ Algebra.adjoin L (Set.range Y) := Algebra.subset_adjoin (Set.mem_range_self i)
    rw [hAY_eq] at h
    exact h⟩
  haveI : FaithfulSMul L A :=
    (faithfulSMul_iff_algebraMap_injective L A).mpr fun a b h =>
      (RingHom.injective (algebraMap L (LaurentSeries K))) (congr_arg Subtype.val h)
  have hS_A : AlgebraicIndependent L sA := by
    have hcomp : AlgebraicIndependent L (fun i => A.val (sA i)) := by
      simpa [sA] using hS
    exact AlgebraicIndependent.of_comp (f := A.val) (x := sA) hcomp
  let B : Subalgebra L A := Algebra.adjoin L (Set.range yA)
  have hAdj_eq : B = ⊤ := by
    have hBmap : B.map A.val = A.val.range := by
      rw [AlgHom.map_adjoin]
      have himg : A.val '' Set.range yA = Set.range Y := by
        ext x
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨yA i, ⟨i, rfl⟩, rfl⟩
      rw [himg]
      exact hAY_eq.trans (Subalgebra.range_val (S := A)).symm
    have htopmap : (⊤ : Subalgebra L A).map A.val = A.val.range := by
      rw [Algebra.map_top]
    have hcmp : B.map A.val = (⊤ : Subalgebra L A).map A.val := by
      rw [hBmap, htopmap]
    rw [eq_top_iff]
    intro x _
    have hx : A.val x ∈ B.map A.val := by
      rw [hcmp]
      exact ⟨x, trivial, rfl⟩
    rcases hx with ⟨b, hb, hbx⟩
    have hbeq : b = x := Subtype.ext hbx
    simpa [hbeq] using hb
  haveI : Algebra.IsAlgebraic B A := by
    rw [hAdj_eq]
    refine ⟨fun x => ?_⟩
    exact ⟨Polynomial.X - Polynomial.C ⟨x, by simp⟩, Polynomial.X_sub_C_ne_zero _, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self x⟩
  have hTB : IsTranscendenceBasis L yA :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite L yA hS_A.lift_cardinalMk_le_trdeg
  have hYA : AlgebraicIndependent L yA := hTB.1
  have hmap : AlgebraicIndependent L (fun i => A.val (yA i)) :=
    hYA.map' Subtype.val_injective
  simpa [yA] using hmap

private lemma constHom_injective : Function.Injective (constHom (Fq := Fq) (K := K)) := by
  intro a b h
  apply RingHom.injective (algebraMap Fq (RatFunc Fq))
  exact RingHom.injective (algebraMap (RatFunc Fq) K) h

private lemma poly_map_constHom_ne_zero (p : Polynomial Fq) (hp : p ≠ 0) :
    p.map (constHom (Fq := Fq) (K := K)) ≠ 0 := by
  intro h0
  apply hp
  exact Polynomial.map_injective (constHom (Fq := Fq) (K := K)) constHom_injective
    (by simpa using h0)

private lemma poly_scalar_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) p) ≠ 0 := by
  intro h0
  have h1 : algebraMap (Polynomial K) (RatFunc K) p = 0 :=
    RingHom.injective (algebraMap (RatFunc K) (LaurentSeries K)) (by simpa using h0)
  exact hp (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h1))

/-- Membership of a scalar multiple by a nonzero rational function implies membership. -/
private lemma mem_of_poly_scalar_mul_mem
    (T : Subalgebra (RatFunc K) (LaurentSeries K))
    {p : Polynomial K} (hp : p ≠ 0) {x : LaurentSeries K}
    (hx : algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) p) * x ∈ T) : x ∈ T := by
  let r : RatFunc K := algebraMap (Polynomial K) (RatFunc K) p
  have hr : algebraMap (RatFunc K) (LaurentSeries K) r ≠ 0 := poly_scalar_ne_zero hp
  have hr_ne : r ≠ 0 := fun h0 => hr (by rw [h0, map_zero])
  have hinv_eq : (algebraMap (RatFunc K) (LaurentSeries K) r)⁻¹ =
      algebraMap (RatFunc K) (LaurentSeries K) r⁻¹ :=
    (map_inv₀ (algebraMap (RatFunc K) (LaurentSeries K)) r).symm
  have hinv : (algebraMap (RatFunc K) (LaurentSeries K) r)⁻¹ *
      (algebraMap (RatFunc K) (LaurentSeries K) r * x) = x := by
    rw [hinv_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr_ne, map_one, one_mul]
  rw [← hinv, hinv_eq]
  exact T.mul_mem (Subalgebra.algebraMap_mem T r⁻¹) hx

/-- A relation modulo a subalgebra isolates one scalar multiple of an unknown. -/
private lemma isolate_term_mem
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Subalgebra (RatFunc K) (LaurentSeries K))
    (i0 : ι) (scD : LaurentSeries K) (scA : ι → LaurentSeries K)
    (Sπ : LaurentSeries K) (Y : ι → LaurentSeries K)
    (hscD : scD ∈ T)
    (hscA : ∀ i, scA i ∈ T)
    (hdiff : scD * Sπ - (∑ i, scA i * Y i) ∈ T)
    (hSπ : Sπ ∈ T)
    (hY : ∀ i, i ≠ i0 → Y i ∈ T) :
    scA i0 * Y i0 ∈ T := by
  classical
  let term : ι → LaurentSeries K := fun i => scA i * Y i
  have hsplit : (∑ i, term i) = term i0 + ∑ i ∈ Finset.univ.erase i0, term i :=
    (Finset.add_sum_erase Finset.univ term (Finset.mem_univ i0)).symm
  have hdiff' : scD * Sπ - (term i0 + ∑ i ∈ Finset.univ.erase i0, term i) ∈ T := by
    rw [← hsplit]
    exact hdiff
  have hlead : scD * Sπ ∈ T := T.mul_mem hscD hSπ
  have hrest : (∑ i ∈ Finset.univ.erase i0, term i) ∈ T := by
    refine T.sum_mem fun i hi => ?_
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    exact T.mul_mem (hscA i) (hY i hne)
  have hterm : term i0 = scD * Sπ - (∑ i ∈ Finset.univ.erase i0, term i) -
      (scD * Sπ - (term i0 + ∑ i ∈ Finset.univ.erase i0, term i)) := by ring
  change term i0 ∈ T
  rw [hterm]
  exact T.sub_mem (T.sub_mem hlead hrest) hdiff'

set_option maxHeartbeats 800000 in
/-- DT9 case where the period lies in the span of the inputs. -/
private theorem general_algebraicIndependent_span_case
    {N : ℕ} {m : ℕ} (π : K) (u : Fin (m + 1) → K)
    (hli : LinearIndependent (RatFunc Fq) u)
    (hne : π ≠ 0) (hper : (carlitzData (Fq := Fq) (K := K)).expVal π = 0)
    (c : Fin (m + 1) → RatFunc Fq)
    (hπ : π = ∑ i, algebraMap (RatFunc Fq) K (c i) * u i)
    (i0 : Fin (m + 1)) (hc0 : c i0 ≠ 0) :
    AlgebraicIndependent (RatFunc K) (fun ia : Fin (m + 1) × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ K
        (hasseT ia.2.1 ((carlitzData (Fq := Fq) (K := K)).fSeries (u ia.1))) :
          LaurentSeries K)) := by
  classical
  let φ := carlitzData (Fq := Fq) (K := K)
  let e : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv' i0
  let w : Fin m → K := fun j => u (i0.succAbove j)
  have hli_option : LinearIndependent (RatFunc Fq)
      (fun o : Option (Fin m) => u (e.symm o)) := by
    have h := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using h
  have hop := (linearIndependent_option).mp hli_option
  have hcomp_eq : ((fun o : Option (Fin m) => u (e.symm o)) ∘ some) = w := by
    funext j; simp [w, e]
  have hnone_eq : u (e.symm none) = u i0 := by simp [e]
  have hnot_u : u i0 ∉ Submodule.span (RatFunc Fq) (Set.range w) := by
    intro hmem
    apply hop.2
    rw [hnone_eq, hcomp_eq]
    exact hmem
  have hli_w : LinearIndependent (RatFunc Fq) w := by
    have h1 := hop.1
    rw [hcomp_eq] at h1
    exact h1
  have hnot : π ∉ Submodule.span (RatFunc Fq) (Set.range w) := by
    intro hmem
    have hreindex : (∑ i : Fin (m + 1), c i • u i) =
        ∑ o : Option (Fin m), c (e.symm o) • u (e.symm o) := by
      exact (Equiv.sum_comp e.symm (fun i : Fin (m + 1) => c i • u i)).symm
    have hsum_opt : ∑ o : Option (Fin m), c (e.symm o) • u (e.symm o) =
        c i0 • u i0 + ∑ j : Fin m, c (i0.succAbove j) • w j := by
      rw [Fintype.sum_option]
      simp [w, e]
    have hπ_smul : π = ∑ i : Fin (m + 1), c i • u i := by
      simpa [Algebra.smul_def] using hπ
    have hπsum : π = c i0 • u i0 + ∑ j : Fin m, c (i0.succAbove j) • w j := by
      rw [hπ_smul, hreindex, hsum_opt]
    have hrest_mem : (∑ j : Fin m, c (i0.succAbove j) • w j) ∈
        Submodule.span (RatFunc Fq) (Set.range w) := by
      refine Submodule.sum_mem _ fun j _ => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hterm_mem : c i0 • u i0 ∈ Submodule.span (RatFunc Fq) (Set.range w) := by
      have hsub : c i0 • u i0 = π - ∑ j : Fin m, c (i0.succAbove j) • w j := by
        rw [hπsum]; abel
      rw [hsub]
      exact Submodule.sub_mem _ hmem hrest_mem
    have hinv_mem : (c i0)⁻¹ • (c i0 • u i0) ∈ Submodule.span (RatFunc Fq) (Set.range w) :=
      Submodule.smul_mem _ _ hterm_mem
    have hcancel : (c i0)⁻¹ • (c i0 • u i0) = u i0 := by
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hcancel] at hinv_mem
    exact hnot_u hinv_mem
  have hli_cons : LinearIndependent (RatFunc Fq) (Fin.cons π w : Fin (m + 1) → K) := by
    rw [linearIndependent_finCons]
    exact ⟨hli_w, hnot⟩
  have hc : Case1 (Fq := Fq) (K := K) π w := ⟨hne, hper, hli_cons⟩
  have hcase := case1_algebraicIndependent (Fq := Fq) (K := K) (N := N) (π := π) (u := w) hc
  let eprod : Fin (m + 1) × Fin (N + 1) ≃ Option (Fin m) × Fin (N + 1) :=
    Equiv.prodCongr e (Equiv.refl (Fin (N + 1)))
  let S : Fin (m + 1) × Fin (N + 1) → LaurentSeries K := fun ia =>
    (PsiPt (Fq := Fq) (N := N) π w).coords (eprod ia)
  have hS : AlgebraicIndependent (RatFunc K) S := by
    have hSe : AlgebraicIndependent (RatFunc K)
        ((PsiPt (Fq := Fq) (N := N) π w).coords ∘ eprod) :=
      (algebraicIndependent_equiv eprod).mpr hcase
    simpa [S, Function.comp_def] using hSe
  let Y : Fin (m + 1) × Fin (N + 1) → LaurentSeries K := fun ia =>
    HahnSeries.ofPowerSeries ℤ K (hasseT ia.2.1 (φ.fSeries (u ia.1)))
  have hS_i0 : ∀ a : Fin (N + 1), S (i0, a) =
      HahnSeries.ofPowerSeries ℤ K (hasseT a.1 (φ.fSeries π)) := by
    intro a
    simp [S, eprod, e, PsiPt, Pt.coords, φ, w]
  have hS_eq_Y : ∀ (i : Fin (m + 1)), i ≠ i0 → ∀ a : Fin (N + 1),
      S (i, a) = Y (i, a) := by
    intro i hi a
    cases h_ei : e i with
    | none =>
        exfalso
        apply hi
        have h := congrArg e.symm h_ei
        simpa [e] using h
    | some j =>
        have hi_eq : i = i0.succAbove j := by
          have h := congrArg e.symm h_ei
          simpa [e] using h
        have h_e_succ : e (i0.succAbove j) = some j := by simp [e]
        simp [S, Y, eprod, PsiPt, Pt.coords, φ, w, hi_eq, h_e_succ]
  obtain ⟨a, d, hd_ne, hden⟩ := exists_common_denom (Fq := Fq) c
  have hdRat_ne : algebraMap (Polynomial Fq) (RatFunc Fq) d ≠ 0 := by
    intro h0
    exact hd_ne (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) (by simpa using h0))
  have ha0_ne : a i0 ≠ 0 := by
    intro h0
    have h0' : algebraMap (Polynomial Fq) (RatFunc Fq) (a i0) = 0 := by simp [h0]
    rw [hden i0] at h0'
    exact hc0 ((mul_eq_zero.mp h0').resolve_right hdRat_ne)
  let D : Polynomial K := d.map (constHom (Fq := Fq) (K := K))
  let A : Fin (m + 1) → Polynomial K := fun i =>
    (a i).map (constHom (Fq := Fq) (K := K))
  have hD_ne : D ≠ 0 := by
    exact poly_map_constHom_ne_zero d hd_ne
  have hA0_ne : A i0 ≠ 0 := by
    exact poly_map_constHom_ne_zero (a i0) ha0_ne
  obtain ⟨qD, qS, hrel⟩ := carlitz_fSeries_common_relation π u c hπ a d hd_ne hden
  let scD : LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K)
    (algebraMap (Polynomial K) (RatFunc K) D)
  let scA : Fin (m + 1) → LaurentSeries K := fun i =>
    algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) (A i))
  let TY : Subalgebra (RatFunc K) (LaurentSeries K) :=
    Algebra.adjoin (RatFunc K) (Set.range S)
  have hS_in_TY : ∀ ia, S ia ∈ TY := fun ia =>
    Algebra.subset_adjoin (Set.mem_range_self (f := S) ia)
  have hY_i0 : ∀ (r : ℕ) (hr : r < N + 1), Y (i0, ⟨r, hr⟩) ∈ TY := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      have hπ_low : ∀ b, b < r →
          HahnSeries.ofPowerSeries ℤ K (hasseT b (φ.fSeries π)) ∈ TY := by
        intro b hb
        have hbN : b < N + 1 := lt_trans hb hr
        rw [← hS_i0 ⟨b, hbN⟩]
        exact hS_in_TY (i0, ⟨b, hbN⟩)
      have hf_low : ∀ i, ∀ b, b < r →
          HahnSeries.ofPowerSeries ℤ K (hasseT b (φ.fSeries (u i))) ∈ TY := by
        intro i b hb
        have hbN : b < N + 1 := lt_trans hb hr
        by_cases hi : i = i0
        · subst hi
          have hmem := ih b hb hbN
          simpa [Y, φ] using hmem
        · have hSrange : S (i, ⟨b, hbN⟩) ∈ TY := hS_in_TY (i, ⟨b, hbN⟩)
          have heq := hS_eq_Y i hi ⟨b, hbN⟩
          have hy : Y (i, ⟨b, hbN⟩) ∈ TY := by
            rw [← heq]; exact hSrange
          simpa [Y, φ] using hy
      have hstep := relation_mod_subalgebra TY r D A
        (φ.fSeries π) (fun i => φ.fSeries (u i)) qD qS hrel hπ_low hf_low
      let Yr : Fin (m + 1) → LaurentSeries K := fun i =>
        HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries (u i)))
      have hSπ : HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries π)) ∈ TY := by
        rw [← hS_i0 ⟨r, hr⟩]
        exact hS_in_TY (i0, ⟨r, hr⟩)
      have hy_other : ∀ i : Fin (m + 1), i ≠ i0 → Yr i ∈ TY := by
        intro i hi
        have hSrange : S (i, ⟨r, hr⟩) ∈ TY := hS_in_TY (i, ⟨r, hr⟩)
        have heq := hS_eq_Y i hi ⟨r, hr⟩
        have hy : Y (i, ⟨r, hr⟩) ∈ TY := by rw [← heq]; exact hSrange
        simpa [Yr, Y, φ] using hy
      have hiso := isolate_term_mem TY i0 scD scA
        (HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries π))) Yr
        (Subalgebra.algebraMap_mem TY _) (fun i => Subalgebra.algebraMap_mem TY _)
        (by simpa [scD, scA, Yr] using hstep) hSπ hy_other
      have hmul : scA i0 * Yr i0 ∈ TY := by
        simpa [scA] using hiso
      have hfinal := mem_of_poly_scalar_mul_mem TY hA0_ne (by simpa [scA] using hmul)
      simpa [Y, Yr, φ] using hfinal
  have hY_mem : ∀ ia, Y ia ∈ Algebra.adjoin (RatFunc K) (Set.range S) := by
    rintro ⟨i, a⟩
    by_cases hi : i = i0
    · subst hi
      have h := hY_i0 a.1 a.2
      simpa [Y, φ] using h
    · have h := hS_eq_Y i hi a
      rw [← h]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := S) (i, a))
  let TS : Subalgebra (RatFunc K) (LaurentSeries K) :=
    Algebra.adjoin (RatFunc K) (Set.range Y)
  have hY_in_TS : ∀ ia, Y ia ∈ TS := fun ia =>
    Algebra.subset_adjoin (Set.mem_range_self (f := Y) ia)
  have hπ_mem : ∀ (r : ℕ) (hr : r < N + 1),
      HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries π)) ∈ TS := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      have hπ_low : ∀ b, b < r →
          HahnSeries.ofPowerSeries ℤ K (hasseT b (φ.fSeries π)) ∈ TS := by
        intro b hb
        exact ih b hb (lt_trans hb hr)
      have hf_low : ∀ i, ∀ b, b < r →
          HahnSeries.ofPowerSeries ℤ K (hasseT b (φ.fSeries (u i))) ∈ TS := by
        intro i b hb
        have hbN : b < N + 1 := lt_trans hb hr
        have hy : Y (i, ⟨b, hbN⟩) ∈ TS := hY_in_TS (i, ⟨b, hbN⟩)
        simpa [Y, φ] using hy
      have hstep := relation_mod_subalgebra TS r D A
        (φ.fSeries π) (fun i => φ.fSeries (u i)) qD qS hrel hπ_low hf_low
      let Yr : Fin (m + 1) → LaurentSeries K := fun i =>
        HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries (u i)))
      have hsum : (∑ i, scA i * Yr i) ∈ TS := by
        refine TS.sum_mem fun i _ => ?_
        have hy : Yr i ∈ TS := by
          have hmem := hY_in_TS (i, ⟨r, hr⟩)
          simpa [Yr, Y, φ] using hmem
        exact TS.mul_mem (Subalgebra.algebraMap_mem TS _) hy
      have hlead : scD * HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries π)) ∈ TS := by
        have heq : scD * HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries π)) =
            (scD * HahnSeries.ofPowerSeries ℤ K (hasseT r (φ.fSeries π)) -
              ∑ i, scA i * Yr i) + ∑ i, scA i * Yr i := by ring
        rw [heq]
        refine TS.add_mem ?_ hsum
        simpa [scD, scA, Yr] using hstep
      have hmem := mem_of_poly_scalar_mul_mem TS hD_ne (by simpa [scD] using hlead)
      simpa [φ] using hmem
  have hS_mem : ∀ ia, S ia ∈ Algebra.adjoin (RatFunc K) (Set.range Y) := by
    rintro ⟨i, a⟩
    by_cases hi : i = i0
    · subst hi
      have h := hπ_mem a.1 a.2
      rw [hS_i0 a]
      exact h
    · have h := hS_eq_Y i hi a
      rw [h]
      exact hY_in_TS (i, a)
  exact algebraicIndependent_of_subalgebra_span (K := K) S Y hS hS_mem hY_mem

/-- T9 (general case). If `u_1..u_n` are linearly independent over `k` (the period may lie in
their span), the `𝒟^{[a]} f_{u_i}` (`a ≤ N`) are algebraically independent over `K(t)`
(change of basis with `f_{c(θ)u} - c(t) f_u ∈ K[t]`, last paragraph of the proof). -/
theorem general_algebraicIndependent (u : Fin n → K) (hli : LinearIndependent (RatFunc Fq) u) :
    AlgebraicIndependent (RatFunc K) (fun ia : Fin n × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ K
        (hasseT ia.2.1 ((carlitzData (Fq := Fq) (K := K)).fSeries (u ia.1))) : LaurentSeries K)) := by
  classical
  let φ := carlitzData (Fq := Fq) (K := K)
  obtain ⟨π, hπ0, hπper, _, _, _⟩ := exists_carlitz_period (Fq := Fq) (K := K)
  rcases n with _ | m
  · haveI : IsEmpty (Fin 0 × Fin (N + 1)) := ⟨fun x => Fin.elim0 x.1⟩
    exact algebraicIndependent_empty_type
  · by_cases hmem : π ∈ Submodule.span (RatFunc Fq) (Set.range u)
    · obtain ⟨c, hcsum⟩ := (Submodule.mem_span_range_iff_exists_fun
        (R := RatFunc Fq) (v := u) (x := π)).mp hmem
      have hπ : π = ∑ i, algebraMap (RatFunc Fq) K (c i) * u i := by
        rw [← hcsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def]
      have hex : ∃ i0, c i0 ≠ 0 := by
        by_contra h
        push_neg at h
        apply hπ0
        rw [hπ]
        simp [h]
      obtain ⟨i0, hc0⟩ := hex
      have htarget := general_algebraicIndependent_span_case (Fq := Fq) (K := K)
        (N := N) (m := m) π u hli hπ0 hπper c hπ i0 hc0
      simpa [φ] using htarget
    · have hc1 : Case1 (Fq := Fq) (K := K) π u := by
        refine ⟨hπ0, hπper, ?_⟩
        rw [linearIndependent_finCons]
        exact ⟨hli, hmem⟩
      have hcase := case1_algebraicIndependent (Fq := Fq) (K := K) (N := N)
        (π := π) (u := u) hc1
      let f : Fin (m + 1) × Fin (N + 1) → Idx (m + 1) N :=
        fun ia => (some ia.1, ia.2)
      have hf_inj : Function.Injective f := by
        intro a b h
        have h1 : a.1 = b.1 := Option.some.inj (congrArg (fun z : Idx (m + 1) N => z.1) h)
        have h2 : a.2 = b.2 := congrArg (fun z : Idx (m + 1) N => z.2) h
        exact Prod.ext h1 h2
      have hind := hcase.comp f hf_inj
      simpa [Function.comp_def, f, PsiPt, Pt.coords, φ] using hind


end DenisAxSchanuel.Torsor
