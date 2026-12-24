module

public import UnifiedDrinfeldSchanuel.Denis.MultiRankZeroth
public import UnifiedDrinfeldSchanuel.Denis.Torsor

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# The torsor argument for several Carlitz ranks (PB-F3, statement-first split)

Preprint (master `main.tex`), §`sec:scalar`: Lemma `lem:torsor` and the first half (Case 1) of the
proof of Proposition `thm:functional`, for blocks `k : κ` of distinct ranks `ρ k`, with a common
truncation order `N`.

The group is `H = ∏_k H_k`, `H_k = T^× ⋉ T^{n_k}`, `T = 𝖪[ε]/(ε^{N+1})`, `𝖪 = 𝔽_Q(t)`
(`Q = q^s`, `s = lcm ρ`). Points of `H` are families `k ↦ Torsor.Pt (n k) N R` (`PPt`), with the
blockwise product. This file mirrors T1-T10 of `Denis/Torsor.lean`:

* T2 (`Torsor.ideal_eq_map_fixed`) is reused unchanged, for `σ = σ_Q` on `M((t))`.
* T3a-d (`JIdealP_eq_map`, `GSetP_subgroup`, `XSetP_eq`, `PIdealP_eq_bot_of_GSetP`): `lem:torsor`
  for `H`; the proofs of `Torsor.lean` go through blockwise, with `fixed_frac` (`lem:fixed` for
  `σ_Q`) in place of D1b.
* T4/T5 (`pi0_GSetP_surj`, `lam_GSetP_surj`): from `zeroth_multiRank_core` and
  `ghost_multiRank_core` with the density lemmas `Torsor.dense_image_of_algebraicIndependent`,
  `Torsor.image_contains_basicOpen`, `Torsor.direct_eq_univ`, `Torsor.semidirect_eq_univ`
  (all stated for an arbitrary index type, so they apply to the product).
* T7 (`units_eq_of_lamP`, `subgroup_eq_univP`): product versions of `Torsor.units_eq_of_lam` and
  `Torsor.subgroup_eq_univ` (the `p`-power iteration and the Nakayama argument are blockwise; the
  commutator uses one `c ∈ Λ \ {0,1}` in all blocks at once).
* T8 (`case1_coords`): the coordinates of `Ψ` are algebraically independent; `case1_multiRank` in
  `PhaseB.lean` is its reindexing.
-/

namespace DenisAxSchanuel

namespace MRT

open MvPolynomial DenisAxSchanuel.Torsor
open scoped RatFunc
variable {κ : Type*} (n : κ → ℕ) (N : ℕ)

/-- Points of `H = ∏_k H_k`. -/
abbrev PPt (R : Type*) := ∀ k, Pt (n k) N R

/-- Coordinates of `H`. -/
abbrev PIdx := Σ k, Idx (n k) N

variable {n N}

namespace PPt

variable {R : Type*} [CommRing R]

/-- Blockwise product. -/
def mul (x y : PPt n N R) : PPt n N R := fun k => (x k).mul (y k)

/-- Identity. -/
def one : PPt n N R := fun _ => Pt.one

/-- Coordinates. -/
def coords (x : PPt n N R) : PIdx n N → R := fun i => (x i.1).coords i.2

/-- Apply a ring map coordinatewise. -/
def map {S : Type*} [CommRing S] (f : R →+* S) (x : PPt n N R) : PPt n N S :=
  fun k => (x k).map f

/-- All blocks invertible. -/
def IsUnit (x : PPt n N R) : Prop := ∀ k, (x k).α 0 ≠ 0

end PPt

/-- T7b helper: associativity of the blockwise product. -/
theorem PPt.mul_assoc {R : Type*} [CommRing R] (x y z : PPt n N R) :
    (x.mul y).mul z = x.mul (y.mul z) := by
  funext k
  exact Pt.mul_assoc (x k) (y k) (z k)

/-- T7b helper: left identity. -/
theorem PPt.one_mul {R : Type*} [CommRing R] (x : PPt n N R) : PPt.one.mul x = x := by
  funext k
  exact Pt.one_mul (x k)


/-! ### The Carlitz data for several ranks -/

section Carlitz

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]

variable [Fintype κ]

/-- `Ψ`: block `k` has `α_a = 𝒟^{[a]} ω_k`, `β_{i,a} = 𝒟^{[a]} f_{u k i}` (rank `ρ k`). -/
noncomputable def PsiP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    PPt n N (LaurentSeries M) := fun k =>
  ⟨fun a => HahnSeries.ofPowerSeries ℤ M
      (hasseT a.1 ((carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries (π k))),
   fun i a => HahnSeries.ofPowerSeries ℤ M
      (hasseT a.1 ((carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries (u k i)))⟩

/-- The ideal `𝔓` of `Ψ` over `M(t)`. -/
noncomputable def PIdealP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    Ideal (MvPolynomial (PIdx n N) (RatFunc M)) :=
  RingHom.ker (MvPolynomial.aeval (R := RatFunc M)
    (PsiP (Fq := Fq) (N := N) ρ hρ π u).coords).toRingHom

variable (Fq M) in
/-- `𝖪 = 𝔽_Q(t)`: the `σ_Q`-fixed subfield of `M(t)` (`s = lcm ρ`). -/
noncomputable def fixedSub (s : ℕ) : Subfield (RatFunc M) where
  carrier := {x | MRZ.sigB Fq M s x = x}
  mul_mem' := fun {a b} ha hb => by simp_all
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by simp_all
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simp_all
  inv_mem' := fun x hx => by simp_all

/-- `𝔊 = J ∩ 𝖪[Y]` with `J = transl Ψ (𝔓 · M((t))[Y])` (blockwise translation). -/
noncomputable def GIdealP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    Ideal (MvPolynomial (PIdx n N) (fixedSub Fq M (Finset.univ.lcm ρ))) :=
  ((Ideal.map (MvPolynomial.map (algebraMap (RatFunc M) (LaurentSeries M)))
      (PIdealP (Fq := Fq) (N := N) ρ hρ π u)).map
    (MvPolynomial.aeval (fun i : PIdx n N =>
      (mulPoly ((PsiP (Fq := Fq) (N := N) ρ hρ π u i.1)) i.2).rename
        (fun j => (⟨i.1, j⟩ : PIdx n N)))).toRingHom).comap
    (MvPolynomial.map ((algebraMap (RatFunc M) (LaurentSeries M)).comp
      (fixedSub Fq M (Finset.univ.lcm ρ)).subtype))

/-- `G = Z(𝔊) ∩ H(Λ)`, `Λ = Lam M` an algebraic closure of `M((t))`. -/
def GSetP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    Set (PPt n N (Lam M)) :=
  {g | g.IsUnit ∧ ∀ P ∈ GIdealP (Fq := Fq) (N := N) ρ hρ π u,
    eval g.coords (MvPolynomial.map ((algebraMap (LaurentSeries M) (Lam M)).comp
      ((algebraMap (RatFunc M) (LaurentSeries M)).comp
        (fixedSub Fq M (Finset.univ.lcm ρ)).subtype)) P) = 0}

/-- Hypotheses of Case 1 for several ranks. -/
structure Case1P (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) : Prop where
  inj : Function.Injective ρ
  per : ∀ k, π k ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).expVal (π k) = 0
  indep : ∀ k, LinearIndependent (carlitzKr Fq M (ρ k)) (Fin.cons (π k) (u k) : Fin (n k + 1) → M)

variable {ρ : κ → ℕ} {hρ : ∀ k, 0 < ρ k} {π : κ → M} {u : ∀ k, Fin (n k) → M}

/-- Blockwise translation `P(Y) ↦ P(x·Y)` (the map used in `GIdealP`). -/
noncomputable def ptransl {E : Type*} [CommRing E] (x : PPt n N E) :
    MvPolynomial (PIdx n N) E →ₐ[E] MvPolynomial (PIdx n N) E :=
  MvPolynomial.aeval (fun i : PIdx n N =>
    (mulPoly (x i.1) i.2).rename (fun j => (⟨i.1, j⟩ : PIdx n N)))

/-- T3 helper: `ptransl y` restricted to block `k` is `transl (y k)`. -/
theorem ptransl_comp_rename {E : Type*} [CommRing E] (y : PPt n N E) (k : κ) :
    (ptransl y).comp (MvPolynomial.rename (R := E) (fun j : Idx (n k) N => (⟨k, j⟩ : PIdx n N))) =
      (MvPolynomial.rename (R := E) (fun j : Idx (n k) N => (⟨k, j⟩ : PIdx n N))).comp
        (transl (y k)) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, ptransl, transl, MvPolynomial.aeval_X]

/-- T0b. `ptransl` is anti-multiplicative. -/
theorem ptransl_mul {E : Type*} [CommRing E] (x y : PPt n N E)
    (P : MvPolynomial (PIdx n N) E) :
    ptransl (x.mul y) P = ptransl y (ptransl x P) := by
  have hhom : ptransl (x.mul y) = (ptransl y).comp (ptransl x) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨k, j⟩
    have h1 : mulPoly ((x.mul y) k) j = transl (y k) (transl (x k) (MvPolynomial.X j)) := by
      rw [← transl_mul]
      simp only [transl, MvPolynomial.aeval_X]
      rfl
    have h2 := DFunLike.congr_fun (ptransl_comp_rename y k) (transl (x k) (MvPolynomial.X j))
    simp only [AlgHom.comp_apply] at h2
    simp only [AlgHom.comp_apply, ptransl, MvPolynomial.aeval_X] at h2 ⊢
    rw [h1, ← h2]
    simp only [transl, MvPolynomial.aeval_X]
  exact DFunLike.congr_fun hhom P

/-- T0b. `ptransl one = id`. -/
theorem ptransl_one {E : Type*} [CommRing E] (P : MvPolynomial (PIdx n N) E) :
    ptransl (PPt.one : PPt n N E) P = P := by
  have hhom : ptransl (PPt.one : PPt n N E) = AlgHom.id E _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨k, j⟩
    have h1 : mulPoly (Pt.one : Pt (n k) N E) j = MvPolynomial.X j := by
      have := transl_one (n := n k) (N := N) (E := E) (MvPolynomial.X j)
      simpa [transl, MvPolynomial.aeval_X] using this
    simp only [ptransl, MvPolynomial.aeval_X, AlgHom.id_apply]
    change MvPolynomial.rename _ (mulPoly (Pt.one : Pt (n k) N E) j) = _
    rw [h1, MvPolynomial.rename_X]
  exact DFunLike.congr_fun hhom P

/-- The translated ideal `J = ptransl Ψ (𝔓 · M((t))[Y])`. -/
noncomputable def JIdealP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    Ideal (MvPolynomial (PIdx n N) (LaurentSeries M)) :=
  (Ideal.map (MvPolynomial.map (algebraMap (RatFunc M) (LaurentSeries M)))
      (PIdealP (Fq := Fq) (N := N) ρ hρ π u)).map
    (ptransl (PsiP (Fq := Fq) (N := N) ρ hρ π u)).toRingHom

theorem GIdealP_eq_comap (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    GIdealP (Fq := Fq) (N := N) ρ hρ π u = (JIdealP (Fq := Fq) (N := N) ρ hρ π u).comap
      (MvPolynomial.map ((algebraMap (RatFunc M) (LaurentSeries M)).comp
        (fixedSub Fq M (Finset.univ.lcm ρ)).subtype)) := rfl

/-- `Ψ` is a unit of `H`: `ω_k ≠ 0`. -/
theorem PsiP_isUnit {ρ : κ → ℕ} {hρ : ∀ k, 0 < ρ k} {π : κ → M} (hπ : ∀ k, π k ≠ 0)
    (u : ∀ k, Fin (n k) → M) : (PsiP (Fq := Fq) (N := N) ρ hρ π u).IsUnit := by
  intro k
  have hht : hasseT 0 ((carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries (π k)) =
      (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).fSeries (π k) := by
    ext b; simp [hasseT, Nat.choose_zero_right]
  change HahnSeries.ofPowerSeries ℤ M (hasseT 0 _) ≠ 0
  rw [hht]
  exact MRZ.fSeries_ofPS_ne_zero (Fq := Fq) (ρ k) (hρ k) (π k) (hπ k)

/-- T3a helper: Hasse derivatives preserve restrictedness. -/
theorem isRestricted_hasseT_of [IsUltrametricDist M] (a : ℕ) {f : PowerSeries M}
    (hf : PowerSeries.IsRestricted 1 f) : PowerSeries.IsRestricted 1 (hasseT a f) := by
  rw [PowerSeries.isRestricted_iff'] at hf ⊢
  have hshift := hf.comp (Filter.tendsto_add_atTop_nat a)
  refine squeeze_zero (fun b => mul_nonneg (norm_nonneg _) (by simp)) (fun b => ?_) hshift
  simp only [Function.comp_apply, one_pow, mul_one, coeff_hasseT, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one M _)

/-- T3a helper: a coefficientwise map continuous at `0` preserves restrictedness. -/
theorem isRestricted_map_of {φ : M →+* M} (hφ : Filter.Tendsto φ (nhds 0) (nhds 0))
    {f : PowerSeries M} (hf : PowerSeries.IsRestricted 1 f) :
    PowerSeries.IsRestricted 1 (PowerSeries.map φ f) := by
  rw [PowerSeries.isRestricted_iff'] at hf ⊢
  simp only [one_pow, mul_one] at hf ⊢
  have h1 : Filter.Tendsto (fun t => PowerSeries.coeff t f) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hf
  have h2 := hφ.comp h1
  simpa [PowerSeries.coeff_map] using (tendsto_zero_iff_norm_tendsto_zero.mp h2)

/-- T3a helper: `frobRH φ` preserves `fracR`. -/
theorem frobRH_mem_fracR [IsUltrametricDist M] {φ : M →+* M}
    (hφ : Filter.Tendsto φ (nhds 0) (nhds 0)) {x : LaurentSeries M}
    (hx : x ∈ MRZ.fracR (M := M)) : D6a.frobRH φ x ∈ MRZ.fracR (M := M) := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  refine ⟨PowerSeries.map φ a, PowerSeries.map φ b, isRestricted_map_of hφ ha,
    isRestricted_map_of hφ hb, ?_, ?_⟩
  · intro h0
    apply hb0
    exact PowerSeries.map_injective φ φ.injective (by rw [h0, map_zero])
  · rw [← D6a.frobRH_ofPS, ← D6a.frobRH_ofPS, ← map_mul, hab]

/-- T3a helper: `frobQ` is continuous at `0`. -/
theorem frobQ_tendsto (s : ℕ) : Filter.Tendsto (MRZ.frobQ Fq M s) (nhds 0) (nhds 0) := by
  have hc : Continuous (fun x : M => x ^ (Fintype.card Fq ^ s)) := continuous_pow _
  have := hc.tendsto 0
  rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)] at this
  exact this

variable (Fq M) in
/-- T3a helper: the inverse of `frobQ`. -/
noncomputable def frobQinv (s : ℕ) : M →+* M :=
  (RingEquiv.ofBijective (MRZ.frobQ Fq M s) (MRZ.frobQ_bijective s)).symm.toRingHom

theorem frobQ_frobQinv (s : ℕ) (x : M) : MRZ.frobQ Fq M s (frobQinv Fq M s x) = x :=
  (RingEquiv.ofBijective (MRZ.frobQ Fq M s) (MRZ.frobQ_bijective s)).apply_symm_apply x

theorem frobQinv_frobQ (s : ℕ) (x : M) : frobQinv Fq M s (MRZ.frobQ Fq M s x) = x :=
  (RingEquiv.ofBijective (MRZ.frobQ Fq M s) (MRZ.frobQ_bijective s)).symm_apply_apply x

theorem frobQinv_tendsto (s : ℕ) : Filter.Tendsto (frobQinv Fq M s) (nhds 0) (nhds 0) := by
  have hQ : 0 < Fintype.card Fq ^ s := pow_pos Fintype.card_pos s
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hn : ∀ x : M, ‖frobQinv Fq M s x‖ = ‖x‖ ^ ((1 : ℝ) / (Fintype.card Fq ^ s : ℕ)) := by
    intro x
    have h1 : ‖x‖ = ‖frobQinv Fq M s x‖ ^ (Fintype.card Fq ^ s) := by
      conv_lhs => rw [← frobQ_frobQinv (Fq := Fq) s x]
      rw [MRZ.frobQ_apply, norm_pow]
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    rw [mul_one_div_cancel (by exact_mod_cast hQ.ne'), Real.rpow_one]
  simp_rw [hn]
  have h0 : (0 : ℝ) = ‖(0 : M)‖ ^ ((1 : ℝ) / (Fintype.card Fq ^ s : ℕ)) := by
    rw [norm_zero, Real.zero_rpow]; positivity
  rw [h0]
  exact ((continuous_norm.tendsto 0).rpow_const (Or.inr (by positivity)))


/-- T3a helper: `hasseT` of a polynomial is its Hasse derivative. -/
theorem hasseT_coe_poly {R : Type*} [CommRing R] (j : ℕ) (P : Polynomial R) :
    hasseT j (P : PowerSeries R) = ((Polynomial.hasseDeriv j P : Polynomial R) : PowerSeries R) := by
  ext b
  simp [Polynomial.coeff_coe, Polynomial.hasseDeriv_coeff]

theorem hasseT_add' {R : Type*} [CommRing R] (a : ℕ) (f g : PowerSeries R) :
    hasseT a (f + g) = hasseT a f + hasseT a g := by
  ext b; simp [mul_add]

/-- T3a helper: the truncated product of Hasse-derivative vectors is the Hasse derivative
of the product (Leibniz). -/
theorem tmul_hasse {N : ℕ} {R : Type*} [CommRing R] (A f : PowerSeries R) (c : Fin (N + 1)) :
    tmul (fun d : Fin (N + 1) => HahnSeries.ofPowerSeries ℤ R (hasseT d.1 A))
        (fun d : Fin (N + 1) => HahnSeries.ofPowerSeries ℤ R (hasseT d.1 f)) c =
      HahnSeries.ofPowerSeries ℤ R (hasseT c.1 (A * f)) := by
  rw [hasseT_mul, map_sum]
  unfold tmul
  let g : ℕ → LaurentSeries R := fun j => if j ≤ c.1 then
    HahnSeries.ofPowerSeries ℤ R (hasseT j A) * HahnSeries.ofPowerSeries ℤ R (hasseT (c.1 - j) f)
    else 0
  have h1 : ∀ d : Fin (N + 1), (if d.1 ≤ c.1 then
      HahnSeries.ofPowerSeries ℤ R (hasseT d.1 A) *
        HahnSeries.ofPowerSeries ℤ R (hasseT (⟨c.1 - d.1, by have := c.2; omega⟩ : Fin (N + 1)).1 f)
      else 0) = g d.1 := fun d => rfl
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range g (N + 1)]
  have hsub : Finset.range (c.1 + 1) ⊆ Finset.range (N + 1) := by
    intro x hx; simp only [Finset.mem_range] at hx ⊢; have := c.2; omega
  rw [← Finset.sum_subset hsub (fun x _ hx => by
    simp only [Finset.mem_range, not_lt] at hx
    simp only [g]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))])]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  simp only [g]; rw [if_pos (show j ≤ c.1 by omega), map_mul]

/-- T3a helper: `frobQ` fixes natural numbers. -/
theorem natCast_pow_Q (s n : ℕ) : (n : M) ^ (Fintype.card Fq ^ s) = n := by
  rw [← MRZ.frobQ_apply (Fq := Fq), map_natCast]

/-- T3a helper: coefficientwise `Q`-power commutes with `hasseT`. -/
theorem coeffPow_hasseT (s a : ℕ) (f : PowerSeries M) :
    coeffPow (Fintype.card Fq ^ s) (hasseT a f) = hasseT a (coeffPow (Fintype.card Fq ^ s) f) := by
  ext b
  simp [coeffPow, mul_pow, natCast_pow_Q (Fq := Fq)]

variable (Fq) in
/-- The polynomial `b_{r,u}` (so `bRF = algebraMap bPoly`). -/
noncomputable def bPoly (r m : ℕ) (hr : 0 < r) (u : M) : Polynomial M :=
  ∑ j ∈ Finset.range m, Polynomial.C
        ((carlitzRankData (Fq := Fq) (K := M) r hr).expVal u ^ ((Fintype.card Fq ^ r) ^ j)) *
      ∏ l ∈ Finset.Ico (j + 1) m,
        (Polynomial.X - Polynomial.C (theta Fq M ^ ((Fintype.card Fq ^ r) ^ l)))

/-- T3a helper: eq. `sigmaf` at power-series level with polynomial coefficients. -/
theorem coeffPow_fSeries (r m : ℕ) (hr : 0 < r) (u : M) :
    coeffPow (Fintype.card Fq ^ (r * m)) ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u) =
      ((aPoly (Fq := Fq) (K := M) r m : Polynomial M) : PowerSeries M) *
          (carlitzRankData (Fq := Fq) (K := M) r hr).fSeries u +
        ((bPoly Fq r m hr u : Polynomial M) : PowerSeries M) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := M)
  rw [map_add, map_mul, ← MRZ.sigL_ofPowerSeries, MRZ.frob_fSeries, MRZ.aRF, MRZ.bRF,
    D6a.algebraMap_poly_laurent, D6a.algebraMap_poly_laurent]
  rfl

theorem bPoly_eq_zero (r m : ℕ) (hr : 0 < r) (u : M)
    (hu : (carlitzRankData (Fq := Fq) (K := M) r hr).expVal u = 0) : bPoly Fq r m hr u = 0 := by
  have h := MRZ.bRF_of_expVal_eq_zero (Fq := Fq) (M := M) r m hr u hu
  exact IsFractionRing.injective (Polynomial M) (RatFunc M) (by rw [map_zero]; exact h)

variable (Fq) in
/-- The point `𝓜` of block rank `r` (with `Q = q^{r m}`), coordinates in `M(t)`. -/
noncomputable def MtB {n N : ℕ} (r m : ℕ) (hr : 0 < r) (u : Fin n → M) : Pt n N (RatFunc M) :=
  ⟨fun c => algebraMap (Polynomial M) (RatFunc M) (Polynomial.hasseDeriv c.1 (aPoly (Fq := Fq) (K := M) r m)),
   fun i c => algebraMap (Polynomial M) (RatFunc M) (Polynomial.hasseDeriv c.1 (bPoly Fq r m hr (u i)))⟩

/-- T1 for one block: `σ_Q Ψ_k = 𝓜_k Ψ_k`. -/
theorem frob_block {n N : ℕ} (r m : ℕ) (hr : 0 < r) (π : M) (u : Fin n → M)
    (hper : (carlitzRankData (Fq := Fq) (K := M) r hr).expVal π = 0) :
    (show Pt n N (LaurentSeries M) from
      ⟨fun a => HahnSeries.ofPowerSeries ℤ M
        (hasseT a.1 ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries π)),
       fun i a => HahnSeries.ofPowerSeries ℤ M
        (hasseT a.1 ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (u i)))⟩).map
      (MRZ.sigL Fq M (r * m)) =
    ((MtB Fq (N := N) r m hr u).map (algebraMap (RatFunc M) (LaurentSeries M))).mul
      ⟨fun a => HahnSeries.ofPowerSeries ℤ M
        (hasseT a.1 ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries π)),
       fun i a => HahnSeries.ofPowerSeries ℤ M
        (hasseT a.1 ((carlitzRankData (Fq := Fq) (K := M) r hr).fSeries (u i)))⟩ := by
  have hA : ∀ (P : Polynomial M) (c : Fin (N + 1)),
      algebraMap (RatFunc M) (LaurentSeries M)
        (algebraMap (Polynomial M) (RatFunc M) (Polynomial.hasseDeriv c.1 P)) =
      HahnSeries.ofPowerSeries ℤ M (hasseT c.1 (P : PowerSeries M)) := fun P c => by
    rw [D6a.algebraMap_poly_laurent, hasseT_coe_poly]
  simp only [Pt.map, Pt.mul, MtB]
  congr 1
  · funext c
    rw [MRZ.sigL_ofPowerSeries, coeffPow_hasseT, coeffPow_fSeries, bPoly_eq_zero r m hr π hper,
      Polynomial.coe_zero, add_zero]
    simp only [hA]
    exact (tmul_hasse _ _ c).symm
  · funext i c
    rw [MRZ.sigL_ofPowerSeries, coeffPow_hasseT, coeffPow_fSeries, hasseT_add', map_add, add_comm]
    simp only [hA]
    rw [tmul_hasse]



/-- T3a helper: coefficient maps commute with `ptransl`. -/
theorem map_ptransl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : PPt n N R) (P : MvPolynomial (PIdx n N) R) :
    MvPolynomial.map f (ptransl x P) = ptransl (x.map f) (MvPolynomial.map f P) := by
  let lhs : MvPolynomial (PIdx n N) R →+* MvPolynomial (PIdx n N) S :=
    (MvPolynomial.map f).comp (ptransl x).toRingHom
  let rhs : MvPolynomial (PIdx n N) R →+* MvPolynomial (PIdx n N) S :=
    (ptransl (x.map f)).toRingHom.comp (MvPolynomial.map f)
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [lhs, rhs, ptransl]
    · rintro ⟨k, j⟩
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_X, ptransl, MvPolynomial.aeval_X]
      rw [MvPolynomial.map_rename]
      congr 1
      have h := map_transl f (x k) (MvPolynomial.X j)
      simp only [transl, MvPolynomial.aeval_X, MvPolynomial.map_X] at h
      exact h
  exact DFunLike.congr_fun heq P

/-- T3a helper (copy of `eval_ptransl_map`, needed earlier): evaluating a translate at `y` is evaluating at `x·y` (blockwise
`Torsor.eval_transl_map`). -/
theorem eval_ptransl_map' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : PPt n N R) (y : PPt n N S) (P : MvPolynomial (PIdx n N) R) :
    eval y.coords (MvPolynomial.map f (ptransl x P)) =
      eval ((x.map f).mul y).coords (MvPolynomial.map f P) := by
  let lhs : MvPolynomial (PIdx n N) R →+* S :=
    (MvPolynomial.eval y.coords).comp ((MvPolynomial.map f).comp (ptransl x).toRingHom)
  let rhs : MvPolynomial (PIdx n N) R →+* S :=
    (MvPolynomial.eval ((x.map f).mul y).coords).comp (MvPolynomial.map f)
  change lhs P = rhs P
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [lhs, rhs, ptransl]
    · rintro ⟨k, j⟩
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ptransl, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
      rw [MvPolynomial.map_rename, MvPolynomial.eval_rename]
      have h1 := eval_transl_map f (x k) (y k) (MvPolynomial.X j)
      rw [MvPolynomial.map_X, MvPolynomial.eval_X] at h1
      have h2 : mulPoly (x k) j = transl (x k) (MvPolynomial.X j) := by
        simp only [transl, MvPolynomial.aeval_X]
      rw [h2]
      exact h1
  exact DFunLike.congr_fun hhom P

/-- T3a helper (copy of `eval_map_comp_coords`, needed earlier): `eval (g ∘ v) (map (g ∘ h) P) = g (eval v (map h P))`. -/
theorem eval_map_comp_coords' {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (h : A →+* B) (g : B →+* C) (x : PPt n N B) (P : MvPolynomial (PIdx n N) A) :
    eval (x.map g).coords (MvPolynomial.map (g.comp h) P) =
      g (eval x.coords (MvPolynomial.map h P)) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left]
  congr 1
  funext ⟨k, o, a⟩
  cases o <;> rfl

theorem aeval_eq_eval_map' {B L : Type*} [CommRing B] [CommRing L] [Algebra B L]
    {ι : Type*} (v : ι → L) (P : MvPolynomial ι B) :
    MvPolynomial.aeval v P = MvPolynomial.eval v (MvPolynomial.map (algebraMap B L) P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]

/-- T3a helper (generic `frob_mem_JIdeal`): if `σΨ = 𝓜Ψ` with `𝓜` over `B`, the translated
ideal `J = ptransl Ψ (𝔓 · L[Y])` is stable under coefficientwise `σ`. -/
theorem map_mem_of_frob {B L : Type*} [Field B] [Field L] [Algebra B L]
    (σ : L →+* L) (σB : B →+* B) (hσι : ∀ b, σ (algebraMap B L b) = algebraMap B L (σB b))
    (Ψ : PPt n N L) (Mt : PPt n N B) (hΨ : Ψ.map σ = (Mt.map (algebraMap B L)).mul Ψ)
    {f : MvPolynomial (PIdx n N) L}
    (hf : f ∈ (Ideal.map (MvPolynomial.map (algebraMap B L))
      (RingHom.ker (MvPolynomial.aeval (R := B) Ψ.coords).toRingHom)).map (ptransl Ψ).toRingHom) :
    MvPolynomial.map σ f ∈ (Ideal.map (MvPolynomial.map (algebraMap B L))
      (RingHom.ker (MvPolynomial.aeval (R := B) Ψ.coords).toRingHom)).map (ptransl Ψ).toRingHom := by
  let ι := algebraMap B L
  have hcomp : σ.comp ι = ι.comp σB := RingHom.ext hσι
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨Q, hQ, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨P, hP, rfl⟩
      let P' : MvPolynomial (PIdx n N) B := ptransl Mt (MvPolynomial.map σB P)
      have hP0 : MvPolynomial.eval Ψ.coords (MvPolynomial.map ι P) = 0 := by
        rw [← aeval_eq_eval_map']; exact hP
      have hP'_mem : P' ∈ RingHom.ker (MvPolynomial.aeval (R := B) Ψ.coords).toRingHom := by
        change MvPolynomial.aeval (R := B) Ψ.coords P' = 0
        rw [aeval_eq_eval_map', eval_ptransl_map', ← hΨ, MvPolynomial.map_map, ← hcomp,
          eval_map_comp_coords', hP0, map_zero]
      have heq_img : MvPolynomial.map σ (ptransl Ψ (MvPolynomial.map ι P)) =
          ptransl Ψ (MvPolynomial.map ι P') := by
        rw [map_ptransl, hΨ, ptransl_mul, MvPolynomial.map_map, hcomp, ← MvPolynomial.map_map,
          ← map_ptransl]
      change MvPolynomial.map σ (ptransl Ψ (MvPolynomial.map ι P)) ∈ _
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



variable (Fq) in
/-- `𝓜 = (𝓜_k)_k` for `Q = q^s`, `s = lcm ρ`. -/
noncomputable def MtP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (u : ∀ k, Fin (n k) → M) :
    PPt n N (RatFunc M) :=
  fun k => MtB Fq (ρ k) (Finset.univ.lcm ρ / ρ k) (hρ k) (u k)

/-- T1 for several ranks: `σ_Q Ψ = 𝓜 Ψ`. -/
theorem PsiP_frob {ρ : κ → ℕ} {hρ : ∀ k, 0 < ρ k} {π : κ → M} {u : ∀ k, Fin (n k) → M}
    (h : Case1P (Fq := Fq) ρ hρ π u) :
    (PsiP (Fq := Fq) (N := N) ρ hρ π u).map (MRZ.sigL Fq M (Finset.univ.lcm ρ)) =
      ((MtP Fq (N := N) ρ hρ u).map (algebraMap (RatFunc M) (LaurentSeries M))).mul
        (PsiP (Fq := Fq) (N := N) ρ hρ π u) := by
  funext k
  have hk : ρ k * (Finset.univ.lcm ρ / ρ k) = Finset.univ.lcm ρ :=
    Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ k))
  have := frob_block (Fq := Fq) (N := N) (ρ k) (Finset.univ.lcm ρ / ρ k) (hρ k) (π k) (u k)
    (h.per k).2
  rw [hk] at this
  exact this

/-- T3a (`lem:torsor`, descent). `J = 𝔊 · M((t))[Y]`. Route: as `Torsor.JIdeal_eq_map_GIdeal`:
`J` is stable under coefficientwise `σ = MRZ.sigL Fq M s` (`s = lcm ρ`) since `σΨ = 𝓜Ψ`
(`MRZ.frob_fSeries` blockwise with `m = s / ρ k`, `𝓜` with coordinates in `M(t)`); restrict to
the `σ`-stable field `E = M(t)(Ψ)`, apply `Torsor.ideal_eq_map_fixed`, and identify `E^σ` inside
`fixedSub` by `MRZ.fixed_frac` (coordinates of `Ψ` are in `Frac M⟨t⟩`, `MRZ.fSeries_mem_fracR`). -/
theorem JIdealP_eq_map {ρ : κ → ℕ} {hρ : ∀ k, 0 < ρ k} {π : κ → M} {u : ∀ k, Fin (n k) → M}
    (h : Case1P (Fq := Fq) ρ hρ π u) :
    JIdealP (Fq := Fq) (N := N) ρ hρ π u =
      Ideal.map (MvPolynomial.map ((algebraMap (RatFunc M) (LaurentSeries M)).comp
        (fixedSub Fq M (Finset.univ.lcm ρ)).subtype)) (GIdealP (Fq := Fq) (N := N) ρ hρ π u) := by
  classical
  haveI : IsUltrametricDist M := CinfField.ultrametric (Fq := Fq)
  have hs : 0 < Finset.univ.lcm ρ := Nat.pos_of_ne_zero fun h0 => by
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨k, _, hk⟩ := h0
    exact (hρ k).ne' hk
  let s := Finset.univ.lcm ρ
  let σ := MRZ.sigL Fq M s
  let σi := D6a.frobRH (frobQinv Fq M s)
  let ι := algebraMap (RatFunc M) (LaurentSeries M)
  let Ψ := PsiP (Fq := Fq) (N := N) ρ hρ π u
  let J := JIdealP (Fq := Fq) (N := N) ρ hρ π u
  let E : Subfield (LaurentSeries M) := MRZ.fracR (M := M)
  have hσσi : ∀ x, σ (σi x) = x := fun x => by
    ext z
    simp only [σ, σi, MRZ.sigL, D6a.frobRH_coeff, frobQ_frobQinv]
  have hσiσ : ∀ x, σi (σ x) = x := fun x => by
    ext z
    simp only [σ, σi, MRZ.sigL, D6a.frobRH_coeff, frobQinv_frobQ]
  have hσ_E : ∀ x ∈ E, σ x ∈ E := fun x hx => frobRH_mem_fracR (frobQ_tendsto s) hx
  have hσi_E : ∀ x ∈ E, σi x ∈ E := fun x hx => frobRH_mem_fracR (frobQinv_tendsto s) hx
  have hι_E : ∀ r : RatFunc M, ι r ∈ E := fun r => MRZ.rat_mem_fracR r
  have hΨ_E : ∀ i : PIdx n N, Ψ.coords i ∈ E := by
    rintro ⟨k, o, a⟩
    cases o with
    | none =>
      exact ⟨_, 1, isRestricted_hasseT_of a.1
        (MRZ.fSeries_isRestricted (Fq := Fq) (ρ k) (hρ k) (π k)),
        PowerSeries.isRestricted_one 1, one_ne_zero, by simp; rfl⟩
    | some i =>
      exact ⟨_, 1, isRestricted_hasseT_of a.1
        (MRZ.fSeries_isRestricted (Fq := Fq) (ρ k) (hρ k) (u k i)),
        PowerSeries.isRestricted_one 1, one_ne_zero, by simp; rfl⟩
  let σE : E ≃+* E :=
    { toFun := fun x => ⟨σ x.1, hσ_E x.1 x.2⟩
      invFun := fun x => ⟨σi x.1, hσi_E x.1 x.2⟩
      left_inv := fun x => Subtype.ext (hσiσ x.1)
      right_inv := fun x => Subtype.ext (hσσi x.1)
      map_mul' := fun a b => Subtype.ext (σ.map_mul a.1 b.1)
      map_add' := fun a b => Subtype.ext (σ.map_add a.1 b.1) }
  have hJ_stab : ∀ f ∈ J, MvPolynomial.map σ f ∈ J := fun f hf =>
    map_mem_of_frob σ (MRZ.sigB Fq M s) (fun b => MRZ.sigL_algebraMap s b) Ψ
      (MtP Fq (N := N) ρ hρ u) (PsiP_frob h) hf
  let JE : Ideal (MvPolynomial (PIdx n N) E) := J.comap (MvPolynomial.map E.subtype)
  have hJE_stab : ∀ f ∈ JE, MvPolynomial.map (σE : E →+* E) f ∈ JE := fun f hf => by
    change MvPolynomial.map E.subtype (MvPolynomial.map (σE : E →+* E) f) ∈ J
    rw [MvPolynomial.map_map,
      show E.subtype.comp (σE : E →+* E) = σ.comp E.subtype from rfl,
      ← MvPolynomial.map_map]
    exact hJ_stab _ hf
  have hT2 := ideal_eq_map_fixed σE JE hJE_stab
  have hJ_eq_JE : J = Ideal.map (MvPolynomial.map E.subtype) JE := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨Q, hQ, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨P, hP, rfl⟩
        let ιE : RatFunc M →+* E :=
          { toFun := fun r => ⟨ι r, hι_E r⟩
            map_one' := Subtype.ext ι.map_one
            map_mul' := fun a b => Subtype.ext (ι.map_mul a b)
            map_zero' := Subtype.ext ι.map_zero
            map_add' := fun a b => Subtype.ext (ι.map_add a b) }
        let ΨE : PPt n N E := fun k =>
          ⟨fun a => ⟨(Ψ k).α a, hΨ_E ⟨k, none, a⟩⟩,
           fun i a => ⟨(Ψ k).β i a, hΨ_E ⟨k, some i, a⟩⟩⟩
        let fE : MvPolynomial (PIdx n N) E := ptransl ΨE (MvPolynomial.map ιE P)
        have hlift : MvPolynomial.map E.subtype fE = ptransl Ψ (MvPolynomial.map ι P) := by
          rw [map_ptransl, MvPolynomial.map_map]
          rfl
        have hfE_mem : fE ∈ JE := by
          change MvPolynomial.map E.subtype fE ∈ J
          rw [hlift]
          exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
        change ptransl Ψ (MvPolynomial.map ι P) ∈ _
        rw [← hlift]
        exact Ideal.mem_map_of_mem _ hfE_mem
      · rw [map_zero]; exact Ideal.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
      · intro r x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
    · exact Ideal.map_le_iff_le_comap.mpr le_rfl
  let ιF : (fixedSub Fq M s) →+* LaurentSeries M := ι.comp (fixedSub Fq M s).subtype
  apply le_antisymm
  · change J ≤ _
    rw [hJ_eq_JE, hT2, Ideal.map_map]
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
    have hKfix : ∀ x : Kfix, ∃ r : fixedSub Fq M s, ιF r = x.1.1 := fun x => by
      obtain ⟨r, hr, hxr⟩ := MRZ.fixed_frac (Fq := Fq) s hs x.1.1 x.1.2
        (congr_arg Subtype.val x.2)
      exact ⟨⟨r, hr⟩, hxr.symm⟩
    let liftC : Kfix →+* fixedSub Fq M s :=
      { toFun := fun x => (hKfix x).choose
        map_one' := by
          apply ιF.injective
          exact (hKfix 1).choose_spec.trans (map_one _).symm
        map_zero' := by
          apply ιF.injective
          exact (hKfix 0).choose_spec.trans (map_zero _).symm
        map_add' := fun a b => by
          apply ιF.injective
          rw [map_add, (hKfix a).choose_spec, (hKfix b).choose_spec,
            (hKfix (a + b)).choose_spec]; rfl
        map_mul' := fun a b => by
          apply ιF.injective
          rw [map_mul, (hKfix a).choose_spec, (hKfix b).choose_spec,
            (hKfix (a * b)).choose_spec]; rfl }
    have hcomp_eq : ιF.comp liftC = E.subtype.comp Kfix.subtype :=
      RingHom.ext fun x => (hKfix x).choose_spec
    change MvPolynomial.map E.subtype (MvPolynomial.map Kfix.subtype f) ∈
      Ideal.map (MvPolynomial.map ιF) (GIdealP (Fq := Fq) (N := N) ρ hρ π u)
    rw [MvPolynomial.map_map, ← hcomp_eq, ← MvPolynomial.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    change MvPolynomial.map ιF (MvPolynomial.map liftC f) ∈ J
    rw [MvPolynomial.map_map, hcomp_eq, ← MvPolynomial.map_map]
    exact hf
  · exact Ideal.map_le_iff_le_comap.mpr le_rfl


/-- T3 helper: right identity of the blockwise product. -/
theorem PPt.mul_one' {R : Type*} [CommRing R] (x : PPt n N R) : x.mul PPt.one = x := by
  funext k
  exact Pt.mul_one (x k)

/-- T3 helper: evaluating a translate at `y` is evaluating at `x·y` (blockwise
`Torsor.eval_transl_map`). -/
theorem eval_ptransl_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : PPt n N R) (y : PPt n N S) (P : MvPolynomial (PIdx n N) R) :
    eval y.coords (MvPolynomial.map f (ptransl x P)) =
      eval ((x.map f).mul y).coords (MvPolynomial.map f P) := by
  let lhs : MvPolynomial (PIdx n N) R →+* S :=
    (MvPolynomial.eval y.coords).comp ((MvPolynomial.map f).comp (ptransl x).toRingHom)
  let rhs : MvPolynomial (PIdx n N) R →+* S :=
    (MvPolynomial.eval ((x.map f).mul y).coords).comp (MvPolynomial.map f)
  change lhs P = rhs P
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [lhs, rhs, ptransl]
    · rintro ⟨k, j⟩
      simp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ptransl, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
      rw [MvPolynomial.map_rename, MvPolynomial.eval_rename]
      have h1 := eval_transl_map f (x k) (y k) (MvPolynomial.X j)
      rw [MvPolynomial.map_X, MvPolynomial.eval_X] at h1
      have h2 : mulPoly (x k) j = transl (x k) (MvPolynomial.X j) := by
        simp only [transl, MvPolynomial.aeval_X]
      rw [h2]
      exact h1
  exact DFunLike.congr_fun hhom P

/-- T3 helper: `eval (g ∘ v) (map (g ∘ h) P) = g (eval v (map h P))`. -/
theorem eval_map_comp_coords {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (h : A →+* B) (g : B →+* C) (x : PPt n N B) (P : MvPolynomial (PIdx n N) A) :
    eval (x.map g).coords (MvPolynomial.map (g.comp h) P) =
      g (eval x.coords (MvPolynomial.map h P)) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left]
  congr 1
  funext ⟨k, o, a⟩
  cases o <;> rfl

/-- `X(Λ) = Z(𝔓) ∩ H(Λ)`. -/
def XSetP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    Set (PPt n N (Lam M)) :=
  {x | x.IsUnit ∧ ∀ P ∈ PIdealP (Fq := Fq) (N := N) ρ hρ π u,
    eval x.coords (MvPolynomial.map ((algebraMap (LaurentSeries M) (Lam M)).comp
      (algebraMap (RatFunc M) (LaurentSeries M))) P) = 0}

/-- `Ψ` as a `Λ`-point. -/
noncomputable def PsiLamP (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k) (π : κ → M) (u : ∀ k, Fin (n k) → M) :
    PPt n N (Lam M) :=
  (PsiP (Fq := Fq) (N := N) ρ hρ π u).map (algebraMap (LaurentSeries M) (Lam M))

/-- T3b helper: homogenized evaluation `∑_m c(P_m) D^(d - |m|) G^m` (`d = totalDegree P`). -/
noncomputable def homogPoly {σ R T : Type*} [CommRing R] [CommRing T] (c : R →+* T)
    (P : MvPolynomial σ R) (D : T) (G : σ → T) : T :=
  P.support.sum fun m => c (P.coeff m) * D ^ (P.totalDegree - m.sum fun _ k => k) *
    m.prod fun idx k => G idx ^ k

/-- T3b helper: if `e (G i) = e D * w i` then `e (homogPoly c P D G) = (e D)^d * P(w)`. -/
theorem map_homogPoly {σ R T S : Type*} [CommRing R] [CommRing T] [CommRing S] (c : R →+* T)
    (e : T →+* S) (f : R →+* S) (hf : ∀ r, e (c r) = f r)
    (P : MvPolynomial σ R) (D : T) (G : σ → T) (w : σ → S)
    (hG : ∀ idx, e (G idx) = e D * w idx) :
    e (homogPoly c P D G) = e D ^ P.totalDegree * eval w (MvPolynomial.map f P) := by
  have hrhs : eval w (MvPolynomial.map f P) =
      P.support.sum fun m => f (P.coeff m) * m.prod fun idx k => w idx ^ k := by
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
  rw [hrhs, Finset.mul_sum, homogPoly, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hprod : e (m.prod fun idx k => G idx ^ k) =
      e D ^ (m.sum fun _ k => k) * m.prod fun idx k => w idx ^ k := by
    rw [Finsupp.prod, map_prod]
    simp_rw [map_pow, hG, mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  have hdeg : (m.sum fun _ k => k) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s => s.sum fun _ e => e) hm
  rw [map_mul, map_mul, map_pow, hprod, hf]
  calc _ = e D ^ (P.totalDegree - (m.sum fun _ k => k) + m.sum fun _ k => k) *
        (f (P.coeff m) * m.prod fun idx k => w idx ^ k) := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel hdeg]

/-- T3b helper (one block): `e(invNum Y₁ · Y₂) = g(y₁.α 0 ^ (N+1)) · (y₁⁻¹ · w)` when
`Y₁ ↦ y₁`, `Y₂ ↦ w` under `e`. -/
theorem map_invNum_mul_coords {m N' : ℕ} {T S L : Type*} [CommRing T] [CommRing S] [Field L]
    (e : T →+* S) (g : L →+* S) (Y₁ Y₂ : Pt m N' T) (y₁ y₁i : Pt m N' L) (w : Pt m N' S)
    (hy : y₁.mul y₁i = Pt.one) (hY₁ : Y₁.map e = y₁.map g) (hY₂ : Y₂.map e = w)
    (j : Idx m N') :
    e (((invNum Y₁).mul Y₂).coords j) = g (y₁.α 0 ^ (N' + 1)) * ((y₁i.map g).mul w).coords j := by
  have h1 : e (((invNum Y₁).mul Y₂).coords j) = (((invNum Y₁).mul Y₂).map e).coords j := by
    cases j with | mk o a => cases o <;> rfl
  rw [h1, Pt.map_mul e, map_invNum e, hY₁, hY₂, ← map_invNum g, invNum_eq_smul_inv y₁ y₁i hy]
  cases j with
  | mk o a =>
    cases o with
    | none =>
      simp only [Pt.coords, Pt.mul, Pt.map, tmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp [mul_assoc]
    | some i =>
      simp only [Pt.coords, Pt.mul, Pt.map, tmul, Finset.mul_sum, mul_add]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> simp [mul_assoc]

variable (n N) in
/-- T3b helper: the generic point `Y₁` (inner variables). -/
noncomputable def pY₁ (R : Type*) [CommRing R] :
    PPt n N (MvPolynomial (PIdx n N) (MvPolynomial (PIdx n N) R)) :=
  fun k => ⟨fun a => C (X ⟨k, (none, a)⟩), fun i a => C (X ⟨k, (some i, a)⟩)⟩

variable (n N) in
/-- T3b helper: the generic point `Y₂` (outer variables). -/
noncomputable def pY₂ (R : Type*) [CommRing R] :
    PPt n N (MvPolynomial (PIdx n N) (MvPolynomial (PIdx n N) R)) :=
  fun k => ⟨fun a => X ⟨k, (none, a)⟩, fun i a => X ⟨k, (some i, a)⟩⟩

open Classical in
/-- T3b helper: homogenized `P(Y₁⁻¹ Y₂)` for the product group, clearing
`D = ∏_k (Y₁ k).α 0 ^ (N+1)`. -/
noncomputable def pinvMulPoly {R : Type*} [CommRing R] (P : MvPolynomial (PIdx n N) R) :
    MvPolynomial (PIdx n N) (MvPolynomial (PIdx n N) R) :=
  homogPoly (MvPolynomial.C.comp MvPolynomial.C) P
    (∏ k, C (X ⟨k, (none, 0)⟩) ^ (N + 1))
    (fun idx => (∏ k ∈ Finset.univ.erase idx.1, C (X ⟨k, (none, 0)⟩) ^ (N + 1)) *
      ((invNum (pY₁ n N R idx.1)).mul (pY₂ n N R idx.1)).coords idx.2)

/-- T3b helper: evaluating `pinvMulPoly P` along `e` with `Y₁ ↦ g(y₁)`, `Y₂ ↦ w`. -/
theorem map_pinvMulPoly {R S L : Type*} [CommRing R] [CommRing S] [Field L]
    (e : MvPolynomial (PIdx n N) (MvPolynomial (PIdx n N) R) →+* S) (g : L →+* S) (f : R →+* S)
    (hf : ∀ r, e (C (C r)) = f r) (y₁ y₁i : PPt n N L) (w : PPt n N S)
    (hy : y₁.mul y₁i = PPt.one)
    (hY₁ : ∀ idx, e (C (X idx)) = g (y₁.coords idx)) (hY₂ : ∀ idx, e (X idx) = w.coords idx)
    (P : MvPolynomial (PIdx n N) R) :
    e (pinvMulPoly P) = g (∏ k, (y₁ k).α 0 ^ (N + 1)) ^ P.totalDegree *
      eval ((y₁i.map g).mul w).coords (MvPolynomial.map f P) := by
  classical
  have heD : e (∏ k, C (X ⟨k, (none, 0)⟩) ^ (N + 1)) = g (∏ k, (y₁ k).α 0 ^ (N + 1)) := by
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, map_pow, hY₁]
    rfl
  unfold pinvMulPoly
  rw [map_homogPoly _ e f (by simpa using hf) P _ _ (((y₁i.map g).mul w).coords) ?_, heD]
  rintro ⟨k, j⟩
  rw [heD, map_mul]
  have hblk := map_invNum_mul_coords e g (pY₁ n N R k) (pY₂ n N R k) (y₁ k) (y₁i k) (w k)
    (congr_fun hy k) (by ext i a <;> simp [Pt.map, pY₁, hY₁ ⟨k, _⟩] <;> rfl)
    (by ext i a <;> simp [Pt.map, pY₂, hY₂ ⟨k, _⟩] <;> rfl) j
  simp only at hblk ⊢
  rw [hblk, map_prod, map_prod, ← mul_assoc, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun k' _ => ?_
    rw [map_pow, map_pow, hY₁]
    rfl

/-- T3b helper: if `p - ∑ c_k q_k ∈ I` and `x` kills `I`, then `p(x) = ∑ f(c_k) q_k(x)`. -/
theorem eval_eq_sum_of_mem_gen {σ B L : Type*} [CommRing B] [CommRing L] (f : B →+* L)
    (I : Ideal (MvPolynomial (σ) B)) (x : σ → L)
    (hx : ∀ P ∈ I, MvPolynomial.eval x (MvPolynomial.map f P) = 0)
    (p : MvPolynomial (σ) B) {ι : Type*} (U : Finset ι) (c : ι → B)
    (q : ι → MvPolynomial (σ) B) (hmem : p - U.sum (fun k => C (c k) * q k) ∈ I) :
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

/-- T3b helper: if for every `k : ι` the `k`-th basis slice of `F` lies in `I` and `x₁, x₂` kill `I`,
then evaluating `F` at `(x₁, x₂)` gives `0`. -/
theorem eval_double_eq_zero_of_basis_gen {σ B L : Type*} [Field B] [CommRing L] (f : B →+* L)
    (I : Ideal (MvPolynomial (σ) B)) (x₁ x₂ : σ → L)
    (hx₁ : ∀ P ∈ I, MvPolynomial.eval x₁ (MvPolynomial.map f P) = 0)
    (hx₂ : ∀ P ∈ I, MvPolynomial.eval x₂ (MvPolynomial.map f P) = 0)
    {ι : Type*} (b : Module.Basis ι B (MvPolynomial (σ) B ⧸ I))
    (F : MvPolynomial (σ) (MvPolynomial (σ) B))
    (hslice : ∀ k : ι, (F.support.sum fun m =>
      C ((b.repr (Ideal.Quotient.mkₐ B I (MvPolynomial.monomial m 1))) k) * F.coeff m) ∈ I) :
    MvPolynomial.eval x₂ (MvPolynomial.map ((MvPolynomial.eval x₁).comp (MvPolynomial.map f)) F) = 0 := by
  classical
  let πq := Ideal.Quotient.mkₐ B I
  let ℓ : ι → MvPolynomial (σ) B → B := fun k r => (b.repr (πq r)) k
  let U := F.support.biUnion fun m => (b.repr (πq (MvPolynomial.monomial m 1))).support
  let blift : ι → MvPolynomial (σ) B := fun k => Quotient.out (b k)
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
    exact eval_eq_sum_of_mem_gen f I x₂ hx₂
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

/-- T3b key step (`lem:torsor`, proof that `G` is a group): for `P ∈ 𝔊` and
`x₁, x₂ ∈ X(Λ)`, `P(x₁⁻¹ x₂) = 0`. Route: as `Torsor.eval_invMul_eq_zero_of_XSet`
(`F(y₁, y₂) = P(y₁⁻¹ y₂)` via `invMulPoly` has image in `𝖡[X] ⊗_𝖡 𝖡[X]`; evaluation at `Ψ` on
the first factor is injective (choose a `𝖡`-basis of `𝖡[Y]/𝔓`); `F(Ψ, ·) = P(Ψ⁻¹ ·) ∈ J`, so it
vanishes, then specialize at `(x₁, x₂)`), with blockwise `invNum`. -/
theorem eval_invMul_eq_zero_of_XSetP (h : Case1P (Fq := Fq) ρ hρ π u)
    {P : MvPolynomial (PIdx n N) (fixedSub Fq M (Finset.univ.lcm ρ))}
    (hP : P ∈ GIdealP (Fq := Fq) (N := N) ρ hρ π u)
    {x₁ x₂ : PPt n N (Lam M)} (hx₁ : x₁ ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u)
    (hx₂ : x₂ ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u)
    {x₁i : PPt n N (Lam M)} (hx₁i : x₁.mul x₁i = PPt.one) :
    eval (x₁i.mul x₂).coords (MvPolynomial.map ((algebraMap (LaurentSeries M) (Lam M)).comp
      ((algebraMap (RatFunc M) (LaurentSeries M)).comp
        (fixedSub Fq M (Finset.univ.lcm ρ)).subtype)) P) = 0 := by
  classical
  let B := RatFunc M
  let E := LaurentSeries M
  let alg : B →+* E := algebraMap B E
  let ratLam : B →+* Lam M := (algebraMap E (Lam M)).comp alg
  let 𝔓 : Ideal (MvPolynomial (PIdx n N) B) := PIdealP (Fq := Fq) (N := N) ρ hρ π u
  let Q := MvPolynomial (PIdx n N) B ⧸ 𝔓
  let πq : MvPolynomial (PIdx n N) B →ₐ[B] Q := Ideal.Quotient.mkₐ B 𝔓
  have hex_b : ∃ (ι : Type _), Nonempty (Module.Basis ι B Q) :=
    ⟨_, ⟨Module.Basis.ofVectorSpace B Q⟩⟩
  obtain ⟨ι, ⟨b⟩⟩ := hex_b
  let P_B : MvPolynomial (PIdx n N) B :=
    MvPolynomial.map (fixedSub Fq M (Finset.univ.lcm ρ)).subtype P
  let F : MvPolynomial (PIdx n N) (MvPolynomial (PIdx n N) B) := pinvMulPoly P_B
  let Ψ := PsiP (Fq := Fq) (N := N) ρ hρ π u
  -- Step 1: Evaluating `F` at `Y₁ = Ψ` gives a polynomial in `𝔓 · E[Y₂]`.
  let evΨ : MvPolynomial (PIdx n N) B →+* E :=
    (MvPolynomial.eval Ψ.coords).comp (MvPolynomial.map alg)
  have hFΨ_mem : MvPolynomial.map evΨ F ∈ Ideal.map (MvPolynomial.map alg) 𝔓 := by
    have hinv := fun k => Pt.exists_inv (Ψ k) (PsiP_isUnit (Fq := Fq) (N := N) (hρ := hρ)
      (fun k => (h.per k).1) u k)
    choose Ψi0 _ hΨi hΨi' using hinv
    let Ψi : PPt n N E := Ψi0
    have hΨΨi : Ψ.mul Ψi = PPt.one := funext hΨi
    have hΨiΨ : Ψi.mul Ψ = PPt.one := funext hΨi'
    have hP_J : MvPolynomial.map (alg.comp (fixedSub Fq M (Finset.univ.lcm ρ)).subtype) P ∈
        JIdealP (Fq := Fq) (N := N) ρ hρ π u := hP
    have hPB_map : MvPolynomial.map (alg.comp (fixedSub Fq M (Finset.univ.lcm ρ)).subtype) P =
        MvPolynomial.map alg P_B := by
      rw [← MvPolynomial.map_map]
    rw [hPB_map] at hP_J
    have hpull : ptransl Ψi (MvPolynomial.map alg P_B) ∈ Ideal.map (MvPolynomial.map alg) 𝔓 := by
      have hsurj : Function.Surjective (ptransl Ψ).toRingHom := by
        intro R
        refine ⟨ptransl Ψi R, ?_⟩
        change ptransl Ψ (ptransl Ψi R) = R
        rw [← ptransl_mul, hΨiΨ, ptransl_one]
      have hmem := (Ideal.mem_map_iff_of_surjective (ptransl Ψ).toRingHom hsurj).mp hP_J
      rcases hmem with ⟨R, hR, hReq⟩
      have : ptransl Ψi (MvPolynomial.map alg P_B) = R := by
        rw [← hReq]
        change ptransl Ψi (ptransl Ψ R) = R
        rw [← ptransl_mul, hΨΨi, ptransl_one]
      rw [this]
      exact hR
    let Y_E : PPt n N (MvPolynomial (PIdx n N) E) :=
      fun k => ⟨fun a => X ⟨k, (none, a)⟩, fun i a => X ⟨k, (some i, a)⟩⟩
    have heq := map_pinvMulPoly (MvPolynomial.map evΨ) (MvPolynomial.C) (MvPolynomial.C.comp alg)
      (by intro r; simp [evΨ]) Ψ Ψi Y_E hΨΨi
      (by rintro ⟨k, o, a⟩; cases o <;> simp [evΨ, PPt.coords, Pt.coords])
      (by rintro ⟨k, o, a⟩; cases o <;> simp [Y_E, PPt.coords, Pt.coords]) P_B
    have hw : eval ((Ψi.map MvPolynomial.C).mul Y_E).coords
        (MvPolynomial.map (MvPolynomial.C.comp alg) P_B) =
        ptransl Ψi (MvPolynomial.map alg P_B) := by
      have hfun : ((Ψi.map MvPolynomial.C).mul Y_E).coords = fun i : PIdx n N =>
          (mulPoly (Ψi i.1) i.2).rename (fun j => (⟨i.1, j⟩ : PIdx n N)) := by
        funext ⟨k, j⟩
        let φ : MvPolynomial (Idx (n k) N) E →+* MvPolynomial (PIdx n N) E :=
          (MvPolynomial.rename (R := E) (fun j : Idx (n k) N => (⟨k, j⟩ : PIdx n N))).toRingHom
        have hc : ∀ (z : Pt (n k) N (MvPolynomial (Idx (n k) N) E)) (j : Idx (n k) N),
            φ (z.coords j) = (z.map φ).coords j := by
          intro z j; cases j with | mk o a => cases o <;> rfl
        have h1 : ((Ψi k).map MvPolynomial.C).map φ = (Ψi k).map MvPolynomial.C := by
          ext i a <;> simp [Pt.map, φ]
        have h2 : (⟨fun a => X (none, a), fun i a => X (some i, a)⟩ :
            Pt (n k) N (MvPolynomial (Idx (n k) N) E)).map φ = Y_E k := by
          ext i a <;> simp [Pt.map, φ, Y_E]
        change (((Ψi k).map MvPolynomial.C).mul (Y_E k)).coords j = φ (mulPoly (Ψi k) j)
        rw [mulPoly, hc, Pt.map_mul, h1, h2]
      rw [MvPolynomial.eval_map, ptransl, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
        MvPolynomial.algebraMap_eq, hfun]
      simp only [P_B, MvPolynomial.eval₂_map, RingHom.comp_assoc]
    have heq' : MvPolynomial.map evΨ F = _ := heq
    rw [heq', hw]
    exact (Ideal.map (MvPolynomial.map alg) 𝔓).mul_mem_left _ hpull
  -- Step 2: For each basis index `k`, the `k`-coordinate functional kills `𝔓 · E[Y₂]`,
  -- hence the corresponding `Y₁`-coefficient `S_k` lies in `𝔓`.
  let ℓ : ι → MvPolynomial (PIdx n N) B →ₗ[B] B := fun k =>
    { toFun := fun r => b.repr (πq r) k
      map_add' := fun r s => by simp [map_add]
      map_smul' := fun c r => by simp [map_smul] }
  have hℓ_ker : ∀ k r, r ∈ 𝔓 → ℓ k r = 0 := by
    intro k r hr
    change b.repr (πq r) k = 0
    rw [show πq r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, b.repr.map_zero, Finsupp.zero_apply]
  let L_of : ∀ k, MvPolynomial (PIdx n N) E →ₗ[E] E := fun k =>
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
        ∀ q : MvPolynomial (PIdx n N) E, L (q * R) = 0 := by
      intro R hR
      refine Submodule.span_induction (p := fun R _ => ∀ q : MvPolynomial (PIdx n N) E, L (q * R) = 0)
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
      rw [MvPolynomial.map_monomial, hL_mono, map_mul,
        show evΨ (C (ℓ k (MvPolynomial.monomial m 1))) = alg (ℓ k (MvPolynomial.monomial m 1)) by
          simp only [evΨ, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C], mul_comm]
    have hzero : evΨ (F.support.sum fun m => C (ℓ k (MvPolynomial.monomial m 1)) * F.coeff m) = 0 := by
      rw [← hLF]; exact hL_kill _ hFΨ_mem
    show MvPolynomial.aeval (R := B) (PsiP (Fq := Fq) (N := N) ρ hρ π u).coords _ = 0
    rw [MvPolynomial.aeval_def]
    simp only [evΨ, RingHom.comp_apply, MvPolynomial.eval_map] at hzero
    exact hzero
  -- Step 3: Evaluate at `(x₁, x₂)` using `b`-expansion of each `monomial m 1` in `Q`.
  have hF_eval_zero : MvPolynomial.eval x₂.coords
      (MvPolynomial.map ((MvPolynomial.eval x₁.coords).comp (MvPolynomial.map ratLam)) F) = 0 :=
    eval_double_eq_zero_of_basis_gen ratLam 𝔓 x₁.coords x₂.coords hx₁.2 hx₂.2 b F hSk_mem
  have hevF := map_pinvMulPoly ((MvPolynomial.eval x₂.coords).comp
      (MvPolynomial.map ((MvPolynomial.eval x₁.coords).comp (MvPolynomial.map ratLam))))
    (RingHom.id (Lam M)) ratLam (by intro r; simp) x₁ x₁i x₂ hx₁i
    (by intro idx; simp) (by intro idx; simp) P_B
  have hmapid : x₁i.map (RingHom.id (Lam M)) = x₁i := by
    funext k; ext i a <;> rfl
  have hPB_lam : MvPolynomial.map ratLam P_B =
      MvPolynomial.map ((algebraMap (LaurentSeries M) (Lam M)).comp
        ((algebraMap (RatFunc M) (LaurentSeries M)).comp
          (fixedSub Fq M (Finset.univ.lcm ρ)).subtype)) P := by
    rw [MvPolynomial.map_map]; rfl
  rw [hmapid, hPB_lam] at hevF
  change MvPolynomial.eval x₂.coords
      (MvPolynomial.map ((MvPolynomial.eval x₁.coords).comp (MvPolynomial.map ratLam))
        (pinvMulPoly P_B)) = 0 at hF_eval_zero
  simp only [RingHom.comp_apply] at hevF
  rw [hF_eval_zero] at hevF
  have ha0 : (RingHom.id (Lam M)) (∏ k, (x₁ k).α 0 ^ (N + 1)) ^ P_B.totalDegree ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hx₁.1 k))
  exact (mul_eq_zero.mp hevF.symm).resolve_left ha0

/-- T3b (`lem:torsor`): `G` is a subgroup of `H(Λ)`. Proof as `Torsor.GSet_subgroup`, from T3a
(`JIdealP_eq_map`) and the key step `eval_invMul_eq_zero_of_XSetP`. -/
theorem GSetP_subgroup (h : Case1P (Fq := Fq) ρ hρ π u) :
    PPt.one ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u ∧
    (∀ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u, ∀ g' ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u,
      g.mul g' ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u) ∧
    (∀ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u, ∀ g', g.mul g' = PPt.one →
      g' ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u) := by
  classical
  let Ψ := PsiP (Fq := Fq) (N := N) ρ hρ π u
  let ΨΛ := PsiLamP (Fq := Fq) (N := N) ρ hρ π u
  let L := LaurentSeries M
  let ι : (fixedSub Fq M (Finset.univ.lcm ρ)) →+* L :=
    (algebraMap (RatFunc M) L).comp (fixedSub Fq M (Finset.univ.lcm ρ)).subtype
  have hΨu : Ψ.IsUnit := PsiP_isUnit (fun k => (h.per k).1) u
  have hΨΛu : ΨΛ.IsUnit := by
    intro k h0
    apply hΨu k
    exact (algebraMap L (Lam M)).injective (by simpa [ΨΛ, PsiLamP, PPt.map, Pt.map] using h0)
  -- `one` kills `J`.
  have hone_kill_J : ∀ Q ∈ JIdealP (Fq := Fq) (N := N) ρ hρ π u,
      MvPolynomial.eval (PPt.one : PPt n N L).coords Q = 0 := by
    intro Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨R, hR, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hR
      · rintro _ ⟨P, hP, rfl⟩
        change MvPolynomial.eval (PPt.one : PPt n N L).coords
          (ptransl Ψ (MvPolynomial.map (algebraMap (RatFunc M) L) P)) = 0
        have := eval_ptransl_map (RingHom.id L) Ψ PPt.one
          (MvPolynomial.map (algebraMap (RatFunc M) L) P)
        have hpt_id : Ψ.map (RingHom.id L) = Ψ := by funext k; ext i a <;> rfl
        rw [MvPolynomial.map_id, MvPolynomial.map_id, hpt_id, PPt.mul_one'] at this
        rw [this]
        have hP' : MvPolynomial.aeval (R := RatFunc M) Ψ.coords P = 0 := hP
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hP'
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_eq_mul, map_mul, map_mul, hx, mul_zero]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  -- 1. `one ∈ G`.
  have hone : PPt.one ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u := by
    refine ⟨fun k => by simp [PPt.one, Pt.one], fun P hP => ?_⟩
    have h1 := hone_kill_J _ hP
    have hmap1 : (PPt.one : PPt n N L).map (algebraMap L (Lam M)) = PPt.one := by
      funext k; ext i a
      · simp only [PPt.map, PPt.one, Pt.map, Pt.one]; split_ifs <;> simp
      · simp [PPt.map, PPt.one, Pt.map, Pt.one]
    have h2 := eval_map_comp_coords ι (algebraMap L (Lam M)) (PPt.one : PPt n N L) P
    rw [hmap1] at h2
    change MvPolynomial.eval (PPt.one : PPt n N (Lam M)).coords
      (MvPolynomial.map ((algebraMap L (Lam M)).comp ι) P) = 0
    rw [h2, h1, map_zero]
  -- `g ∈ G → Ψ g ∈ X`.
  have hmul_Ψ_X : ∀ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u,
      ΨΛ.mul g ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u := by
    intro g hg
    refine ⟨fun k => by
      dsimp [PPt.mul, Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero (hΨΛu k) (hg.1 k),
      fun P hP => ?_⟩
    have hJ : ptransl Ψ (MvPolynomial.map (algebraMap (RatFunc M) L) P) ∈
        JIdealP (Fq := Fq) (N := N) ρ hρ π u :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
    rw [JIdealP_eq_map h] at hJ
    have hkill_g : ∀ Q ∈ Ideal.map (MvPolynomial.map ι) (GIdealP (Fq := Fq) (N := N) ρ hρ π u),
        MvPolynomial.eval g.coords (MvPolynomial.map (algebraMap L (Lam M)) Q) = 0 := by
      intro Q hQ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨R, hR, rfl⟩
        rw [MvPolynomial.map_map]
        exact hg.2 R hR
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [smul_eq_mul, map_mul, map_mul, hx, mul_zero]
    have h0 := hkill_g _ hJ
    rw [eval_ptransl_map, MvPolynomial.map_map] at h0
    exact h0
  -- Key: `g₁, g₂ ∈ G → g₁⁻¹ g₂ ∈ G`.
  have hdiv : ∀ g₁ ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u, ∀ g₂ ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u,
      ∀ g₁i, g₁.mul g₁i = PPt.one → g₁i.mul g₂ ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u := by
    intro g₁ hg₁ g₂ hg₂ g₁i hg₁i
    choose ΨΛi0 _ hΨΛi hΨΛi' using fun k => Pt.exists_inv (ΨΛ k) (hΨΛu k)
    let ΨΛi : PPt n N (Lam M) := ΨΛi0
    have hinv_α0 : g₁i.IsUnit := by
      intro k h0
      have := congr_fun (congr_arg Pt.α (congr_fun hg₁i k)) 0
      dsimp [PPt.mul, Pt.mul, PPt.one, Pt.one] at this
      rw [tmul_zero_idx, h0, mul_zero] at this
      exact zero_ne_one this
    refine ⟨fun k => by
      dsimp [PPt.mul, Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero (hinv_α0 k) (hg₂.1 k),
      fun P hP => ?_⟩
    have hx₁ := hmul_Ψ_X g₁ hg₁
    have hx₂ := hmul_Ψ_X g₂ hg₂
    have hprod_inv : (ΨΛ.mul g₁).mul (g₁i.mul ΨΛi) = PPt.one := by
      rw [PPt.mul_assoc, ← PPt.mul_assoc g₁ g₁i ΨΛi, hg₁i, PPt.one_mul]
      exact funext hΨΛi
    have h0 := eval_invMul_eq_zero_of_XSetP h hP hx₁ hx₂ hprod_inv
    have hpt : (g₁i.mul ΨΛi).mul (ΨΛ.mul g₂) = g₁i.mul g₂ := by
      rw [PPt.mul_assoc, ← PPt.mul_assoc ΨΛi ΨΛ g₂, show ΨΛi.mul ΨΛ = PPt.one from funext hΨΛi',
        PPt.one_mul]
    rw [hpt] at h0
    exact h0
  have hinv_mem : ∀ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u, ∀ g', g.mul g' = PPt.one →
      g' ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u := by
    intro g hg g' hg'
    have := hdiv g hg PPt.one hone g' hg'
    rwa [PPt.mul_one'] at this
  have hmul_mem : ∀ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u, ∀ g' ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u,
      g.mul g' ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u := by
    intro g hg g' hg'
    choose gi _ hgi1 hgi2 using fun k => Pt.exists_inv (g k) (hg.1 k)
    exact hdiv gi (hinv_mem g hg gi (funext hgi1)) g' hg' g (funext hgi2)
  exact ⟨hone, hmul_mem, hinv_mem⟩

/-- T3d (`lem:torsor`, dimension): if `G(Λ) = H(Λ)` then `𝔓 = 0`. -/
theorem PIdealP_eq_bot_of_GSetP (h : Case1P (Fq := Fq) ρ hρ π u)
    (hG : ∀ g : PPt n N (Lam M), g.IsUnit → g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u) :
    PIdealP (Fq := Fq) (N := N) ρ hρ π u = ⊥ := by
  classical
  let φ : (fixedSub Fq M (Finset.univ.lcm ρ)) →+* Lam M :=
    (algebraMap (LaurentSeries M) (Lam M)).comp
      ((algebraMap (RatFunc M) (LaurentSeries M)).comp (fixedSub Fq M (Finset.univ.lcm ρ)).subtype)
  have hG_bot : GIdealP (Fq := Fq) (N := N) ρ hρ π u = ⊥ := by
    rw [eq_bot_iff]
    intro R hR
    let D : MvPolynomial (PIdx n N) (Lam M) :=
      ∏ k, MvPolynomial.X (⟨k, (none, (0 : Fin (N + 1)))⟩ : PIdx n N)
    have hvan : D * MvPolynomial.map φ R = 0 := by
      apply MvPolynomial.funext
      intro v
      let g : PPt n N (Lam M) := fun k => ⟨fun a => v ⟨k, (none, a)⟩, fun i a => v ⟨k, (some i, a)⟩⟩
      have hgv : g.coords = v := by
        funext ⟨k, o, a⟩; cases o <;> rfl
      rw [map_mul, map_zero]
      by_cases h0 : g.IsUnit
      · rw [← hgv, (hG g h0).2 R hR, mul_zero]
      · simp only [PPt.IsUnit, not_forall, not_not] at h0
        obtain ⟨k, hk⟩ := h0
        have hD : MvPolynomial.eval v D = 0 := by
          simp only [D, map_prod, MvPolynomial.eval_X]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [← hgv]; exact hk)
        rw [hD, zero_mul]
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero _
    have hmap0 : MvPolynomial.map φ R = 0 := (mul_eq_zero.mp hvan).resolve_left hD_ne
    exact MvPolynomial.map_injective φ (RingHom.injective _) (by simpa using hmap0)
  have hJ_bot : JIdealP (Fq := Fq) (N := N) ρ hρ π u = ⊥ := by
    rw [JIdealP_eq_map h, hG_bot, Ideal.map_bot]
  rw [eq_bot_iff]
  intro P hP
  let Ψ := PsiP (Fq := Fq) (N := N) ρ hρ π u
  have hΨu : Ψ.IsUnit := PsiP_isUnit (fun k => (h.per k).1) u
  choose Ψi _ hΨi _ using fun k => Pt.exists_inv (Ψ k) (hΨu k)
  have hΨΨi : Ψ.mul Ψi = PPt.one := funext hΨi
  have htr_mem : ptransl Ψ (MvPolynomial.map (algebraMap (RatFunc M) (LaurentSeries M)) P) ∈
      JIdealP (Fq := Fq) (N := N) ρ hρ π u :=
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
  rw [hJ_bot, Ideal.mem_bot] at htr_mem
  have hmap0 : MvPolynomial.map (algebraMap (RatFunc M) (LaurentSeries M)) P = 0 := by
    have := congr_arg (ptransl Ψi) htr_mem
    rw [← ptransl_mul, hΨΨi, ptransl_one, map_zero] at this
    exact this
  exact MvPolynomial.map_injective (algebraMap (RatFunc M) (LaurentSeries M))
    (RingHom.injective _) (by simpa using hmap0)

/-- T3c (`lem:torsor`). `X(Λ) = Ψ · G(Λ)`. Proof as `Torsor.XSet_eq`. -/
theorem XSetP_eq (h : Case1P (Fq := Fq) ρ hρ π u) :
    XSetP (Fq := Fq) (N := N) ρ hρ π u =
      (fun g => (PsiLamP (Fq := Fq) (N := N) ρ hρ π u).mul g) ''
        GSetP (Fq := Fq) (N := N) ρ hρ π u := by
  classical
  let Ψ := PsiP (Fq := Fq) (N := N) ρ hρ π u
  let ΨΛ := PsiLamP (Fq := Fq) (N := N) ρ hρ π u
  let L := LaurentSeries M
  let ι : (fixedSub Fq M (Finset.univ.lcm ρ)) →+* L :=
    (algebraMap (RatFunc M) L).comp (fixedSub Fq M (Finset.univ.lcm ρ)).subtype
  have hΨu : Ψ.IsUnit := PsiP_isUnit (fun k => (h.per k).1) u
  have hΨΛu : ΨΛ.IsUnit := by
    intro k h0
    apply hΨu k
    exact (algebraMap L (Lam M)).injective (by simpa [ΨΛ, PsiLamP, PPt.map, Pt.map] using h0)
  choose ΨΛi0 hΨΛiα hΨΛi _ using fun k => Pt.exists_inv (ΨΛ k) (hΨΛu k)
  let ΨΛi : PPt n N (Lam M) := ΨΛi0
  have hΨΛ_X : ΨΛ ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u := by
    refine ⟨hΨΛu, fun P hP => ?_⟩
    have h1 := eval_map_comp_coords (algebraMap (RatFunc M) L) (algebraMap L (Lam M)) Ψ P
    have hP0 : MvPolynomial.eval Ψ.coords (MvPolynomial.map (algebraMap (RatFunc M) L) P) = 0 := by
      have hP' : MvPolynomial.aeval (R := RatFunc M) Ψ.coords P = 0 := hP
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hP'
    change MvPolynomial.eval (Ψ.map (algebraMap L (Lam M))).coords _ = 0
    rw [h1, hP0, map_zero]
  ext x
  constructor
  · intro hx
    refine ⟨ΨΛi.mul x, ?_, ?_⟩
    · refine ⟨fun k => by
        dsimp [PPt.mul, Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero (hΨΛiα k) (hx.1 k),
        fun P hP => ?_⟩
      exact eval_invMul_eq_zero_of_XSetP h hP hΨΛ_X hx (funext hΨΛi)
    · change ΨΛ.mul (ΨΛi.mul x) = x
      rw [← PPt.mul_assoc, show ΨΛ.mul ΨΛi = PPt.one from funext hΨΛi, PPt.one_mul]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun k => by
      dsimp [PPt.mul, Pt.mul]; rw [tmul_zero_idx]; exact mul_ne_zero (hΨΛu k) (hg.1 k),
      fun P hP => ?_⟩
    have hJ : ptransl Ψ (MvPolynomial.map (algebraMap (RatFunc M) L) P) ∈
        JIdealP (Fq := Fq) (N := N) ρ hρ π u :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hP)
    rw [JIdealP_eq_map h] at hJ
    have hkill_g : ∀ Q ∈ Ideal.map (MvPolynomial.map ι) (GIdealP (Fq := Fq) (N := N) ρ hρ π u),
        MvPolynomial.eval g.coords (MvPolynomial.map (algebraMap L (Lam M)) Q) = 0 := by
      intro Q hQ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨R, hR, rfl⟩
        rw [MvPolynomial.map_map]
        exact hg.2 R hR
      · simp
      · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb, add_zero]
      · intro a b _ hb; rw [smul_eq_mul, map_mul, map_mul, hb, mul_zero]
    have h0 := hkill_g _ hJ
    rw [eval_ptransl_map, MvPolynomial.map_map] at h0
    exact h0

/-- T4 helper (copy of the private `Torsor.quotient_fraction_algebraicIndependent`). -/
private lemma quotFrac_algInd_mrt
    {B L : Type*} [Field B] [Field L] [Algebra B L]
    {ι σ : Type*} (P : Ideal (MvPolynomial ι B)) [P.IsPrime]
    (ev : MvPolynomial ι B →ₐ[B] L)
    (hker : P = RingHom.ker ev.toRingHom)
    (A : σ → MvPolynomial ι B)
    (hind : AlgebraicIndependent B (fun j => ev (A j))) :
    AlgebraicIndependent B (fun j =>
      algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P))
        (Ideal.Quotient.mk P (A j))) := by
  classical
  let evQ : (MvPolynomial ι B ⧸ P) →ₐ[B] L :=
    Ideal.Quotient.liftₐ P ev (by
      intro q hq
      have hq' : q ∈ RingHom.ker ev.toRingHom := hker ▸ hq
      simpa using RingHom.mem_ker.mp hq')
  have hevQ_apply : ∀ q, evQ (Ideal.Quotient.mk P q) = ev q := fun q => rfl
  have hevQ_inj : Function.Injective evQ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := P) x
    rw [hevQ_apply] at hx
    have : q ∈ RingHom.ker ev.toRingHom := RingHom.mem_ker.mpr hx
    rw [← hker] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mpr this
  let ψ : FractionRing (MvPolynomial ι B ⧸ P) →ₐ[B] L :=
    IsFractionRing.liftAlgHom (g := evQ) hevQ_inj
  have hψ_alg : ∀ x : MvPolynomial ι B ⧸ P,
      ψ (algebraMap (MvPolynomial ι B ⧸ P) (FractionRing (MvPolynomial ι B ⧸ P)) x) = evQ x := by
    intro x
    rw [IsFractionRing.liftAlgHom_apply]
    exact IsFractionRing.lift_algebraMap hevQ_inj x
  refine AlgebraicIndependent.of_comp ψ ?_
  convert hind using 1
  funext j
  rw [Function.comp_apply, hψ_alg, hevQ_apply]

set_option synthInstance.maxHeartbeats 1000000 in
/-- T4 (density from `prop:zeroth`). No nonzero polynomial over `Λ` in the constant-term
coordinates vanishes on `π₀(X(Λ))`. Route: as `Torsor.pi0_XSet_dense`:
`Torsor.dense_image_of_algebraicIndependent` with `B = M(t)`, the prime `𝔓 = PIdealP`,
`f = ∏_k X_{k,(none,0)}`, `e = 0`, `A_{k,o} = X_{k,(o,0)}`; the images of `A` in `Frac(𝖡[Y]/𝔓)`
are `ω_k, f_{ρ k, u k i}` (`𝖡[Y]/𝔓 ≅ 𝖡[Ψ]`), algebraically independent by
`MRZ.zeroth_multiRank_core` (with `h.inj`, `h.per`, `h.indep`). -/
theorem pi0_XSetP_dense (h : Case1P (Fq := Fq) ρ hρ π u)
    (Q : MvPolynomial (Σ k, Option (Fin (n k))) (Lam M))
    (hQ : ∀ x ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u,
      eval (fun j : (Σ k, Option (Fin (n k))) => pi0Coords (x j.1) j.2) Q = 0) : Q = 0 := by
  classical
  let Ψ := PsiP (Fq := Fq) (N := N) ρ hρ π u
  let P := PIdealP (Fq := Fq) (N := N) ρ hρ π u
  let evY : MvPolynomial (PIdx n N) (RatFunc M) →ₐ[RatFunc M] LaurentSeries M :=
    MvPolynomial.aeval (R := RatFunc M) Ψ.coords
  have hPker : P = RingHom.ker evY.toRingHom := rfl
  have : P.IsPrime := by rw [hPker]; exact RingHom.ker_isPrime _
  let f : MvPolynomial (PIdx n N) (RatFunc M) := ∏ k, X (⟨k, (none, 0)⟩ : PIdx n N)
  let A : (Σ k, Option (Fin (n k))) → MvPolynomial (PIdx n N) (RatFunc M) :=
    fun j => X ⟨j.1, (j.2, 0)⟩
  let eFin : (Σ k, Option (Fin (n k))) → Σ k, Fin (n k + 1) :=
    fun j => ⟨j.1, Option.elim j.2 0 Fin.succ⟩
  have heInj : Function.Injective eFin := by
    rintro ⟨k, o⟩ ⟨k', o'⟩ hh
    simp only [eFin, Sigma.mk.inj_iff] at hh
    obtain ⟨rfl, hh⟩ := hh
    have hh := eq_of_heq hh
    cases o <;> cases o' <;> simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have hhasse0 : ∀ f0 : PowerSeries M, hasseT 0 f0 = f0 := fun f0 => by
    ext b; simp [hasseT, Nat.choose_zero_right]
  have hD := MRZ.zeroth_multiRank_core (Fq := Fq) ρ hρ h.inj n π h.per u h.indep
  have hraw : AlgebraicIndependent (RatFunc M) (fun j => evY (A j)) := by
    convert hD.comp eFin heInj using 1
    funext ⟨k, o⟩
    cases o <;> simp [evY, A, eFin, Ψ, PsiP, PPt.coords, Pt.coords, hhasse0]
  have hind : AlgebraicIndependent (RatFunc M) (fun j =>
      algebraMap (MvPolynomial (PIdx n N) (RatFunc M) ⧸ P)
        (FractionRing (MvPolynomial (PIdx n N) (RatFunc M) ⧸ P)) (Ideal.Quotient.mk P (A j)) /
      algebraMap (MvPolynomial (PIdx n N) (RatFunc M) ⧸ P)
        (FractionRing (MvPolynomial (PIdx n N) (RatFunc M) ⧸ P)) (Ideal.Quotient.mk P f) ^ 0) := by
    simpa only [pow_zero, div_one] using quotFrac_algInd_mrt P evY hPker A hraw
  have hf : f ∉ P := by
    intro hm
    have h0 : evY f = 0 := RingHom.mem_ker.mp hm
    simp only [f, map_prod, MvPolynomial.aeval_X, evY] at h0
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp h0
    exact PsiP_isUnit (fun k => (h.per k).1) u k hk
  refine dense_image_of_algebraicIndependent (B := RatFunc M) (Λ := Lam M) P f hf A 0 hind Q ?_
  intro y hyP hyf
  let x : PPt n N (Lam M) := fun k => ⟨fun a => y ⟨k, (none, a)⟩, fun i a => y ⟨k, (some i, a)⟩⟩
  have hcoords : x.coords = y := by
    funext ⟨k, o, a⟩
    cases o <;> rfl
  have hxu : x.IsUnit := by
    intro k
    simp only [f, map_prod, MvPolynomial.aeval_X] at hyf
    exact Finset.prod_ne_zero_iff.mp hyf k (Finset.mem_univ k)
  have hxmem : x ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u := by
    refine ⟨hxu, fun q hq => ?_⟩
    have hy0 : MvPolynomial.aeval y q = 0 := hyP q hq
    rw [hcoords]
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map] at hy0
    exact hy0
  have hrat : (fun j => MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ 0) =
      fun j : (Σ k, Option (Fin (n k))) => pi0Coords (x j.1) j.2 := by
    funext ⟨k, o⟩
    cases o <;> simp [A, x, pi0Coords]
  rw [hrat]
  exact hQ x hxmem

variable (n N) in
/-- T5 helper: the denominator `f = ∏_k X_{k,(none,0)}`. -/
private noncomputable def lamDen (B : Type*) [Field B] : MvPolynomial (PIdx n N) B :=
  ∏ k, X ⟨k, ((none : Option (Fin (n k))), (0 : Fin (N + 1)))⟩

variable (n N) in
/-- T5 helper: numerators `A_j` with `A_j / f^N = λ_j` on `H`. -/
private noncomputable def lamNum [DecidableEq κ] (B : Type*) [Field B] (p : ℕ) :
    (Σ _ : κ, Option (LogIdx (N := N) p)) → MvPolynomial (PIdx n N) B
  | ⟨k, none⟩ => X ⟨k, ((none : Option (Fin (n k))), (0 : Fin (N + 1)))⟩ * lamDen n N B ^ N
  | ⟨k, some j⟩ =>
      rename (fun i => (⟨k, i⟩ : PIdx n N)) (logNumPoly (R := B) (n := n k) (N := N) j.1.1) *
        X ⟨k, ((none : Option (Fin (n k))), (0 : Fin (N + 1)))⟩ ^ (N - j.1.1) *
        ∏ k' ∈ Finset.univ.erase k, X ⟨k', ((none : Option (Fin (n k'))), (0 : Fin (N + 1)))⟩ ^ N

private theorem aeval_lamDen {B L : Type*} [Field B] [Field L] [Algebra B L] (x : PPt n N L) :
    MvPolynomial.aeval x.coords (lamDen n N B) = ∏ k, (x k).α 0 := by
  simp [lamDen, PPt.coords, Pt.coords]

private theorem aeval_lamDen_ne {B L : Type*} [Field B] [Field L] [Algebra B L] (x : PPt n N L)
    (hx : x.IsUnit) : MvPolynomial.aeval x.coords (lamDen n N B) ≠ 0 := by
  rw [aeval_lamDen]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => hx k

private theorem isUnit_of_aeval_lamDen {B L : Type*} [Field B] [Field L] [Algebra B L]
    (x : PPt n N L) (h : MvPolynomial.aeval x.coords (lamDen n N B) ≠ 0) : x.IsUnit := by
  rw [aeval_lamDen] at h
  exact fun k => (Finset.prod_ne_zero_iff.mp h) k (Finset.mem_univ k)

/-- T5 helper: `A_j(x) / f(x)^N = λ_j(x)` on `H(L)`. -/
private theorem aeval_lamNum_div [DecidableEq κ] {B L : Type*} [Field B] [Field L] [Algebra B L] (p : ℕ)
    (x : PPt n N L) (hx : x.IsUnit) (j : Σ _ : κ, Option (LogIdx (N := N) p)) :
    MvPolynomial.aeval x.coords (lamNum n N B p j) /
        MvPolynomial.aeval x.coords (lamDen n N B) ^ N = lamCoords p (x j.1).α j.2 := by
  classical
  have hD := aeval_lamDen_ne (B := B) x hx
  have hX0 : ∀ k, MvPolynomial.aeval (R := B) x.coords
      (X ⟨k, ((none : Option (Fin (n k))), (0 : Fin (N + 1)))⟩) = (x k).α 0 := by
    intro k; simp [PPt.coords, Pt.coords]
  obtain ⟨k, o⟩ := j
  cases o with
  | none =>
      simp only [lamNum, lamCoords]
      rw [map_mul, map_pow, hX0, mul_div_cancel_right₀ _ (pow_ne_zero N hD)]
  | some j =>
      have hm1 : 1 ≤ j.1.1 := j.2.1
      have hmN : j.1.1 ≤ N := by have := j.1.2; omega
      simp only [lamNum, lamCoords]
      rw [map_mul, map_mul, map_pow, hX0, map_prod]
      simp_rw [map_pow, hX0]
      have hren : MvPolynomial.aeval x.coords
          (rename (fun i => (⟨k, i⟩ : PIdx n N)) (logNumPoly (R := B) (n := n k) (N := N) j.1.1)) =
          logVec (x k).α j.1.1 * (x k).α 0 ^ j.1.1 := by
        rw [MvPolynomial.aeval_rename]
        have hc : (x.coords ∘ fun i => (⟨k, i⟩ : PIdx n N)) = (x k).coords := rfl
        rw [hc, MvPolynomial.aeval_def, ← MvPolynomial.eval_map,
          map_logNumPoly (algebraMap B L) hm1 hmN]
        exact eval_logNumPoly (x k) (hx k) hm1 hmN
      rw [hren, aeval_lamDen]
      rw [aeval_lamDen] at hD
      have hprod : (∏ k', (x k').α 0) ^ N =
          (x k).α 0 ^ N * ∏ k' ∈ Finset.univ.erase k, (x k').α 0 ^ N := by
        rw [← Finset.prod_pow, Finset.mul_prod_erase _ (fun k' => (x k').α 0 ^ N) (Finset.mem_univ k)]
      have hne : (x k).α 0 ^ N * ∏ k' ∈ Finset.univ.erase k, (x k').α 0 ^ N ≠ 0 := by
        rw [← hprod]; exact pow_ne_zero N hD
      have hpow : (x k).α 0 ^ j.1.1 * (x k).α 0 ^ (N - j.1.1) = (x k).α 0 ^ N := by
        rw [← pow_add, Nat.add_sub_of_le hmN]
      rw [hprod, div_eq_iff hne, ← hpow]
      ring

/-- T5 (density from `lem:ghost`(b)). No nonzero polynomial over `Λ` vanishes on the
blockwise `λ(pr_α X(Λ))`. Route: as `Torsor.lam_XSet_dense` (same `f`, `e = 2N` or the
exponent used there, `logNumPoly`, `logCoord_eq_logVec`), from `MRZ.ghost_multiRank_core`. -/
theorem lam_XSetP_dense (h : Case1P (Fq := Fq) ρ hρ π u)
    (Q : MvPolynomial (Σ _ : κ, Option (LogIdx (N := N) (ringChar M))) (Lam M))
    (hQ : ∀ x ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u,
      eval (fun j : (Σ _ : κ, Option (LogIdx (N := N) (ringChar M))) =>
        lamCoords (ringChar M) (x j.1).α j.2) Q = 0) : Q = 0 := by
  classical
  haveI : Fintype (LogIdx (N := N) (ringChar M)) := by
    dsimp [LogIdx]
    infer_instance
  let Ψ := PsiP (Fq := Fq) (N := N) ρ hρ π u
  let P : Ideal (MvPolynomial (PIdx n N) (RatFunc M)) := PIdealP (Fq := Fq) (N := N) ρ hρ π u
  let evY : MvPolynomial (PIdx n N) (RatFunc M) →ₐ[RatFunc M] LaurentSeries M :=
    MvPolynomial.aeval (R := RatFunc M) Ψ.coords
  have hPker : P = RingHom.ker evY.toRingHom := rfl
  haveI hPprime : P.IsPrime := by
    rw [hPker]
    exact RingHom.ker_isPrime evY.toRingHom
  let f := lamDen n N (RatFunc M)
  let A := lamNum n N (RatFunc M) (ringChar M)
  have hΨu : Ψ.IsUnit := PsiP_isUnit (fun k => (h.per k).1) u
  have hhasse0 : ∀ f0 : PowerSeries M, hasseT 0 f0 = f0 := fun f0 => by
    ext b
    simp [hasseT]
  have h_hindL : AlgebraicIndependent (RatFunc M)
      (fun j : (Σ _ : κ, Option (LogIdx (N := N) (ringChar M))) => evY (A j) / evY f ^ N) := by
    have hfun : (fun j : (Σ _ : κ, Option (LogIdx (N := N) (ringChar M))) =>
        evY (A j) / evY f ^ N) =
        (fun x : (Σ _ : κ, Option (LogIdx (N := N) (ringChar M))) =>
        (Option.elim' (HahnSeries.ofPowerSeries ℤ M
          ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1)))
          (fun m : LogIdx (N := N) (ringChar M) =>
            logCoord ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1))
              m.1.1) : Option (LogIdx (N := N) (ringChar M)) → LaurentSeries M) x.2) := by
      funext j
      rw [aeval_lamNum_div (B := RatFunc M) (ringChar M) Ψ hΨu j]
      obtain ⟨k, o⟩ := j
      cases o with
      | none =>
          change HahnSeries.ofPowerSeries ℤ M (hasseT 0 _) = _
          rw [hhasse0]
          rfl
      | some m =>
          have hne := MRZ.fSeries_ofPS_ne_zero (Fq := Fq) (ρ k) (hρ k) (π k) (h.per k).1
          have hmN : m.1.1 ≤ N := by have := m.1.2; omega
          exact (logCoord_eq_logVec (K := M) (N := N) _ hne m.1.1 hmN).symm
    rw [hfun]
    exact MRZ.ghost_multiRank_core (Fq := Fq) (M := M) ρ hρ h.inj π h.per N
  have hind := quotient_fraction_algebraicIndependent_div P evY hPker f A N h_hindL
  have hf_not_mem : f ∉ P := by
    intro hfmem
    have : f ∈ RingHom.ker evY.toRingHom := hPker ▸ hfmem
    exact aeval_lamDen_ne (B := RatFunc M) Ψ hΨu (RingHom.mem_ker.mp this)
  have hQdense : ∀ y : PIdx n N → Lam M,
      (∀ q ∈ P, MvPolynomial.aeval y q = 0) →
      MvPolynomial.aeval y f ≠ 0 →
      MvPolynomial.eval (fun j : (Σ _ : κ, Option (LogIdx (N := N) (ringChar M))) =>
        MvPolynomial.aeval y (A j) / MvPolynomial.aeval y f ^ N) Q = 0 := by
    intro y hyP hyf
    let x : PPt n N (Lam M) := fun k =>
      ⟨fun a => y ⟨k, (none, a)⟩, fun i a => y ⟨k, (some i, a)⟩⟩
    have hcoords : x.coords = y := by
      funext ⟨k, o, a⟩
      cases o <;> rfl
    rw [← hcoords] at hyf hyP ⊢
    have hxu : x.IsUnit := isUnit_of_aeval_lamDen (B := RatFunc M) x hyf
    have hxmem : x ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u := by
      refine ⟨hxu, fun q hq => ?_⟩
      have h0 := hyP q hq
      rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map] at h0
      exact h0
    have hrat : (fun j : (Σ _ : κ, Option (LogIdx (N := N) (ringChar M))) =>
        MvPolynomial.aeval x.coords (A j) / MvPolynomial.aeval x.coords f ^ N) =
        fun j => lamCoords (ringChar M) (x j.1).α j.2 := by
      funext j
      exact aeval_lamNum_div (B := RatFunc M) (ringChar M) x hxu j
    rw [hrat]
    exact hQ x hxmem
  exact dense_image_of_algebraicIndependent (B := RatFunc M) (Λ := Lam M)
    P f hf_not_mem A N hind Q hQdense

/-- T4/T6 helper: copy of `prodSemidirect_eq_univ` (stated later in the file, in `Group`). -/
private theorem prodSemidirect_eq_univ_aux {Λ : Type*} [Field Λ] [IsAlgClosed Λ]
    (Γ : Set (∀ k : κ, Λ × (Fin (n k) → Λ))) (hΓ1 : ∀ x ∈ Γ, ∀ k, (x k).1 ≠ 0)
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ,
      (fun k => ((x k).1 * (y k).1, fun i => (x k).2 i + (x k).1 * (y k).2 i)) ∈ Γ)
    (hinv : ∀ x ∈ Γ, (fun k => ((x k).1⁻¹, fun i => -((x k).1⁻¹ * (x k).2 i))) ∈ Γ)
    (g : MvPolynomial (Σ k : κ, Option (Fin (n k))) Λ) (hg : g ≠ 0)
    (hopen : ∀ x : ∀ k : κ, Λ × (Fin (n k) → Λ), (∀ k, (x k).1 ≠ 0) →
      eval (fun j => Option.elim' (x j.1).1 (x j.1).2 j.2) g ≠ 0 → x ∈ Γ) :
    ∀ x : ∀ k : κ, Λ × (Fin (n k) → Λ), (∀ k, (x k).1 ≠ 0) → x ∈ Γ := by
  classical
  intro x hx
  let σ := Σ k : κ, Option (Fin (n k))
  let f : σ → MvPolynomial σ Λ := fun j =>
    Option.elim' (X j * C (x j.1).1)
      (fun i => X j + X ⟨j.1, none⟩ * C ((x j.1).2 i)) j.2
  let φ : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial σ Λ := aeval f
  have hφ_ne : φ g ≠ 0 := by
    intro h0
    let f' : σ → MvPolynomial σ Λ := fun j =>
      Option.elim' (X j * C (x j.1).1⁻¹)
        (fun i => X j - X ⟨j.1, none⟩ * C ((x j.1).1⁻¹ * (x j.1).2 i)) j.2
    let ψ : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial σ Λ := aeval f'
    have hcomp : ψ.comp φ = AlgHom.id Λ (MvPolynomial σ Λ) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨k, o⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      cases o with
      | none =>
        have hφX : φ (X ⟨k, none⟩) = X ⟨k, none⟩ * C (x k).1 := by simp [φ, f]
        have hψ : ψ (X ⟨k, none⟩ * C (x k).1) = (X ⟨k, none⟩ * C (x k).1⁻¹) * C (x k).1 := by
          simp [ψ, f']
        rw [hφX, hψ, mul_assoc, ← map_mul, inv_mul_cancel₀ (hx k), map_one, mul_one]
      | some i =>
        have hφX : φ (X ⟨k, some i⟩) = X ⟨k, some i⟩ + X ⟨k, none⟩ * C ((x k).2 i) := by
          simp [φ, f]
        have hψ : ψ (X ⟨k, some i⟩ + X ⟨k, none⟩ * C ((x k).2 i)) =
            (X ⟨k, some i⟩ - X ⟨k, none⟩ * C ((x k).1⁻¹ * (x k).2 i)) +
              (X ⟨k, none⟩ * C (x k).1⁻¹) * C ((x k).2 i) := by
          simp [ψ, f', map_add, map_mul]
        rw [hφX, hψ, show C ((x k).1⁻¹ * (x k).2 i) = C (x k).1⁻¹ * C ((x k).2 i) by
          rw [map_mul]]
        ring
    have hleft : Function.LeftInverse ψ φ := fun P => by
      have := congrArg (fun F => F P) hcomp
      simpa [AlgHom.comp_apply] using this
    exact hg (hleft.injective (by simpa using h0))
  let D : MvPolynomial σ Λ := ∏ k, X ⟨k, none⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero _
  have hP : D * g * φ g ≠ 0 := mul_ne_zero (mul_ne_zero hD hg) hφ_ne
  obtain ⟨y, hyP⟩ := exists_eval_ne_zero_of_ne_zero hP
  rw [map_mul, map_mul] at hyP
  have hDy : eval y D ≠ 0 := fun h0 => hyP (by rw [h0, zero_mul, zero_mul])
  have hgy : eval y g ≠ 0 := fun h0 => hyP (by rw [h0, mul_zero, zero_mul])
  have hφy : eval y (φ g) ≠ 0 := fun h0 => hyP (by rw [h0, mul_zero])
  have hy1 : ∀ k, y ⟨k, none⟩ ≠ 0 := by
    intro k h0
    apply hDy
    simp only [D, map_prod, MvPolynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ k) h0
  let ypt : ∀ k : κ, Λ × (Fin (n k) → Λ) := fun k => (y ⟨k, none⟩, fun i => y ⟨k, some i⟩)
  have hy_elim : (fun j : σ => Option.elim' (ypt j.1).1 (ypt j.1).2 j.2) = y := by
    funext ⟨k, o⟩; cases o <;> rfl
  have hypt_mem : ypt ∈ Γ := by
    apply hopen ypt hy1
    rw [hy_elim]; exact hgy
  let z : ∀ k : κ, Λ × (Fin (n k) → Λ) :=
    fun k => (y ⟨k, none⟩ * (x k).1, fun i => y ⟨k, some i⟩ + y ⟨k, none⟩ * (x k).2 i)
  have hφ_eval : eval y (φ g) = eval (fun j : σ => Option.elim' (z j.1).1 (z j.1).2 j.2) g := by
    change eval y (MvPolynomial.aeval f g) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := f) (φ := (MvPolynomial.aeval (R := Λ) y)) g
    have h2 : eval y (MvPolynomial.aeval f g) = MvPolynomial.aeval (fun o => eval y (f o)) g := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hfun : (fun o => eval y (f o)) = fun j : σ => Option.elim' (z j.1).1 (z j.1).2 j.2 := by
      funext ⟨k, o⟩
      cases o with
      | none => simp [f, z]
      | some i => simp [f, z]
    rw [hfun]
    exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Λ) (f := _)) g
  have hzmem : z ∈ Γ := by
    apply hopen z (fun k => mul_ne_zero (hy1 k) (hx k))
    rw [← hφ_eval]; exact hφy
  have hprod := hmul _ (hinv ypt hypt_mem) _ hzmem
  have hxeq : (fun k => ((ypt k).1⁻¹ * (z k).1,
      fun i => -((ypt k).1⁻¹ * (ypt k).2 i) + (ypt k).1⁻¹ * (z k).2 i)) = x := by
    funext k
    refine Prod.ext ?_ ?_
    · change (y ⟨k, none⟩)⁻¹ * (y ⟨k, none⟩ * (x k).1) = (x k).1
      rw [← mul_assoc, inv_mul_cancel₀ (hy1 k), one_mul]
    · funext i
      change -((y ⟨k, none⟩)⁻¹ * y ⟨k, some i⟩) +
        (y ⟨k, none⟩)⁻¹ * (y ⟨k, some i⟩ + y ⟨k, none⟩ * (x k).2 i) = (x k).2 i
      have hb : (y ⟨k, none⟩)⁻¹ * (y ⟨k, some i⟩ + y ⟨k, none⟩ * (x k).2 i) =
          (y ⟨k, none⟩)⁻¹ * y ⟨k, some i⟩ + (x k).2 i := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (hy1 k), one_mul]
      rw [hb]
      ring
  rwa [hxeq] at hprod

/-- T4/T6 (`prop:zeroth` + last assertion of `lem:torsor`): the constant-term projection of
`G(Λ)` is all of `∏_k Λ^× ⋉ Λ^{n_k}`. Route (as `Torsor.pi0_GSet_surj`): `Γ = π₀(G)` is closed
under the group law and inverses (`GSetP_subgroup`, `tmul_zero_idx`); `pi0_XSetP_dense` and
`Torsor.image_contains_basicOpen` (with `I = 𝔓·Λ[Y]`, `f = ∏_k X_{k,(none,0)}`, `e = 0`) give
`gpol ≠ 0` whose nonvanishing set lies in `π₀(X(Λ)) = π₀(Ψ)·Γ` (`XSetP_eq`); translate `gpol`
by `π₀(Ψ)` and conclude with `prodSemidirect_eq_univ`. -/
theorem pi0_GSetP_surj (h : Case1P (Fq := Fq) ρ hρ π u)
    (a : κ → Lam M) (ha : ∀ k, a k ≠ 0) (b : ∀ k, Fin (n k) → Lam M) :
    ∃ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u, ∀ k, (g k).α 0 = a k ∧ ∀ i, (g k).β i 0 = b k i := by
  classical
  let G := GSetP (Fq := Fq) (N := N) ρ hρ π u
  let ΨΛ := PsiLamP (Fq := Fq) (N := N) ρ hρ π u
  let ψ : ∀ k, Lam M × (Fin (n k) → Lam M) := fun k => Pt.pi0 (ΨΛ k)
  have hψ1 : ∀ k, (ψ k).1 ≠ 0 := by
    intro k h0
    apply PsiP_isUnit (Fq := Fq) (N := N) (ρ := ρ) (hρ := hρ) (fun k => (h.per k).1) u k
    exact (algebraMap (LaurentSeries M) (Lam M)).injective
      (by simpa [ψ, ΨΛ, PsiLamP, PPt.map, Pt.map, Pt.pi0] using h0)
  let Γ : Set (∀ k, Lam M × (Fin (n k) → Lam M)) :=
    { x | (∀ k, (x k).1 ≠ 0) ∧ ∃ g ∈ G, ∀ k, Pt.pi0 (g k) = x k }
  have hΓ1 : ∀ x ∈ Γ, ∀ k, (x k).1 ≠ 0 := fun x hx => hx.1
  have hsub := GSetP_subgroup (Fq := Fq) (N := N) h
  have hmul : ∀ x ∈ Γ, ∀ y ∈ Γ,
      (fun k => ((x k).1 * (y k).1, fun i => (x k).2 i + (x k).1 * (y k).2 i)) ∈ Γ := by
    rintro x ⟨hx1, g, hg, hgx⟩ y ⟨hy1, g', hg', hgy⟩
    refine ⟨fun k => mul_ne_zero (hx1 k) (hy1 k), g.mul g', hsub.2.1 g hg g' hg', fun k => ?_⟩
    beta_reduce
    rw [← hgx k, ← hgy k]
    simp only [Pt.pi0, PPt.mul, Pt.mul, tmul_zero_idx]
  have hinv : ∀ x ∈ Γ, (fun k => ((x k).1⁻¹, fun i => -((x k).1⁻¹ * (x k).2 i))) ∈ Γ := by
    rintro x ⟨hx1, g, hg, hgx⟩
    have hgα : ∀ k, (g k).α 0 ≠ 0 := fun k h0 => hx1 k (by rw [← hgx k]; exact h0)
    choose gi0 _ hgi1 _ using fun k => Pt.exists_inv (g k) (hgα k)
    let gi : PPt n N (Lam M) := gi0
    have hgiG : gi ∈ G := hsub.2.2 g hg gi (funext hgi1)
    refine ⟨fun k => inv_ne_zero (hx1 k), gi, hgiG, fun k => ?_⟩
    have hα : (g k).α 0 * (gi k).α 0 = 1 := by
      have h0 := congr_fun (congr_arg Pt.α (hgi1 k)) 0
      simpa [Pt.mul, Pt.one, tmul_zero_idx] using h0
    have hβ : ∀ i, (g k).β i 0 + (g k).α 0 * (gi k).β i 0 = 0 := by
      intro i
      have h0 := congr_fun (congr_fun (congr_arg Pt.β (hgi1 k)) i) 0
      simpa [Pt.mul, Pt.one, tmul_zero_idx] using h0
    beta_reduce
    rw [← hgx k]
    simp only [Pt.pi0]
    refine Prod.ext (eq_inv_of_mul_eq_one_right hα) (funext fun i => ?_)
    have hne := hgα k
    have hai : (gi k).α 0 = ((g k).α 0)⁻¹ := eq_inv_of_mul_eq_one_right hα
    show (gi k).β i 0 = -(((g k).α 0)⁻¹ * (g k).β i 0)
    field_simp
    linear_combination hβ i
  -- density and Chevalley
  let φ : RatFunc M →+* Lam M :=
    (algebraMap (LaurentSeries M) (Lam M)).comp (algebraMap (RatFunc M) (LaurentSeries M))
  let I : Ideal (MvPolynomial (PIdx n N) (Lam M)) :=
    Ideal.map (MvPolynomial.map φ) (PIdealP (Fq := Fq) (N := N) ρ hρ π u)
  let f : MvPolynomial (PIdx n N) (Lam M) := ∏ k, X (⟨k, (none, 0)⟩ : PIdx n N)
  let A : (Σ k, Option (Fin (n k))) → MvPolynomial (PIdx n N) (Lam M) :=
    fun j => X ⟨j.1, (j.2, 0)⟩
  have hdense : ∀ Q : MvPolynomial (Σ k, Option (Fin (n k))) (Lam M),
      (∀ y : PIdx n N → Lam M, (∀ P ∈ I, eval y P = 0) → eval y f ≠ 0 →
        eval (fun j => eval y (A j) / eval y f ^ 0) Q = 0) → Q = 0 := by
    intro Q hQ
    refine pi0_XSetP_dense (Fq := Fq) (N := N) h Q ?_
    intro x hx
    have hyI : ∀ P ∈ I, eval x.coords P = 0 := by
      intro P hP
      have hle : I ≤ RingHom.ker (MvPolynomial.eval x.coords) := by
        rw [Ideal.map_le_iff_le_comap]
        intro R hR
        exact hx.2 R hR
      exact RingHom.mem_ker.mp (hle hP)
    have hyf : eval x.coords f ≠ 0 := by
      simp only [f, map_prod, MvPolynomial.eval_X]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => hx.1 k
    have hrat : (fun j => eval x.coords (A j) / eval x.coords f ^ 0) =
        fun j : (Σ k, Option (Fin (n k))) => pi0Coords (x j.1) j.2 := by
      funext ⟨k, o⟩
      cases o <;> simp [A, pi0Coords, PPt.coords, Pt.coords]
    have hres := hQ x.coords hyI hyf
    rwa [hrat] at hres
  obtain ⟨gpol, hgne, hopen_poly⟩ := image_contains_basicOpen (Λ := Lam M) I f 0 A hdense
  have hX_of_z : ∀ z : (Σ k, Option (Fin (n k))) → Lam M, eval z gpol ≠ 0 →
      ∃ x ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u,
        ∀ k, Pt.pi0 (x k) = (z ⟨k, none⟩, fun i => z ⟨k, some i⟩) := by
    intro z hz
    obtain ⟨y, hyI, hyf, hmap⟩ := hopen_poly z hz
    let xy : PPt n N (Lam M) :=
      fun k => ⟨fun a => y ⟨k, (none, a)⟩, fun i a => y ⟨k, (some i, a)⟩⟩
    have hcoords : xy.coords = y := by
      funext ⟨k, o, a⟩
      cases o <;> rfl
    have hxyX : xy ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u := by
      refine ⟨fun k => ?_, fun P hP => ?_⟩
      · simp only [f, map_prod, MvPolynomial.eval_X] at hyf
        exact Finset.prod_ne_zero_iff.mp hyf k (Finset.mem_univ k)
      · rw [hcoords]
        exact hyI _ (Ideal.mem_map_of_mem _ hP)
    refine ⟨xy, hxyX, fun k => ?_⟩
    have h1 := congrFun hmap ⟨k, none⟩
    have h2 := fun i => congrFun hmap ⟨k, some i⟩
    simp only [A, pow_zero, div_one, MvPolynomial.eval_X] at h1 h2
    exact Prod.ext h1 (funext h2)
  -- translate `gpol` by `π₀(Ψ)`
  let fsub : (Σ k, Option (Fin (n k))) → MvPolynomial (Σ k, Option (Fin (n k))) (Lam M) :=
    fun j => Option.elim' (C (ψ j.1).1 * X j) (fun i => C ((ψ j.1).2 i) + C (ψ j.1).1 * X j) j.2
  let g0 := MvPolynomial.aeval fsub gpol
  let tr : (∀ k, Lam M × (Fin (n k) → Lam M)) → (Σ k, Option (Fin (n k))) → Lam M :=
    fun x j => Option.elim' ((ψ j.1).1 * (x j.1).1)
      (fun i => (ψ j.1).2 i + (ψ j.1).1 * (x j.1).2 i) j.2
  have h_eval_g0 : ∀ x : ∀ k, Lam M × (Fin (n k) → Lam M),
      eval (fun j => Option.elim' (x j.1).1 (x j.1).2 j.2) g0 = eval (tr x) gpol := by
    intro x
    let v : (Σ k, Option (Fin (n k))) → Lam M := fun j => Option.elim' (x j.1).1 (x j.1).2 j.2
    change eval v (MvPolynomial.aeval fsub gpol) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := fsub)
      (φ := MvPolynomial.aeval (R := Lam M) v) gpol
    have h2 : eval v (MvPolynomial.aeval fsub gpol) =
        MvPolynomial.aeval (fun o => eval v (fsub o)) gpol := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hzfun : (fun o => eval v (fsub o)) = tr x := by
      funext ⟨k, o⟩
      cases o <;> simp [fsub, tr, v]
    rw [hzfun]
    exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Lam M) (f := tr x)) gpol
  have hg0 : g0 ≠ 0 := by
    obtain ⟨z0, hz0⟩ := exists_eval_ne_zero_of_ne_zero hgne
    let x0 : ∀ k, Lam M × (Fin (n k) → Lam M) := fun k =>
      ((ψ k).1⁻¹ * z0 ⟨k, none⟩, fun i => (ψ k).1⁻¹ * (z0 ⟨k, some i⟩ - (ψ k).2 i))
    have htr : tr x0 = z0 := by
      funext ⟨k, o⟩
      cases o with
      | none => simp [tr, x0, ← mul_assoc, mul_inv_cancel₀ (hψ1 k)]
      | some i => simp [tr, x0, ← mul_assoc, mul_inv_cancel₀ (hψ1 k)]
    intro h0
    apply hz0
    rw [← htr, ← h_eval_g0, h0, map_zero]
  have hopen : ∀ x : ∀ k, Lam M × (Fin (n k) → Lam M), (∀ k, (x k).1 ≠ 0) →
      eval (fun j => Option.elim' (x j.1).1 (x j.1).2 j.2) g0 ≠ 0 → x ∈ Γ := by
    intro x hx1 hgx
    rw [h_eval_g0] at hgx
    obtain ⟨xy, hxyX, hpi0xy⟩ := hX_of_z (tr x) hgx
    rw [XSetP_eq (Fq := Fq) (N := N) h] at hxyX
    obtain ⟨g, hgG, rfl⟩ := hxyX
    refine ⟨hx1, g, hgG, fun k => ?_⟩
    have hk := hpi0xy k
    simp only [Pt.pi0, PPt.mul, Pt.mul, tmul_zero_idx, tr, Option.elim', Prod.mk.injEq] at hk
    obtain ⟨h1, h2⟩ := hk
    have hgα : (g k).α 0 = (x k).1 := mul_left_cancel₀ (hψ1 k) h1
    have hgβ : ∀ i, (g k).β i 0 = (x k).2 i := fun i =>
      mul_left_cancel₀ (hψ1 k) (add_left_cancel (congrFun h2 i))
    exact Prod.ext hgα (funext hgβ)
  have hall := prodSemidirect_eq_univ_aux (Λ := Lam M) Γ hΓ1 hmul hinv g0 hg0 hopen
  obtain ⟨-, g, hgG, hpi0g⟩ := hall (fun k => (a k, b k)) ha
  exact ⟨g, hgG, fun k => ⟨congrArg Prod.fst (hpi0g k),
    fun i => congrFun (congrArg Prod.snd (hpi0g k)) i⟩⟩

/-- T5/T6 helper: an affine substitution `Y_j ↦ a_j Y_j + b_j` (`a_j ≠ 0`) is injective on
polynomials, and evaluates as the substituted point. -/
private theorem affSubst_ne_zero {Λ σ : Type*} [Field Λ] (a b : σ → Λ) (ha : ∀ j, a j ≠ 0)
    {g : MvPolynomial σ Λ} (hg : g ≠ 0) :
    MvPolynomial.aeval (fun j => X j * C (a j) + C (b j)) g ≠ 0 := by
  intro h0
  let ψalg : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial σ Λ :=
    MvPolynomial.aeval (fun j => (X j - C (b j)) * C (a j)⁻¹)
  have hcomp : ψalg.comp (MvPolynomial.aeval (fun j => X j * C (a j) + C (b j))) =
      AlgHom.id Λ (MvPolynomial σ Λ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, ψalg, MvPolynomial.algebraMap_eq]
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (ha j), map_one, mul_one]
    ring
  have hleft : Function.LeftInverse ψalg
      (MvPolynomial.aeval (R := Λ) (fun j => X j * C (a j) + C (b j))) := fun P => by
    have := congrArg (fun F => F P) hcomp
    simpa [AlgHom.comp_apply] using this
  exact hg (hleft.injective (by rw [h0, map_zero]))

private theorem eval_affSubst {Λ σ : Type*} [Field Λ] (a b y : σ → Λ) (g : MvPolynomial σ Λ) :
    eval y (MvPolynomial.aeval (fun j => X j * C (a j) + C (b j)) g) =
      eval (fun j => y j * a j + b j) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C]

/-- T6 helper: a copy of `prodDirect_eq_univ` (stated later in this file, in `section Group`),
proved with the affine substitution helpers so that `lam_GSetP_surj` can use it. -/
private theorem prodDirect_eq_univ_aux {Λ : Type*} [Field Λ] [IsAlgClosed Λ] {L : Type*}
    [Fintype L] (Γ : Set (κ → Λ × (L → Λ)))
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, (fun k => ((x k).1 * (y k).1, (x k).2 + (y k).2)) ∈ Γ)
    (hinv : ∀ x ∈ Γ, (fun k => ((x k).1⁻¹, -(x k).2)) ∈ Γ)
    (g : MvPolynomial (Σ _ : κ, Option L) Λ) (hg : g ≠ 0)
    (hopen : ∀ x : κ → Λ × (L → Λ), (∀ k, (x k).1 ≠ 0) →
      eval (fun j => Option.elim' (x j.1).1 (x j.1).2 j.2) g ≠ 0 → x ∈ Γ) :
    ∀ x : κ → Λ × (L → Λ), (∀ k, (x k).1 ≠ 0) → x ∈ Γ := by
  classical
  intro x hx
  let σ := Σ _ : κ, Option L
  let a : σ → Λ := fun j => Option.elim' (x j.1).1 (fun _ => 1) j.2
  let b : σ → Λ := fun j => Option.elim' 0 (x j.1).2 j.2
  have ha : ∀ j, a j ≠ 0 := by
    rintro ⟨k, o⟩
    cases o with
    | none => exact hx k
    | some _ => exact one_ne_zero
  have hφ := affSubst_ne_zero a b ha hg
  let D : MvPolynomial σ Λ := ∏ k, X ⟨k, none⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero _
  obtain ⟨y, hyP⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero (mul_ne_zero hD hg) hφ)
  rw [map_mul, map_mul] at hyP
  have hDy : eval y D ≠ 0 := fun h0 => hyP (by rw [h0, zero_mul, zero_mul])
  have hgy : eval y g ≠ 0 := fun h0 => hyP (by rw [h0, mul_zero, zero_mul])
  have hφy : eval y (MvPolynomial.aeval (fun j => X j * C (a j) + C (b j)) g) ≠ 0 :=
    fun h0 => hyP (by rw [h0, mul_zero])
  have hy1 : ∀ k, y ⟨k, none⟩ ≠ 0 := by
    intro k h0
    apply hDy
    simp only [D, map_prod, MvPolynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ k) h0
  let ypt : κ → Λ × (L → Λ) := fun k => (y ⟨k, none⟩, fun l => y ⟨k, some l⟩)
  have hy_elim : (fun j : σ => Option.elim' (ypt j.1).1 (ypt j.1).2 j.2) = y := by
    funext ⟨k, o⟩; cases o <;> rfl
  have hypt : ypt ∈ Γ := hopen ypt hy1 (by rw [hy_elim]; exact hgy)
  let z : κ → Λ × (L → Λ) := fun k => (y ⟨k, none⟩ * (x k).1, fun l => y ⟨k, some l⟩ + (x k).2 l)
  have hz_eval : (fun j => y j * a j + b j) = fun j : σ => Option.elim' (z j.1).1 (z j.1).2 j.2 := by
    funext ⟨k, o⟩
    cases o with
    | none => exact add_zero _
    | some l => exact congrArg (· + (x k).2 l) (mul_one _)
  have hz : z ∈ Γ := hopen z (fun k => mul_ne_zero (hy1 k) (hx k))
    (by rw [← hz_eval, ← eval_affSubst]; exact hφy)
  have hprod := hmul _ (hinv ypt hypt) _ hz
  have hxeq : (fun k => ((ypt k).1⁻¹ * (z k).1, -(ypt k).2 + (z k).2)) = x := by
    funext k
    refine Prod.ext ?_ ?_
    · change (y ⟨k, none⟩)⁻¹ * (y ⟨k, none⟩ * (x k).1) = (x k).1
      rw [← mul_assoc, inv_mul_cancel₀ (hy1 k), one_mul]
    · funext l
      change -y ⟨k, some l⟩ + (y ⟨k, some l⟩ + (x k).2 l) = (x k).2 l
      ring
  rwa [hxeq] at hprod

/-- T5/T6 (`lem:ghost`(b) + last assertion of `lem:torsor`): `λ(pr_α G(Λ)) = λ(𝒰)`, blockwise
`λ = lamCoords p`. Route (as `Torsor.lam_GSet_surj`): same as `pi0_GSetP_surj` with
`lam_XSetP_dense` (logarithmic coordinates as `A_j / f^e`), `lamCoords_tmul_eq`, and
`prodDirect_eq_univ`. -/
theorem lam_GSetP_surj (h : Case1P (Fq := Fq) ρ hρ π u)
    (α : κ → Fin (N + 1) → Lam M) (hα : ∀ k, α k 0 ≠ 0) :
    ∃ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u,
      ∀ k, lamCoords (ringChar M) (g k).α = lamCoords (ringChar M) (α k) := by
  classical
  let p : ℕ := ringChar M
  let Lg := LogIdx (N := N) p
  haveI : Fintype Lg := by
    dsimp [Lg, LogIdx]
    infer_instance
  let σ := Σ _ : κ, Option Lg
  let ΨΛ := PsiLamP (Fq := Fq) (N := N) ρ hρ π u
  have hΨu : (PsiP (Fq := Fq) (N := N) ρ hρ π u).IsUnit := PsiP_isUnit (fun k => (h.per k).1) u
  have hΨΛu : ΨΛ.IsUnit := by
    intro k h0
    apply hΨu k
    exact (algebraMap (LaurentSeries M) (Lam M)).injective
      (by simpa [ΨΛ, PsiLamP, PPt.map, Pt.map] using h0)
  obtain ⟨ψ, hψ1, hψeq⟩ : ∃ ψ : κ → Lam M × (Lg → Lam M), (∀ k, (ψ k).1 ≠ 0) ∧
      ∀ k, (ΨΛ k).α 0 = (ψ k).1 ∧ ∀ j : Lg, logVec (ΨΛ k).α j.1.1 = (ψ k).2 j :=
    ⟨fun k => ((ΨΛ k).α 0, fun j : Lg => logVec (ΨΛ k).α j.1.1), hΨΛu,
      fun k => ⟨rfl, fun j => rfl⟩⟩
  have hae : ∀ (y : PIdx n N → Lam M) (Q : MvPolynomial (PIdx n N) (Lam M)),
      MvPolynomial.aeval (R := Lam M) y Q = eval y Q := fun _ _ => rfl
  let I : Ideal (MvPolynomial (PIdx n N) (Lam M)) :=
    Ideal.map (MvPolynomial.map (algebraMap (RatFunc M) (Lam M)))
      (PIdealP (Fq := Fq) (N := N) ρ hρ π u)
  let f := lamDen n N (Lam M)
  let A := lamNum n N (Lam M) p
  have hrat_x : ∀ x : PPt n N (Lam M), x.IsUnit →
      (fun j => eval x.coords (A j) / eval x.coords f ^ N) =
        fun j : σ => lamCoords p (x j.1).α j.2 := by
    intro x hx
    funext j
    have := aeval_lamNum_div (B := Lam M) p x hx j
    rw [hae, hae] at this
    exact this
  have hdense : ∀ Q : MvPolynomial σ (Lam M),
      (∀ y : PIdx n N → Lam M, (∀ P ∈ I, eval y P = 0) → eval y f ≠ 0 →
        eval (fun j => eval y (A j) / eval y f ^ N) Q = 0) → Q = 0 := by
    intro Q hQ
    refine lam_XSetP_dense (Fq := Fq) (N := N) h Q ?_
    intro x hx
    have hyI : ∀ P ∈ I, eval x.coords P = 0 := by
      intro P hP
      have hle : I ≤ RingHom.ker (MvPolynomial.eval x.coords) := by
        rw [Ideal.map_le_iff_le_comap]
        intro R hR
        exact hx.2 R hR
      exact hle hP
    have hyf : eval x.coords f ≠ 0 := by
      have := aeval_lamDen_ne (B := Lam M) x hx.1
      rw [hae] at this
      exact this
    have hres := hQ x.coords hyI hyf
    rw [hrat_x x hx.1] at hres
    exact hres
  obtain ⟨gpol, hgne, hopen_poly⟩ := image_contains_basicOpen (Λ := Lam M) I f N A hdense
  have hX_of_z : ∀ z : σ → Lam M, eval z gpol ≠ 0 →
      ∃ x ∈ XSetP (Fq := Fq) (N := N) ρ hρ π u, (fun j : σ => lamCoords p (x j.1).α j.2) = z := by
    intro z hz
    obtain ⟨y, hyI, hyf, hmap⟩ := hopen_poly z hz
    let xy : PPt n N (Lam M) := fun k =>
      ⟨fun a => y ⟨k, (none, a)⟩, fun i a => y ⟨k, (some i, a)⟩⟩
    have hcoords : xy.coords = y := by
      funext ⟨k, o, a⟩
      cases o <;> rfl
    rw [← hcoords] at hyf hyI hmap
    have hxyu : xy.IsUnit := isUnit_of_aeval_lamDen (B := Lam M) xy
      (by rw [hae]; exact hyf)
    refine ⟨xy, ⟨hxyu, fun P hP => hyI _ (Ideal.mem_map_of_mem _ hP)⟩, ?_⟩
    rw [← hrat_x xy hxyu]
    exact hmap
  let Γ : Set (κ → Lam M × (Lg → Lam M)) :=
    {x | (∀ k, (x k).1 ≠ 0) ∧ ∃ g ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u,
      ∀ k, lamCoords p (g k).α = Option.elim' (x k).1 (x k).2}
  have hsub := GSetP_subgroup (Fq := Fq) (N := N) h
  have hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, (fun k => ((x k).1 * (y k).1, (x k).2 + (y k).2)) ∈ Γ := by
    rintro x ⟨hx1, g, hg, hxlam⟩ y ⟨hy1, g', hg', hylam⟩
    refine ⟨fun k => mul_ne_zero (hx1 k) (hy1 k), g.mul g', hsub.2.1 g hg g' hg', fun k => ?_⟩
    change lamCoords p (tmul (g k).α (g' k).α) = _
    rw [lamCoords_tmul_eq p _ _ (hg.1 k) (hg'.1 k)]
    funext o
    cases o with
    | none =>
        exact congrArg₂ (· * ·) (congrFun (hxlam k) none) (congrFun (hylam k) none)
    | some j =>
        exact congrArg₂ (· + ·) (congrFun (hxlam k) (some j)) (congrFun (hylam k) (some j))
  have hinv : ∀ x ∈ Γ, (fun k => ((x k).1⁻¹, -(x k).2)) ∈ Γ := by
    rintro x ⟨hx1, g, hg, hxlam⟩
    choose gi hgi0 hgi1 _ using fun k => Pt.exists_inv (g k) (hg.1 k)
    have hgiG : (gi : PPt n N (Lam M)) ∈ GSetP (Fq := Fq) (N := N) ρ hρ π u :=
      hsub.2.2 g hg gi (funext hgi1)
    refine ⟨fun k => inv_ne_zero (hx1 k), gi, hgiG, fun k => ?_⟩
    rw [lamCoords_inv_eq p (g k).α (gi k).α (hg.1 k) (hgi0 k) (congrArg Pt.α (hgi1 k))]
    funext o
    cases o with
    | none =>
        exact congrArg (·⁻¹) (congrFun (hxlam k) none)
    | some j =>
        exact congrArg (- ·) (congrFun (hxlam k) (some j))
  let a : σ → Lam M := fun j => Option.elim' (ψ j.1).1 (fun _ => 1) j.2
  let b : σ → Lam M := fun j => Option.elim' 0 (ψ j.1).2 j.2
  have ha : ∀ j, a j ≠ 0 := by
    rintro ⟨k, o⟩
    cases o with
    | none => exact hψ1 k
    | some _ => exact one_ne_zero
  let g0 : MvPolynomial σ (Lam M) := MvPolynomial.aeval (fun j => X j * C (a j) + C (b j)) gpol
  have hg0 : g0 ≠ 0 := affSubst_ne_zero a b ha hgne
  let zof : (κ → Lam M × (Lg → Lam M)) → σ → Lam M := fun x j =>
    Option.elim' ((ψ j.1).1 * (x j.1).1) (fun l => (ψ j.1).2 l + (x j.1).2 l) j.2
  have h_eval_g0 : ∀ x : κ → Lam M × (Lg → Lam M),
      eval (fun j : σ => Option.elim' (x j.1).1 (x j.1).2 j.2) g0 = eval (zof x) gpol := by
    intro x
    rw [eval_affSubst]
    have hfun : (fun j : σ => Option.elim' (x j.1).1 (x j.1).2 j.2 * a j + b j) = zof x := by
      funext ⟨k, o⟩
      cases o with
      | none => exact (add_zero _).trans (mul_comm _ _)
      | some l => exact ((congrArg (· + (ψ k).2 l) (mul_one _))).trans (add_comm _ _)
    rw [hfun]
  have hopen : ∀ x : κ → Lam M × (Lg → Lam M), (∀ k, (x k).1 ≠ 0) →
      eval (fun j : σ => Option.elim' (x j.1).1 (x j.1).2 j.2) g0 ≠ 0 → x ∈ Γ := by
    intro x hx1 hgx
    rw [h_eval_g0] at hgx
    obtain ⟨xy, hxyX, hlamxy⟩ := hX_of_z (zof x) hgx
    rw [XSetP_eq (Fq := Fq) (N := N) h] at hxyX
    obtain ⟨g, hgG, hgxy⟩ := hxyX
    refine ⟨hx1, g, hgG, fun k => ?_⟩
    have hαeq : tmul (ΨΛ k).α (g k).α = (xy k).α := congrArg (fun w => (w k).α) hgxy
    have hl : ∀ o, lamCoords p (tmul (ΨΛ k).α (g k).α) o = zof x ⟨k, o⟩ := fun o => by
      rw [hαeq]; exact congrFun hlamxy ⟨k, o⟩
    simp_rw [lamCoords_tmul_eq p _ _ (hΨΛu k) (hgG.1 k)] at hl
    funext o
    cases o with
    | none =>
        have h0 := hl none
        rw [(hψeq k).1] at h0
        exact mul_left_cancel₀ (hψ1 k) h0
    | some j =>
        have h0 : logVec (ΨΛ k).α j.1.1 + logVec (g k).α j.1.1 = (ψ k).2 j + (x k).2 j :=
          hl (some j)
        rw [(hψeq k).2 j] at h0
        exact add_left_cancel h0
  have hall := prodDirect_eq_univ_aux (Λ := Lam M) Γ hmul hinv g0 hg0 hopen
  let xpair : κ → Lam M × (Lg → Lam M) := fun k => ((α k) 0, fun j : Lg => logVec (α k) j.1.1)
  obtain ⟨-, g, hgG, hlamg⟩ := hall xpair hα
  refine ⟨g, hgG, fun k => ?_⟩
  rw [hlamg k]
  funext o
  cases o <;> rfl

end Carlitz

/-! ### Group theory of `H(Λ)` (T7, product versions) -/

section Group

variable {Λ : Type*} [Field Λ] [IsAlgClosed Λ]


/-- T6-2a, product version of `Torsor.semidirect_eq_univ`: a subset of
`∏_k (Λ^× ⋉ Λ^{n k})` closed under the group law and inverses and containing
`{g ≠ 0} ∩ {all a_k ≠ 0}` for a nonzero polynomial `g` is everything. Route: as in the rank-one
proof (translate `g` by the substitution `y ↦ y·x`, blockwise; a nonzero polynomial and its
translate have a common nonvanishing point with all `a_k ≠ 0`). -/
theorem prodSemidirect_eq_univ [Fintype κ]
    (Γ : Set (∀ k : κ, Λ × (Fin (n k) → Λ))) (hΓ1 : ∀ x ∈ Γ, ∀ k, (x k).1 ≠ 0)
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ,
      (fun k => ((x k).1 * (y k).1, fun i => (x k).2 i + (x k).1 * (y k).2 i)) ∈ Γ)
    (hinv : ∀ x ∈ Γ, (fun k => ((x k).1⁻¹, fun i => -((x k).1⁻¹ * (x k).2 i))) ∈ Γ)
    (g : MvPolynomial (Σ k : κ, Option (Fin (n k))) Λ) (hg : g ≠ 0)
    (hopen : ∀ x : ∀ k : κ, Λ × (Fin (n k) → Λ), (∀ k, (x k).1 ≠ 0) →
      eval (fun j => Option.elim' (x j.1).1 (x j.1).2 j.2) g ≠ 0 → x ∈ Γ) :
    ∀ x : ∀ k : κ, Λ × (Fin (n k) → Λ), (∀ k, (x k).1 ≠ 0) → x ∈ Γ := by
  classical
  intro x hx
  let σ := Σ k : κ, Option (Fin (n k))
  let f : σ → MvPolynomial σ Λ := fun j =>
    Option.elim' (X j * C (x j.1).1)
      (fun i => X j + X ⟨j.1, none⟩ * C ((x j.1).2 i)) j.2
  let φ : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial σ Λ := aeval f
  have hφ_ne : φ g ≠ 0 := by
    intro h0
    let f' : σ → MvPolynomial σ Λ := fun j =>
      Option.elim' (X j * C (x j.1).1⁻¹)
        (fun i => X j - X ⟨j.1, none⟩ * C ((x j.1).1⁻¹ * (x j.1).2 i)) j.2
    let ψ : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial σ Λ := aeval f'
    have hcomp : ψ.comp φ = AlgHom.id Λ (MvPolynomial σ Λ) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨k, o⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      cases o with
      | none =>
        have hφX : φ (X ⟨k, none⟩) = X ⟨k, none⟩ * C (x k).1 := by simp [φ, f]
        have hψ : ψ (X ⟨k, none⟩ * C (x k).1) = (X ⟨k, none⟩ * C (x k).1⁻¹) * C (x k).1 := by
          simp [ψ, f']
        rw [hφX, hψ, mul_assoc, ← map_mul, inv_mul_cancel₀ (hx k), map_one, mul_one]
      | some i =>
        have hφX : φ (X ⟨k, some i⟩) = X ⟨k, some i⟩ + X ⟨k, none⟩ * C ((x k).2 i) := by
          simp [φ, f]
        have hψ : ψ (X ⟨k, some i⟩ + X ⟨k, none⟩ * C ((x k).2 i)) =
            (X ⟨k, some i⟩ - X ⟨k, none⟩ * C ((x k).1⁻¹ * (x k).2 i)) +
              (X ⟨k, none⟩ * C (x k).1⁻¹) * C ((x k).2 i) := by
          simp [ψ, f', map_add, map_mul]
        rw [hφX, hψ, show C ((x k).1⁻¹ * (x k).2 i) = C (x k).1⁻¹ * C ((x k).2 i) by
          rw [map_mul]]
        ring
    have hleft : Function.LeftInverse ψ φ := fun P => by
      have := congrArg (fun F => F P) hcomp
      simpa [AlgHom.comp_apply] using this
    exact hg (hleft.injective (by simpa using h0))
  let D : MvPolynomial σ Λ := ∏ k, X ⟨k, none⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero _
  have hP : D * g * φ g ≠ 0 := mul_ne_zero (mul_ne_zero hD hg) hφ_ne
  obtain ⟨y, hyP⟩ := exists_eval_ne_zero_of_ne_zero hP
  rw [map_mul, map_mul] at hyP
  have hDy : eval y D ≠ 0 := fun h0 => hyP (by rw [h0, zero_mul, zero_mul])
  have hgy : eval y g ≠ 0 := fun h0 => hyP (by rw [h0, mul_zero, zero_mul])
  have hφy : eval y (φ g) ≠ 0 := fun h0 => hyP (by rw [h0, mul_zero])
  have hy1 : ∀ k, y ⟨k, none⟩ ≠ 0 := by
    intro k h0
    apply hDy
    simp only [D, map_prod, MvPolynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ k) h0
  let ypt : ∀ k : κ, Λ × (Fin (n k) → Λ) := fun k => (y ⟨k, none⟩, fun i => y ⟨k, some i⟩)
  have hy_elim : (fun j : σ => Option.elim' (ypt j.1).1 (ypt j.1).2 j.2) = y := by
    funext ⟨k, o⟩; cases o <;> rfl
  have hypt_mem : ypt ∈ Γ := by
    apply hopen ypt hy1
    rw [hy_elim]; exact hgy
  let z : ∀ k : κ, Λ × (Fin (n k) → Λ) :=
    fun k => (y ⟨k, none⟩ * (x k).1, fun i => y ⟨k, some i⟩ + y ⟨k, none⟩ * (x k).2 i)
  have hφ_eval : eval y (φ g) = eval (fun j : σ => Option.elim' (z j.1).1 (z j.1).2 j.2) g := by
    change eval y (MvPolynomial.aeval f g) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := f) (φ := (MvPolynomial.aeval (R := Λ) y)) g
    have h2 : eval y (MvPolynomial.aeval f g) = MvPolynomial.aeval (fun o => eval y (f o)) g := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hfun : (fun o => eval y (f o)) = fun j : σ => Option.elim' (z j.1).1 (z j.1).2 j.2 := by
      funext ⟨k, o⟩
      cases o with
      | none => simp [f, z]
      | some i => simp [f, z]
    rw [hfun]
    exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Λ) (f := _)) g
  have hzmem : z ∈ Γ := by
    apply hopen z (fun k => mul_ne_zero (hy1 k) (hx k))
    rw [← hφ_eval]; exact hφy
  have hprod := hmul _ (hinv ypt hypt_mem) _ hzmem
  have hxeq : (fun k => ((ypt k).1⁻¹ * (z k).1,
      fun i => -((ypt k).1⁻¹ * (ypt k).2 i) + (ypt k).1⁻¹ * (z k).2 i)) = x := by
    funext k
    refine Prod.ext ?_ ?_
    · change (y ⟨k, none⟩)⁻¹ * (y ⟨k, none⟩ * (x k).1) = (x k).1
      rw [← mul_assoc, inv_mul_cancel₀ (hy1 k), one_mul]
    · funext i
      change -((y ⟨k, none⟩)⁻¹ * y ⟨k, some i⟩) +
        (y ⟨k, none⟩)⁻¹ * (y ⟨k, some i⟩ + y ⟨k, none⟩ * (x k).2 i) = (x k).2 i
      have hb : (y ⟨k, none⟩)⁻¹ * (y ⟨k, some i⟩ + y ⟨k, none⟩ * (x k).2 i) =
          (y ⟨k, none⟩)⁻¹ * y ⟨k, some i⟩ + (x k).2 i := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (hy1 k), one_mul]
      rw [hb]
      ring
  rwa [hxeq] at hprod

/-- T6-2b, product version of `Torsor.direct_eq_univ` (for `∏_k (Λ^× × Λ^L)`). -/
theorem prodDirect_eq_univ [Fintype κ] {L : Type*} [Fintype L]
    (Γ : Set (κ → Λ × (L → Λ))) (hΓ1 : ∀ x ∈ Γ, ∀ k, (x k).1 ≠ 0)
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, (fun k => ((x k).1 * (y k).1, (x k).2 + (y k).2)) ∈ Γ)
    (hinv : ∀ x ∈ Γ, (fun k => ((x k).1⁻¹, -(x k).2)) ∈ Γ)
    (g : MvPolynomial (Σ _ : κ, Option L) Λ) (hg : g ≠ 0)
    (hopen : ∀ x : κ → Λ × (L → Λ), (∀ k, (x k).1 ≠ 0) →
      eval (fun j => Option.elim' (x j.1).1 (x j.1).2 j.2) g ≠ 0 → x ∈ Γ) :
    ∀ x : κ → Λ × (L → Λ), (∀ k, (x k).1 ≠ 0) → x ∈ Γ := by
  classical
  intro x hx
  let σ := Σ _ : κ, Option L
  let f : σ → MvPolynomial σ Λ := fun j =>
    Option.elim' (X j * C (x j.1).1) (fun l => X j + C ((x j.1).2 l)) j.2
  let φ : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial σ Λ := aeval f
  have hφ_ne : φ g ≠ 0 := by
    intro h0
    let f' : σ → MvPolynomial σ Λ := fun j =>
      Option.elim' (X j * C (x j.1).1⁻¹) (fun l => X j - C ((x j.1).2 l)) j.2
    let ψ : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial σ Λ := aeval f'
    have hcomp : ψ.comp φ = AlgHom.id Λ (MvPolynomial σ Λ) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨k, o⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      cases o with
      | none =>
        have hφX : φ (X ⟨k, none⟩) = X ⟨k, none⟩ * C (x k).1 := by simp [φ, f]
        have hψ : ψ (X ⟨k, none⟩ * C (x k).1) = (X ⟨k, none⟩ * C (x k).1⁻¹) * C (x k).1 := by
          simp [ψ, f']
        rw [hφX, hψ, mul_assoc, ← map_mul, inv_mul_cancel₀ (hx k), map_one, mul_one]
      | some l =>
        have hφX : φ (X ⟨k, some l⟩) = X ⟨k, some l⟩ + C ((x k).2 l) := by simp [φ, f]
        have hψ : ψ (X ⟨k, some l⟩ + C ((x k).2 l)) =
            (X ⟨k, some l⟩ - C ((x k).2 l)) + C ((x k).2 l) := by
          simp [ψ, f', map_add]
        rw [hφX, hψ]
        ring
    have hleft : Function.LeftInverse ψ φ := fun P => by
      have := congrArg (fun F => F P) hcomp
      simpa [AlgHom.comp_apply] using this
    exact hg (hleft.injective (by simpa using h0))
  let D : MvPolynomial σ Λ := ∏ k, X ⟨k, none⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero _
  have hP : D * g * φ g ≠ 0 := mul_ne_zero (mul_ne_zero hD hg) hφ_ne
  obtain ⟨y, hyP⟩ := exists_eval_ne_zero_of_ne_zero hP
  rw [map_mul, map_mul] at hyP
  have hDy : eval y D ≠ 0 := fun h0 => hyP (by rw [h0, zero_mul, zero_mul])
  have hgy : eval y g ≠ 0 := fun h0 => hyP (by rw [h0, mul_zero, zero_mul])
  have hφy : eval y (φ g) ≠ 0 := fun h0 => hyP (by rw [h0, mul_zero])
  have hy1 : ∀ k, y ⟨k, none⟩ ≠ 0 := by
    intro k h0
    apply hDy
    simp only [D, map_prod, MvPolynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ k) h0
  let ypt : κ → Λ × (L → Λ) := fun k => (y ⟨k, none⟩, fun l => y ⟨k, some l⟩)
  have hy_elim : (fun j : σ => Option.elim' (ypt j.1).1 (ypt j.1).2 j.2) = y := by
    funext ⟨k, o⟩; cases o <;> rfl
  have hypt_mem : ypt ∈ Γ := by
    apply hopen ypt hy1
    rw [hy_elim]; exact hgy
  let z : κ → Λ × (L → Λ) := fun k => (y ⟨k, none⟩ * (x k).1, fun l => y ⟨k, some l⟩ + (x k).2 l)
  have hφ_eval : eval y (φ g) = eval (fun j : σ => Option.elim' (z j.1).1 (z j.1).2 j.2) g := by
    change eval y (MvPolynomial.aeval f g) = _
    have h1 := MvPolynomial.comp_aeval_apply (f := f) (φ := (MvPolynomial.aeval (R := Λ) y)) g
    have h2 : eval y (MvPolynomial.aeval f g) = MvPolynomial.aeval (fun o => eval y (f o)) g := by
      simpa [MvPolynomial.aeval_eq_eval] using h1
    rw [h2]
    have hfun : (fun o => eval y (f o)) = fun j : σ => Option.elim' (z j.1).1 (z j.1).2 j.2 := by
      funext ⟨k, o⟩
      cases o with
      | none => simp [f, z]
      | some l => simp [f, z]
    rw [hfun]
    exact congrFun (MvPolynomial.aeval_eq_eval (S₁ := Λ) (f := _)) g
  have hzmem : z ∈ Γ := by
    apply hopen z (fun k => mul_ne_zero (hy1 k) (hx k))
    rw [← hφ_eval]; exact hφy
  have hprod := hmul _ (hinv ypt hypt_mem) _ hzmem
  have hxeq : (fun k => ((ypt k).1⁻¹ * (z k).1, -(ypt k).2 + (z k).2)) = x := by
    funext k
    refine Prod.ext ?_ ?_
    · change (y ⟨k, none⟩)⁻¹ * (y ⟨k, none⟩ * (x k).1) = (x k).1
      rw [← mul_assoc, inv_mul_cancel₀ (hy1 k), one_mul]
    · funext l
      change -(y ⟨k, some l⟩) + (y ⟨k, some l⟩ + (x k).2 l) = (x k).2 l
      ring
  rwa [hxeq] at hprod

/-- T7a helper (one block): the kernel of `λ` consists of `p`-th powers. If `β β' = 1` and
`λ(β) = λ(δ)`, then `δ = β η^p` with `η_0 = 1`. (Body of `Torsor.kernel_unit_step`.) -/
private lemma ker_single_mrt (p : ℕ) [Fact p.Prime] [CharP Λ p]
    (β β' δ : Fin (N + 1) → Λ) (hβ0 : β 0 ≠ 0) (hβ'0 : β' 0 ≠ 0) (hδ0 : δ 0 ≠ 0)
    (hββ' : tmul β β' = fun a => if a.1 = 0 then 1 else 0)
    (hβlam : lamCoords p β = lamCoords p δ) :
    ∃ η : Fin (N + 1) → Λ, η 0 = 1 ∧ δ = tmul β (truncPow η p) := by
  classical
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
  refine ⟨η, hη0, ?_⟩
  rw [htrunc]
  change δ = tmul β (tmul β' δ)
  rw [← tmul_assoc, hββ', one_tmul]

/-- T7a, product version of `Torsor.units_eq_of_lam`. -/
theorem units_eq_of_lamP (p : ℕ) [Fact p.Prime] [CharP Λ p]
    (P : Set (κ → Fin (N + 1) → Λ)) (hP0 : ∀ α ∈ P, ∀ k, α k 0 ≠ 0)
    (hmul : ∀ α ∈ P, ∀ β ∈ P, (fun k => tmul (α k) (β k)) ∈ P)
    (hinv : ∀ α ∈ P, ∃ β ∈ P, (fun k => tmul (α k) (β k)) =
      fun _ a => if a.1 = 0 then 1 else 0)
    (hlam : ∀ α : κ → Fin (N + 1) → Λ, (∀ k, α k 0 ≠ 0) →
      ∃ β ∈ P, ∀ k, lamCoords p (β k) = lamCoords p (α k)) :
    ∀ α : κ → Fin (N + 1) → Λ, (∀ k, α k 0 ≠ 0) → α ∈ P := by
  classical
  -- kernel step (all blocks at once)
  have hstep : ∀ δ : κ → Fin (N + 1) → Λ, (∀ k, δ k 0 ≠ 0) →
      ∃ β ∈ P, ∃ η : κ → Fin (N + 1) → Λ, (∀ k, η k 0 = 1) ∧
        ∀ k, δ k = tmul (β k) (truncPow (η k) p) := by
    intro δ hδ
    obtain ⟨β, hβP, hβlam⟩ := hlam δ hδ
    obtain ⟨β', hβ'P, hββ'⟩ := hinv β hβP
    have hk : ∀ k, ∃ η : Fin (N + 1) → Λ, η 0 = 1 ∧ δ k = tmul (β k) (truncPow η p) :=
      fun k => ker_single_mrt p (β k) (β' k) (δ k) (hP0 β hβP k) (hP0 β' hβ'P k) (hδ k)
        (congr_fun hββ' k) (hβlam k)
    choose η hη0 hηeq using hk
    exact ⟨β, hβP, η, hη0, hηeq⟩
  let idv : Fin (N + 1) → Λ := fun a => if a.1 = 0 then 1 else 0
  have hidmem : (fun _ => idv) ∈ P := by
    obtain ⟨β, hβP, _⟩ := hlam (fun _ => idv) (fun _ => by simp [idv])
    obtain ⟨β', hβ'P, hprod⟩ := hinv β hβP
    have hid_eq : (fun _ : κ => idv) = fun k => tmul (β k) (β' k) := by
      rw [hprod]
    rw [hid_eq]
    exact hmul β hβP β' hβ'P
  have hpowmem : ∀ β ∈ P, ∀ k : ℕ, (fun j => truncPow (β j) k) ∈ P := by
    intro β hβ k
    induction k with
    | zero => exact hidmem
    | succ k ih =>
        change (fun j => tmul (β j) (truncPow (β j) k)) ∈ P
        exact hmul β hβ _ ih
  intro α hα0
  obtain ⟨ρ0, hρ0P, δ0, hδ00, hαeq0⟩ := hstep α hα0
  have hiter : ∀ k : ℕ, 1 ≤ k → ∃ ρ ∈ P, ∃ δ : κ → Fin (N + 1) → Λ,
      (∀ j, δ j 0 = 1) ∧ ∀ j, α j = tmul (ρ j) (truncPow (δ j) (p ^ k)) := by
    intro k
    induction k with
    | zero => intro hk0; omega
    | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨ρ0, hρ0P, δ0, hδ00, fun j => ?_⟩
          rw [pow_one]
          exact hαeq0 j
        · obtain ⟨ρ, hρP, δ, hδ0, hαeq⟩ := ih (Nat.pos_of_ne_zero hk0)
          obtain ⟨β, hβP, η, hη0, hδeq⟩ :=
            hstep δ (fun j => by rw [hδ0 j]; exact one_ne_zero)
          refine ⟨fun j => tmul (ρ j) (truncPow (β j) (p ^ k)),
            hmul ρ hρP _ (hpowmem β hβP (p ^ k)), η, hη0, fun j => ?_⟩
          rw [hαeq j, hδeq j, truncPow_tmul, truncPow_truncPow,
            show p * p ^ k = p ^ (k + 1) by rw [pow_succ'], tmul_assoc]
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hN : N < p ^ (N + 1) :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (le_trans (Nat.pow_le_pow_right two_pos N.le_succ)
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _))
  obtain ⟨ρ, hρP, δ, hδ0, hαeq⟩ := hiter (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
  have htriv : ∀ j, truncPow (δ j) (p ^ (N + 1)) = idv := by
    intro j
    funext mFin
    by_cases hm0 : mFin.1 = 0
    · have h0 := (truncPow_pow_char_apply p (δ j) (N + 1)).1
      have heq : mFin = ⟨0, Nat.succ_pos N⟩ := Fin.ext hm0
      rw [heq, h0, show (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 from rfl, hδ0 j, one_pow]
      simp [idv]
    · have hpos : 0 < mFin.1 := Nat.pos_of_ne_zero hm0
      have hlt : mFin.1 < p ^ (N + 1) := by have := mFin.2; omega
      rw [(truncPow_pow_char_apply p (δ j) (N + 1)).2 (by have := mFin.2; omega) hpos hlt]
      simp only [idv, hm0, ite_false]
  have hαρ : α = ρ := by
    funext j
    rw [hαeq j, htriv j, tmul_one]
  rw [hαρ]
  exact hρP


/-- T7b, product version of `Torsor.subgroup_eq_univ`. Same four steps, blockwise (the
commutator uses one scalar `a ≠ 0, 1` in all blocks). -/
theorem subgroup_eq_univP [Finite κ] (G : Set (PPt n N Λ))
    (hG0 : ∀ g ∈ G, g.IsUnit) (hone : PPt.one ∈ G)
    (hmul : ∀ g ∈ G, ∀ g' ∈ G, g.mul g' ∈ G) (hinv : ∀ g ∈ G, ∀ g', g.mul g' = PPt.one → g' ∈ G)
    (hpi0 : ∀ a : κ → Λ, (∀ k, a k ≠ 0) → ∀ b : ∀ k, Fin (n k) → Λ,
      ∃ g ∈ G, ∀ k, (g k).α 0 = a k ∧ ∀ i, (g k).β i 0 = b k i)
    (hα : ∀ α : κ → Fin (N + 1) → Λ, (∀ k, α k 0 ≠ 0) → ∃ g ∈ G, ∀ k, (g k).α = α k) :
    ∀ g : PPt n N Λ, g.IsUnit → g ∈ G := by
  classical
  let idv : Fin (N + 1) → Λ := fun a => if a.1 = 0 then 1 else 0
  -- Translation embedding
  let tr : (∀ k, Fin (n k) → Fin (N + 1) → Λ) → PPt n N Λ := fun v k => ⟨idv, v k⟩
  have htr_add : ∀ v w, (tr v).mul (tr w) = tr (v + w) := by
    intro v w
    funext k
    ext i a
    · exact congr_fun (one_tmul idv) i
    · dsimp [tr, PPt.mul, Pt.mul]
      rw [congr_fun (one_tmul (w k i)) a]
  have htr_zero : tr 0 = PPt.one := by funext k; ext i a <;> rfl
  have htr_neg_mem : ∀ v, tr v ∈ G → tr (-v) ∈ G := by
    intro v hv
    apply hinv (tr v) hv (tr (-v))
    rw [htr_add, add_neg_cancel, htr_zero]
  have hex_inv_mem : ∀ g ∈ G, ∃ gi ∈ G, g.mul gi = PPt.one ∧ gi.mul g = PPt.one := by
    intro g hg
    choose gi _ h1 h2 using fun k => Pt.exists_inv (g k) (hG0 g hg k)
    exact ⟨gi, hinv g hg gi (funext h1), funext h1, funext h2⟩
  -- conjugation
  have hconj : ∀ g ∈ G, ∀ v, tr v ∈ G → tr (fun k i => tmul (g k).α (v k i)) ∈ G := by
    intro g hg v hv
    obtain ⟨gi, hgi, hg_gi, _⟩ := hex_inv_mem g hg
    have heq : (g.mul (tr v)).mul gi = tr (fun k i => tmul (g k).α (v k i)) := by
      funext k
      have hk := congr_fun hg_gi k
      ext i a
      · dsimp [tr, PPt.mul, Pt.mul]
        rw [tmul_one]
        exact congr_fun (congr_arg Pt.α hk) i
      · dsimp [tr, PPt.mul, Pt.mul]
        rw [tmul_one]
        have hβ0 : (g k).β i a + tmul (g k).α ((gi k).β i) a = 0 := by
          have := congr_fun (congr_fun (congr_arg Pt.β hk) i) a
          simpa [PPt.mul, Pt.mul, PPt.one, Pt.one] using this
        calc ((g k).β i a + tmul (g k).α (v k i) a) + tmul (g k).α ((gi k).β i) a
            = tmul (g k).α (v k i) a + ((g k).β i a + tmul (g k).α ((gi k).β i) a) := by ring
          _ = tmul (g k).α (v k i) a := by rw [hβ0, add_zero]
    rw [← heq]
    exact hmul _ (hmul g hg (tr v) hv) gi hgi
  -- Step 1: commutators give translations with prescribed constant terms.
  have hstep1 : ∀ b : ∀ k, Fin (n k) → Λ, ∃ v, tr v ∈ G ∧ ∀ k i, v k i 0 = b k i := by
    intro b
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset Λ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨ha0, ha1⟩ := ha
    have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    obtain ⟨g₁, hg₁, hg₁0⟩ := hpi0 (fun _ => a) (fun _ => ha0) (fun _ _ => 0)
    obtain ⟨g₂, hg₂, hg₂0⟩ := hpi0 (fun _ => 1) (fun _ => one_ne_zero)
      (fun k i => (a - 1)⁻¹ * b k i)
    obtain ⟨g₁i, hg₁i, hg₁_inv, _⟩ := hex_inv_mem g₁ hg₁
    obtain ⟨g₂i, hg₂i, hg₂_inv, _⟩ := hex_inv_mem g₂ hg₂
    let comm := ((g₁.mul g₂).mul g₁i).mul g₂i
    have hcomm_mem : comm ∈ G := hmul _ (hmul _ (hmul g₁ hg₁ g₂ hg₂) g₁i hg₁i) g₂i hg₂i
    have hcomm_α : ∀ k, (comm k).α = idv := by
      intro k
      dsimp [comm, PPt.mul, Pt.mul]
      rw [tmul_assoc (g₁ k).α (g₂ k).α (g₁i k).α, tmul_comm (g₂ k).α (g₁i k).α,
        ← tmul_assoc (g₁ k).α (g₁i k).α (g₂ k).α]
      have h1 : tmul (g₁ k).α (g₁i k).α = idv := congr_arg Pt.α (congr_fun hg₁_inv k)
      have h2 : tmul (g₂ k).α (g₂i k).α = idv := congr_arg Pt.α (congr_fun hg₂_inv k)
      rw [h1, one_tmul, h2]
    have hcomm_eq : comm = tr (fun k => (comm k).β) := by
      funext k
      ext i c
      · exact congr_fun (hcomm_α k) i
      · rfl
    refine ⟨fun k => (comm k).β, hcomm_eq ▸ hcomm_mem, fun k i => ?_⟩
    obtain ⟨hg₁α, hg₁β⟩ := hg₁0 k
    obtain ⟨hg₂α, hg₂β⟩ := hg₂0 k
    have hk1 := congr_fun hg₁_inv k
    have hk2 := congr_fun hg₂_inv k
    have hg₁iα : (g₁i k).α 0 = a⁻¹ := by
      have := congr_fun (congr_arg Pt.α hk1) 0
      dsimp [PPt.mul, Pt.mul, PPt.one, Pt.one] at this
      rw [tmul_zero_idx, hg₁α] at this
      exact eq_inv_of_mul_eq_one_right this
    have hg₁iβ : (g₁i k).β i 0 = 0 := by
      have := congr_fun (congr_fun (congr_arg Pt.β hk1) i) 0
      dsimp [PPt.mul, Pt.mul, PPt.one, Pt.one] at this
      rw [tmul_zero_idx, hg₁α, hg₁β i, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left ha0
    have hg₂iβ : (g₂i k).β i 0 = -((a - 1)⁻¹ * b k i) := by
      have := congr_fun (congr_fun (congr_arg Pt.β hk2) i) 0
      dsimp [PPt.mul, Pt.mul, PPt.one, Pt.one] at this
      rw [tmul_zero_idx, hg₂α, hg₂β i, one_mul] at this
      exact eq_neg_of_add_eq_zero_right this
    dsimp [comm, PPt.mul, Pt.mul]
    rw [tmul_zero_idx, tmul_zero_idx, tmul_zero_idx, tmul_zero_idx, tmul_zero_idx, tmul_zero_idx]
    rw [hg₁α, hg₁β i, hg₂α, hg₂β i, hg₁iα, hg₁iβ, hg₂iβ]
    field_simp [ha0, ha1']
    ring
  -- Step 2: shifting by `ε^m` in all blocks.
  have hshift : ∀ (m : ℕ), 1 ≤ m → m ≤ N → ∀ v, tr v ∈ G →
      tr (fun k i a => if m ≤ a.1 then v k i ⟨a.1 - m, by have := a.2; omega⟩ else 0) ∈ G := by
    intro m hm1 hmN v hv
    let γ : Fin (N + 1) → Λ := fun c => if c.1 = 0 ∨ c.1 = m then 1 else 0
    have hγ0 : γ 0 ≠ 0 := by simp [γ]
    obtain ⟨g, hg, hgα⟩ := hα (fun _ => γ) (fun _ => hγ0)
    have hc : tr (fun k i => tmul γ (v k i)) ∈ G := by
      have := hconj g hg v hv
      simp only [hgα] at this
      exact this
    have hdiff : tr (fun k i => tmul γ (v k i) - v k i) ∈ G := by
      have heq : (tr (fun k i => tmul γ (v k i))).mul (tr (-v)) =
          tr (fun k i => tmul γ (v k i) - v k i) := by
        rw [htr_add]
        congr 1; funext k i a; simp [sub_eq_add_neg]
      rw [← heq]
      exact hmul _ hc _ (htr_neg_mem v hv)
    have htmul_γ : ∀ k (i : Fin (n k)) (a : Fin (N + 1)),
        tmul γ (v k i) a - v k i a =
          if m ≤ a.1 then v k i ⟨a.1 - m, by have := a.2; omega⟩ else 0 := by
      intro k i a
      have hm_ne0 : m ≠ 0 := by omega
      have hsum : tmul γ (v k i) a =
          v k i a + (if m ≤ a.1 then v k i ⟨a.1 - m, by have := a.2; omega⟩ else 0) := by
        unfold tmul
        have h0_mem : (0 : Fin (N + 1)) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have ht0 : (if (0 : Fin (N + 1)).1 ≤ a.1 then
            γ 0 * v k i ⟨a.1 - (0 : Fin (N + 1)).1, by have := a.2; omega⟩ else 0) =
              v k i a := by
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
    funext k
    ext i a
    · rfl
    · exact (htmul_γ k i a).symm
  -- Step 3: every translation lies in `G`.
  have hall_tr : ∀ (j : ℕ) (w : ∀ k, Fin (n k) → Fin (N + 1) → Λ),
      (∀ k i (a : Fin (N + 1)), a.1 < N + 1 - j → w k i a = 0) → tr w ∈ G := by
    intro j
    induction j with
    | zero =>
      intro w hw
      have hw0 : w = 0 := by
        funext k i a
        exact hw k i a (by have := a.2; omega)
      rw [hw0, htr_zero]
      exact hone
    | succ j ih =>
      intro w hw
      by_cases hk : N + 1 ≤ j
      · exact ih w (fun k i a ha => hw k i a (by omega))
      · let m : ℕ := N - j
        have hmN : m ≤ N := by omega
        obtain ⟨v, hvG, hv0⟩ := hstep1 (fun k i => w k i ⟨m, by omega⟩)
        let t : ∀ k, Fin (n k) → Fin (N + 1) → Λ :=
          if m = 0 then v
          else fun k i a => if m ≤ a.1 then v k i ⟨a.1 - m, by have := a.2; omega⟩ else 0
        have htG : tr t ∈ G := by
          by_cases hm0 : m = 0
          · simp only [t, ite_eq_left hm0]; exact hvG
          · simp only [t, ite_eq_right hm0]; exact hshift m (by omega) hmN v hvG
        let w' : ∀ k, Fin (n k) → Fin (N + 1) → Λ := w - t
        have hw'_van : ∀ k i (a : Fin (N + 1)), a.1 < N + 1 - j → w' k i a = 0 := by
          intro k i a ha
          by_cases hlt : a.1 < m
          · have hwa : w k i a = 0 := hw k i a (by omega)
            have hta : t k i a = 0 := by
              by_cases hm0 : m = 0
              · omega
              · simp [t, ite_eq_right hm0, show ¬ m ≤ a.1 by omega]
            simp [w', hwa, hta]
          · have ham : a.1 = m := by omega
            have hta : t k i a = w k i ⟨m, by omega⟩ := by
              by_cases hm0 : m = 0
              · simp only [t, ite_eq_left hm0]
                have ha0 : a = 0 := Fin.ext (show a.1 = 0 by omega)
                rw [congr_arg (v k i) ha0, hv0 k i]
              · simp only [t, ite_eq_right hm0, ite_eq_left (by omega : m ≤ a.1)]
                have h0 : (⟨a.1 - m, by have := a.2; omega⟩ : Fin (N + 1)) = 0 :=
                  Fin.ext (by simp; omega)
                rw [h0, hv0 k i]
            have hwa_eq : w k i a = w k i ⟨m, by omega⟩ := congr_arg (w k i) (Fin.ext ham)
            show w k i a - t k i a = 0
            rw [hta, hwa_eq, sub_self]
        have hw'G : tr w' ∈ G := ih w' hw'_van
        have heq : (tr w').mul (tr t) = tr w := by
          rw [htr_add]
          congr 1; funext k i a; simp [w']
        rw [← heq]
        exact hmul _ hw'G _ htG
  -- Step 4: conclude.
  intro g hg
  obtain ⟨g₁, hg₁, hg₁α⟩ := hα (fun k => (g k).α) hg
  obtain ⟨g₁i, hg₁i, hmul_id, hinv₁⟩ := hex_inv_mem g₁ hg₁
  let t : PPt n N Λ := g₁i.mul g
  have ht_eq : t = tr (fun k => (t k).β) := by
    funext k
    ext i c
    · have h1 := congr_arg Pt.α (congr_fun hinv₁ k)
      dsimp [t, PPt.mul, Pt.mul] at h1 ⊢
      rw [← hg₁α k]
      exact congr_fun h1 i
    · rfl
  have htG : t ∈ G := ht_eq ▸ hall_tr (N + 1) _ (fun k i a ha => by omega)
  have hg_eq : g₁.mul t = g := by
    dsimp [t]
    rw [← PPt.mul_assoc, hmul_id, PPt.one_mul]
  rw [← hg_eq]
  exact hmul g₁ hg₁ t htG

end Group

/-! ### T8: Case 1 -/

section Case1

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
variable [Fintype κ]

/-- T8 (Case 1 of `thm:functional`, several ranks): the coordinates of `Ψ` are algebraically
independent over `M(t)`. Route: `GSetP_subgroup`, `units_eq_of_lamP` (with `lam_GSetP_surj`) gives
`pr_α G = 𝒰`, then `subgroup_eq_univP` (with `pi0_GSetP_surj`) gives `G = H`, then
`PIdealP_eq_bot_of_GSetP`. -/
theorem case1_coords {ρ : κ → ℕ} {hρ : ∀ k, 0 < ρ k} {π : κ → M} {u : ∀ k, Fin (n k) → M}
    (h : Case1P (Fq := Fq) ρ hρ π u) :
    AlgebraicIndependent (RatFunc M) (PsiP (Fq := Fq) (N := N) ρ hρ π u).coords := by
  classical
  have hMp : CharP M (ringChar Fq) := MRZ.charP_M (Fq := Fq) (M := M)
  have hring : ringChar M = ringChar Fq := ringChar.eq M (ringChar Fq)
  haveI : Fact (ringChar M).Prime := ⟨by rw [hring]; exact CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI hcharL : CharP (Lam M) (ringChar M) := by
    rw [hring]
    have hR : CharP (RatFunc M) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap M (RatFunc M)) (ringChar Fq)).mp hMp
    have hL : CharP (LaurentSeries M) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc M) (LaurentSeries M)) (ringChar Fq)).mp hR
    exact (RingHom.charP_iff_charP (algebraMap (LaurentSeries M) (Lam M)) (ringChar Fq)).mp hL
  obtain ⟨hone, hmulG, hinvG⟩ := GSetP_subgroup (Fq := Fq) (N := N) h
  let G := GSetP (Fq := Fq) (N := N) ρ hρ π u
  let P : Set (κ → Fin (N + 1) → Lam M) := {α | ∃ g ∈ G, (fun k => (g k).α) = α}
  have hP0 : ∀ α ∈ P, ∀ k, α k 0 ≠ 0 := by
    rintro α ⟨g, hg, rfl⟩ k; exact hg.1 k
  have hPmul : ∀ α ∈ P, ∀ β ∈ P, (fun k => tmul (α k) (β k)) ∈ P := by
    rintro α ⟨g, hg, rfl⟩ β ⟨g', hg', rfl⟩
    exact ⟨g.mul g', hmulG g hg g' hg', rfl⟩
  have hPinv : ∀ α ∈ P, ∃ β ∈ P, (fun k => tmul (α k) (β k)) =
      fun _ a => if a.1 = 0 then 1 else 0 := by
    rintro α ⟨g, hg, rfl⟩
    choose gi _ hgi1 _ using fun k => Pt.exists_inv (g k) (hg.1 k)
    have hgi : g.mul gi = PPt.one := funext hgi1
    refine ⟨fun k => (gi k).α, ⟨gi, hinvG g hg gi hgi, rfl⟩, ?_⟩
    funext k
    exact congr_arg Pt.α (hgi1 k)
  have hPlam : ∀ α : κ → Fin (N + 1) → Lam M, (∀ k, α k 0 ≠ 0) →
      ∃ β ∈ P, ∀ k, lamCoords (ringChar M) (β k) = lamCoords (ringChar M) (α k) := by
    intro α hα
    obtain ⟨g, hg, hgl⟩ := lam_GSetP_surj h α hα
    exact ⟨fun k => (g k).α, ⟨g, hg, rfl⟩, hgl⟩
  have hPall := units_eq_of_lamP (Λ := Lam M) (ringChar M) P hP0 hPmul hPinv hPlam
  have hG : ∀ g : PPt n N (Lam M), g.IsUnit → g ∈ G :=
    subgroup_eq_univP G (fun g hg => hg.1) hone hmulG hinvG
      (fun a ha b => pi0_GSetP_surj h a ha b)
      (fun α hα => by
        obtain ⟨g, hg, hgα⟩ := hPall α hα
        exact ⟨g, hg, fun k => congr_fun hgα k⟩)
  have hbot := PIdealP_eq_bot_of_GSetP h hG
  exact (RingHom.injective_iff_ker_eq_bot _).mpr hbot

/-- Reindexing `(Σ k, Fin (n k + 1)) × Fin (N + 1) ≃ Σ k, Option (Fin (n k)) × Fin (N + 1)`. -/
def caseEquiv : (Σ k, Fin (n k + 1)) × Fin (N + 1) ≃ PIdx n N where
  toFun x := ⟨x.1.1, (Fin.cases none some x.1.2, x.2)⟩
  invFun y := (⟨y.1, Option.elim y.2.1 0 Fin.succ⟩, y.2.2)
  left_inv := by
    rintro ⟨⟨k, i⟩, a⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp
  right_inv := by
    rintro ⟨k, (_ | j), a⟩
    · rfl
    · simp

/-- PB-F3 in the indexing of `PhaseB.case1_multiRank`. -/
theorem case1_multiRank_core (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (π : κ → M)
    (hπ : ∀ k, π k ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).expVal (π k) = 0)
    (u : ∀ k, Fin (n k) → M)
    (hli : ∀ k, LinearIndependent (carlitzKr Fq M (ρ k)) (Fin.cons (π k) (u k) : Fin (n k + 1) → M)) :
    AlgebraicIndependent (RatFunc M) (fun xa : (Σ k, Fin (n k + 1)) × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ M (hasseT xa.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (ρ xa.1.1) (hρ xa.1.1)).fSeries
          ((Fin.cons (π xa.1.1) (u xa.1.1) : Fin (n xa.1.1 + 1) → M) xa.1.2))) :
        LaurentSeries M)) := by
  have h := case1_coords (Fq := Fq) (N := N) (⟨hinj, hπ, hli⟩ : Case1P (Fq := Fq) ρ hρ π u)
  have hcomp : (PsiP (Fq := Fq) (N := N) ρ hρ π u).coords ∘ (caseEquiv (n := n) (N := N)) =
      (fun xa : (Σ k, Fin (n k + 1)) × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ M (hasseT xa.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (ρ xa.1.1) (hρ xa.1.1)).fSeries
          ((Fin.cons (π xa.1.1) (u xa.1.1) : Fin (n xa.1.1 + 1) → M) xa.1.2))) :
        LaurentSeries M)) := by
    funext ⟨⟨k, i⟩, a⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  rw [← hcomp, algebraicIndependent_equiv]
  exact h

end Case1

end MRT

end DenisAxSchanuel
