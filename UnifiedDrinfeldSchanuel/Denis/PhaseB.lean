module

public import UnifiedDrinfeldSchanuel.Foundations.DefsB
public import UnifiedDrinfeldSchanuel.Denis.Assembly
public import UnifiedDrinfeldSchanuel.Denis.TriRankOne
public import UnifiedDrinfeldSchanuel.Denis.PhaseBTri
public import UnifiedDrinfeldSchanuel.Denis.PhaseBTransfer
public import UnifiedDrinfeldSchanuel.Denis.MultiRankZeroth
public import UnifiedDrinfeldSchanuel.Denis.MultiRankTorsor
public import UnifiedDrinfeldSchanuel.Denis.PhaseBExchange

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Phase B assembly: `thm:main`(b) and `cor:carlitz` (tasks PB-*)

Preprint `main.tex`, §`sec:scalar` (case (b) of `thm:main`) and §`sec:consequences`
(`cor:carlitz`). The statements are in `StatementB.lean`. Here:

* **Functional side** (§`sec:scalar`): `zeroth_multiRank` (`prop:zeroth`), `ghost_multiRank`
  (`lem:ghost`), `case1_multiRank` (torsor argument, first half of the proof of
  `thm:functional`), `functional_multiRank` (`thm:functional`, general case),
  `functional_gcol_of_f` (`f`-columns to `σf`-columns, as `functional_of_general`), and the
  numerical degree `CarlitzFunctionalDegree` with `carlitzFunctionalDegree_sum` (proved).
* **From functions to numbers**: `transfer_second_carlitz_arith/rel` is the *second assertion*
  of `thm:transfer` (specialization form). It is NOT a consequence of the frozen Theorem A when
  `h > 0`: Theorem A needs the functional independence over `L(t)` at the generic point
  `ξ ∈ L^n`, while `thm:functional` is only available at numerical points `u ∈ M^n`
  (`M` complete, algebraically closed, with a norm; `L = Frac S` has none). The second assertion
  transfers the numerical hypothesis through the same specialization (`Transfer/Main.lean`,
  `Transfer/Relative.lean`) by keeping the extra nonvanishing conditions in the prime.
* `exists_retained_carlitz`: the greedy choice of the retained arguments (end of the proof of
  `thm:main`(b)).
* `mainB_carlitz_arith_proof/rel_proof`: assembly of `thm:main`(b).
* `tri_family_mem_arith/rel`, `exists_algebraicIndependent_of_mem_adjoin`,
  `carlitz_schanuel_arith_proof/rel_proof`: `cor:carlitz` from `thm:main`(b) and Lemma `tri`.
-/

universe u uB uL uι uκ

namespace DenisAxSchanuel

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Numerical functional degree -/

/-- Numerical functional degree: at every `C_∞`-like `M` and every `u ∈ M^ι` whose arguments are
linearly independent over `k_ρ = 𝔽_{q^ρ}(θ)` within each rank block `{i : r i = ρ}`, some `d`
of the Hasse derivatives `𝒟_t^{[a]} σ f_{C^{(r_i)},u_i}` (`a < l_i`, i.e. the entries of
`𝒢_{C^{(r_i)},l_i}(u_i)`) are algebraically independent over `M(t)`. -/
def CarlitzFunctionalDegree (Fq : Type*) [Field Fq] [Fintype Fq] {ι : Type*}
    (r : ι → ℕ) (hr : ∀ i, 0 < r i) (l : ι → ℕ) (d : ℕ) : Prop :=
  ∀ (M : Type u) [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M] (u : ι → M),
    (∀ ρ : ℕ, LinearIndependent (carlitzKr Fq M ρ) (fun i : {i : ι // r i = ρ} => u i.1)) →
    ∃ s : Finset (Σ i : ι, Fin (l i)), s.card = d ∧
      AlgebraicIndependent (RatFunc M) (fun j : s =>
        (HahnSeries.ofPowerSeries ℤ M (hasseT j.1.2.1
          ((carlitzRankData (Fq := Fq) (K := M) (r j.1.1) (hr j.1.1)).Gcol (u j.1.1)
            ⟨0, Nat.one_pos⟩)) : LaurentSeries M))

/-! ### Helpers for PB-F5 (copied from `Assembly.lean` with `Fin n` replaced by an index type) -/

/-- T10 helper: `hasseT a ((X - C θ) * f + C c)` for `a = 0` and `a = k + 1`. -/
private lemma pb_hasseT_linear_mul_add_C {L : Type*} [CommRing L] (θ c : L) (f : PowerSeries L) :
    (hasseT 0 ((PowerSeries.X - PowerSeries.C θ) * f + PowerSeries.C c) =
      (PowerSeries.X - PowerSeries.C θ) * hasseT 0 f + PowerSeries.C c) ∧
    (∀ k : ℕ, hasseT (k + 1) ((PowerSeries.X - PowerSeries.C θ) * f + PowerSeries.C c) =
      (PowerSeries.X - PowerSeries.C θ) * hasseT (k + 1) f + hasseT k f) := by
  have hadd : ∀ (a : ℕ) (g₁ g₂ : PowerSeries L), hasseT a (g₁ + g₂) = hasseT a g₁ + hasseT a g₂ :=
    fun a g₁ g₂ => by ext b; simp [mul_add]
  have h0 : ∀ g : PowerSeries L, hasseT 0 g = g := fun g => by ext b; simp
  have hC : ∀ k : ℕ, hasseT (k + 1) (PowerSeries.C c) = 0 := fun k => by
    ext b; rw [coeff_hasseT, PowerSeries.coeff_C, ite_eq_right (by omega), mul_zero, map_zero]
  have hlin0 : hasseT 0 (PowerSeries.X - PowerSeries.C θ : PowerSeries L) =
      PowerSeries.X - PowerSeries.C θ := h0 _
  have hlin1 : hasseT 1 (PowerSeries.X - PowerSeries.C θ : PowerSeries L) = 1 := by
    ext b
    rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero b), sub_zero, PowerSeries.coeff_one]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  have hlin_ge2 : ∀ j : ℕ, hasseT (j + 2) (PowerSeries.X - PowerSeries.C θ : PowerSeries L) = 0 := by
    intro j; ext b
    rw [coeff_hasseT, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero, map_zero]
  refine ⟨by rw [h0, h0], fun k => ?_⟩
  rw [hadd, hC, add_zero, hasseT_mul]
  rw [Finset.sum_range_succ']
  rw [Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range k,
      hasseT (1 + (j + 1)) (PowerSeries.X - PowerSeries.C θ) *
        hasseT (k + 1 - (1 + (j + 1))) f = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [show 1 + (j + 1) = j + 2 by omega, hlin_ge2, zero_mul]
  simp only [htail, add_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_right, hlin0, hlin1,
    one_mul, add_comm]

/-- T10 helper: generator image of the triangular endomorphism `X_{i,0} ↦ tθ * X_{i,0} + c_i`,
`X_{i,a+1} ↦ tθ * X_{i,a+1} + X_{i,a}`. -/
noncomputable def pb_triangularVal {F : Type*} [CommRing F] {ι : Type*} {N : ℕ}
    (tθ : F) (c : ι → F) (ia : ι × Fin (N + 1)) :
    MvPolynomial (ι × Fin (N + 1)) F :=
  match ia.2 with
  | ⟨0, _⟩ => MvPolynomial.C tθ * MvPolynomial.X ia + MvPolynomial.C (c ia.1)
  | ⟨k + 1, hk⟩ => MvPolynomial.C tθ * MvPolynomial.X ia +
      MvPolynomial.X (ia.1, (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (N + 1)))

private lemma pb_triangularVal_zero {F : Type*} [CommRing F] {ι : Type*} {N : ℕ}
    (tθ : F) (c : ι → F) (i : ι) (h : 0 < N + 1) :
    pb_triangularVal tθ c (i, ⟨0, h⟩) =
      MvPolynomial.C tθ * MvPolynomial.X (i, ⟨0, h⟩) + MvPolynomial.C (c i) := rfl

private lemma pb_triangularVal_succ {F : Type*} [CommRing F] {ι : Type*} {N : ℕ}
    (tθ : F) (c : ι → F) (i : ι) (k : ℕ) (h : k + 1 < N + 1) :
    pb_triangularVal tθ c (i, ⟨k + 1, h⟩) =
      MvPolynomial.C tθ * MvPolynomial.X (i, ⟨k + 1, h⟩) +
        MvPolynomial.X (i, ⟨k, Nat.lt_of_succ_lt h⟩) := rfl

/-- T10 helper: inverse generator image for `pb_triangularVal`. -/
private noncomputable def pb_triangularInvAux {F : Type*} [Field F] {ι : Type*} {N : ℕ}
    (tθ : F) (c : ι → F) (i : ι) : ∀ (a : ℕ), a < N + 1 →
      MvPolynomial (ι × Fin (N + 1)) F
  | 0, ha => MvPolynomial.C tθ⁻¹ *
      (MvPolynomial.X (i, (⟨0, ha⟩ : Fin (N + 1))) - MvPolynomial.C (c i))
  | k + 1, ha => MvPolynomial.C tθ⁻¹ *
      (MvPolynomial.X (i, (⟨k + 1, ha⟩ : Fin (N + 1))) -
        pb_triangularInvAux tθ c i k (Nat.lt_of_succ_lt ha))

private lemma pb_triangularInvAux_zero {F : Type*} [Field F] {ι : Type*} {N : ℕ}
    (tθ : F) (c : ι → F) (i : ι) (ha : 0 < N + 1) :
    pb_triangularInvAux tθ c i 0 ha =
      MvPolynomial.C tθ⁻¹ * (MvPolynomial.X (i, (⟨0, ha⟩ : Fin (N + 1))) - MvPolynomial.C (c i)) := rfl

private lemma pb_triangularInvAux_succ {F : Type*} [Field F] {ι : Type*} {N : ℕ}
    (tθ : F) (c : ι → F) (i : ι) (k : ℕ) (ha : k + 1 < N + 1) :
    pb_triangularInvAux tθ c i (k + 1) ha =
      MvPolynomial.C tθ⁻¹ * (MvPolynomial.X (i, (⟨k + 1, ha⟩ : Fin (N + 1))) -
        pb_triangularInvAux tθ c i k (Nat.lt_of_succ_lt ha)) := rfl

/-- T10 helper: `pb_triangularVal` induces an injective `F`-algebra endomorphism when `tθ ≠ 0`. -/
private lemma pb_triangular_aeval_injective {F : Type*} [Field F] {ι : Type*} {N : ℕ}
    (tθ : F) (htθ : tθ ≠ 0) (c : ι → F) :
    Function.Injective (MvPolynomial.aeval (R := F) (pb_triangularVal (N := N) tθ c)) := by
  let σ := ι × Fin (N + 1)
  let Φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := MvPolynomial.aeval (pb_triangularVal tθ c)
  let Ψval : σ → MvPolynomial σ F := fun ia => pb_triangularInvAux tθ c ia.1 ia.2.1 ia.2.2
  let Ψ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := MvPolynomial.aeval Ψval
  have hΨ_Φ : Ψ.comp Φ = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, ⟨a, ha⟩⟩
    rw [AlgHom.comp_apply, AlgHom.id_apply,
      show Φ (MvPolynomial.X (i, ⟨a, ha⟩)) = pb_triangularVal tθ c (i, ⟨a, ha⟩) from
        MvPolynomial.aeval_X _ _]
    have hΨX : ∀ ia : σ, Ψ (MvPolynomial.X ia) = Ψval ia := fun ia => MvPolynomial.aeval_X Ψval ia
    have hΨC : ∀ r : F, Ψ (MvPolynomial.C r) = MvPolynomial.C r :=
      fun r => MvPolynomial.aeval_C Ψval r
    cases a with
    | zero =>
      rw [pb_triangularVal_zero, map_add, map_mul, hΨC, hΨC, hΨX,
        show Ψval (i, ⟨0, ha⟩) = pb_triangularInvAux tθ c i 0 ha from rfl,
        pb_triangularInvAux_zero,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ htθ, map_one, one_mul, sub_add_cancel]
    | succ k =>
      rw [pb_triangularVal_succ, map_add, map_mul, hΨC, hΨX, hΨX,
        show Ψval (i, ⟨k + 1, ha⟩) = pb_triangularInvAux tθ c i (k + 1) ha from rfl,
        show Ψval (i, ⟨k, Nat.lt_of_succ_lt ha⟩) =
          pb_triangularInvAux tθ c i k (Nat.lt_of_succ_lt ha) from rfl,
        pb_triangularInvAux_succ,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ htθ, map_one, one_mul, sub_add_cancel]
  exact Function.HasLeftInverse.injective ⟨Ψ, fun P => DFunLike.congr_fun hΨ_Φ P⟩

/-- T10 helper: algebraic independence is preserved when replacing `f i` by
`g i = (X - C θ) * f i + C (c i)` under all Hasse operators `hasseT a`, `a ≤ N`. -/
private lemma pb_algebraicIndependent_hasseT_linear {L : Type*} [Field L] {ι : Type*} {N : ℕ}
    (θ : L) (c₀ : ι → L) (f g : ι → PowerSeries L)
    (htel : ∀ i, g i = (PowerSeries.X - PowerSeries.C θ) * f i + PowerSeries.C (c₀ i))
    (hgen : AlgebraicIndependent (RatFunc L) (fun ia : ι × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ L (hasseT ia.2.1 (f ia.1)) : LaurentSeries L))) :
    AlgebraicIndependent (RatFunc L) (fun ia : ι × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ L (hasseT ia.2.1 (g ia.1)) : LaurentSeries L)) := by
  let tθ : RatFunc L := algebraMap (Polynomial L) (RatFunc L) (Polynomial.X - Polynomial.C θ)
  have htθ_ne : tθ ≠ 0 := fun h0 =>
    Polynomial.X_sub_C_ne_zero θ
      (IsFractionRing.injective (Polynomial L) (RatFunc L) (by rw [map_zero]; exact h0))
  have htθ_laurent : algebraMap (RatFunc L) (LaurentSeries L) tθ =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.X - PowerSeries.C θ) := by
    rw [show tθ = algebraMap (Polynomial L) (RatFunc L) (Polynomial.X - Polynomial.C θ) from rfl,
      ← IsScalarTower.algebraMap_apply (Polynomial L) (RatFunc L) (LaurentSeries L)]
    change HahnSeries.ofPowerSeries ℤ L ((Polynomial.X - Polynomial.C θ : Polynomial L) : PowerSeries L) = _
    simp [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  let c : ι → RatFunc L := fun i => RatFunc.C (c₀ i)
  have hΦ_inj : Function.Injective (MvPolynomial.aeval (R := RatFunc L) (pb_triangularVal (N := N) tθ c)) :=
    pb_triangular_aeval_injective tθ htθ_ne c
  have hcomp :
      MvPolynomial.aeval (R := RatFunc L)
        (fun ia : ι × Fin (N + 1) => (HahnSeries.ofPowerSeries ℤ L
          (hasseT ia.2.1 (g ia.1)) : LaurentSeries L)) =
      (MvPolynomial.aeval (R := RatFunc L)
        (fun ia : ι × Fin (N + 1) => (HahnSeries.ofPowerSeries ℤ L
          (hasseT ia.2.1 (f ia.1)) : LaurentSeries L))).comp
        (MvPolynomial.aeval (R := RatFunc L) (pb_triangularVal (N := N) tθ c)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, ⟨a, ha⟩⟩
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, htel i]
    have ⟨h0, hsucc⟩ := pb_hasseT_linear_mul_add_C θ (c₀ i) (f i)
    have hc_eq : algebraMap (RatFunc L) (LaurentSeries L) (c i) =
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.C (c₀ i)) := by
      have hp : c i = algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (c₀ i)) := rfl
      rw [hp, ← IsScalarTower.algebraMap_apply (Polynomial L) (RatFunc L) (LaurentSeries L)]
      change HahnSeries.ofPowerSeries ℤ L ((Polynomial.C (c₀ i) : Polynomial L) : PowerSeries L) = _
      simp [Polynomial.coe_C]
    cases a with
    | zero =>
      rw [pb_triangularVal_zero, h0]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        htθ_laurent, hc_eq]
    | succ k =>
      rw [pb_triangularVal_succ, hsucc k]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        htθ_laurent]
  have hev_inj := (algebraicIndependent_iff_injective_aeval).mp hgen
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q hPQ
  apply hΦ_inj
  apply hev_inj
  have h1 := DFunLike.congr_fun hcomp P
  have h2 := DFunLike.congr_fun hcomp Q
  rw [AlgHom.comp_apply] at h1 h2
  exact h1.symm.trans (hPQ.trans h2)


/-! ### The functional side (§`sec:scalar`) -/

section Functional

variable {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]

/-- PB-F1 (`prop:zeroth`). Blocks `k : κ` of distinct ranks `ρ k`, periods `π k ≠ 0` of
`C^{(ρ k)}`, and `π k, u k 0, …, u k (n k - 1)` linearly independent over `k_{ρ k}`. Then the
functions `ω_k = f_{π k}` and `f_{u k i}` (all blocks) are algebraically independent over
`M(t)`. Route: `B1 = weights_multi_eq_zero`, `B2 = eq_zero_of_fSeries_rat_rank`,
`B3 = fSeries_rank_frob`, fixed fields for `σ_Q`, `Q = q^{lcm ρ}` (generalize `isConstRat_of_frac`
from `q` to `Q`), then the proof of `prop:zeroth` (leading monomial, `p`-power peeling as in
`zeroth_algebraicIndependent`, minimal-support argument over `k_{ρ}`). -/
theorem zeroth_multiRank {κ : Type*} [Fintype κ] (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (n : κ → ℕ) (π : κ → M)
    (hπ : ∀ k, π k ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).expVal (π k) = 0)
    (u : ∀ k, Fin (n k) → M)
    (hli : ∀ k, LinearIndependent (carlitzKr Fq M (ρ k)) (Fin.cons (π k) (u k) : Fin (n k + 1) → M)) :
    AlgebraicIndependent (RatFunc M) (fun x : (Σ k, Fin (n k + 1)) =>
      (HahnSeries.ofPowerSeries ℤ M
        ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries
          ((Fin.cons (π x.1) (u x.1) : Fin (n x.1 + 1) → M) x.2)) : LaurentSeries M)) :=
  MRZ.zeroth_multiRank_core ρ hρ hinj n π hπ u hli

/-- PB-F2 (`lem:ghost`, all ranks). `ω_k` and the logarithmic coordinates `W_{k,m}`
(`1 ≤ m ≤ N`, `p ∤ m`) are algebraically independent over `M(t)`. Route: `lem:ghost`(a), the
vanishing of `S_{j,L}` along the Frobenius orbits `O_j` of `lem:weights` (generalize
`ghost_no_identity` and `core_no_identity` from `q` to `Q`, with the least-rank argument),
then (b) as in `ghost_algebraicIndependent` using `weights_multi_eq_zero`. -/
theorem ghost_multiRank {κ : Type*} [Fintype κ] (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (π : κ → M)
    (hπ : ∀ k, π k ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).expVal (π k) = 0)
    (N : ℕ) :
    AlgebraicIndependent (RatFunc M)
      (fun x : (Σ _ : κ, Option {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar M ∣ m.1}) =>
        (Option.elim' (HahnSeries.ofPowerSeries ℤ M
          ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1)))
          (fun m : {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar M ∣ m.1} =>
            logCoord ((carlitzRankData (Fq := Fq) (K := M) (ρ x.1) (hρ x.1)).fSeries (π x.1))
              m.1.1) : Option {m : Fin (N + 1) // 1 ≤ m.1 ∧ ¬ ringChar M ∣ m.1} →
                LaurentSeries M) x.2) :=
  MRZ.ghost_multiRank_core ρ hρ hinj π hπ N

/-- PB-F3 (torsor argument, `Case 1` of `thm:functional`). Under the hypotheses of
`zeroth_multiRank`, all `𝒟_t^{[a]} ω_k` and `𝒟_t^{[a]} f_{u k i}` (`a ≤ N`) are algebraically
independent over `M(t)`. Route: product of the groups `H_k = T_k^× ⋉ T_k^{n_k}` (`T_k =
𝔽_Q(t)[ε]/(ε^{N+1})`), generalizing `Torsor.lean` (`Pt`, `transl`, `ideal_eq_map_fixed`,
`GSet_subgroup`, `pi0_GSet_surj` from `zeroth_multiRank`, `lam_GSet_surj` from
`ghost_multiRank`, `units_eq_of_lam`, `subgroup_eq_univ`, `case1_algebraicIndependent`); the
torsor lemma `lem:torsor` is unchanged since it is stated for any `(𝖡, σ)`. -/
theorem case1_multiRank {κ : Type*} [Fintype κ] (ρ : κ → ℕ) (hρ : ∀ k, 0 < ρ k)
    (hinj : Function.Injective ρ) (n : κ → ℕ) (π : κ → M)
    (hπ : ∀ k, π k ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) (ρ k) (hρ k)).expVal (π k) = 0)
    (u : ∀ k, Fin (n k) → M)
    (hli : ∀ k, LinearIndependent (carlitzKr Fq M (ρ k)) (Fin.cons (π k) (u k) : Fin (n k + 1) → M))
    (N : ℕ) :
    AlgebraicIndependent (RatFunc M) (fun xa : (Σ k, Fin (n k + 1)) × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ M (hasseT xa.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (ρ xa.1.1) (hρ xa.1.1)).fSeries
          ((Fin.cons (π xa.1.1) (u xa.1.1) : Fin (n xa.1.1 + 1) → M) xa.1.2))) :
        LaurentSeries M)) :=
  MRT.case1_multiRank_core ρ hρ hinj π hπ u hli

/-- PB-F4 (`thm:functional`, general case, `f`-form). If, for every rank `ρ`, the arguments
`u i` with `r i = ρ` are linearly independent over `k_ρ`, then the `𝒟_t^{[a]} f_{r i, u i}`
(`i : ι`, `a ≤ N`) are algebraically independent over `M(t)`. Route: as in
`general_algebraicIndependent` (T9): blocks `κ = image r`, periods from
`exists_carlitz_rank_period`; if `π_ρ ∉ U_ρ` apply `case1_multiRank` to the block lists; if
`π_ρ ∈ U_ρ` replace `U_ρ` by a basis containing `π_ρ` and use `f_{c(θ)u} - c(t) f_u ∈ M[t]`
(polynomial multiplication identity) to compare the fields generated by the Taylor coordinates. -/
theorem functional_multiRank {ι : Type*} [Fintype ι] (r : ι → ℕ) (hr : ∀ i, 0 < r i) (u : ι → M)
    (hli : ∀ ρ : ℕ, LinearIndependent (carlitzKr Fq M ρ) (fun i : {i : ι // r i = ρ} => u i.1))
    (N : ℕ) :
    AlgebraicIndependent (RatFunc M) (fun ia : ι × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ M (hasseT ia.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (r ia.1) (hr ia.1)).fSeries (u ia.1))) :
        LaurentSeries M)) := by
  classical
  let κ := {ρ : ℕ // ρ ∈ Finset.univ.image r}
  haveI : Fintype κ := inferInstanceAs (Fintype {ρ : ℕ // ρ ∈ Finset.univ.image r})
  haveI : DecidableEq κ := inferInstanceAs (DecidableEq {ρ : ℕ // ρ ∈ Finset.univ.image r})
  let blk : ι → κ := fun i => ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩
  have hρ : ∀ k : κ, 0 < k.1 := fun k => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp k.2
    rw [← hi]
    exact hr i
  choose π hπ using fun k : κ => exists_carlitz_rank_period (Fq := Fq) (K := M) k.1 (hρ k)
  have hblk : ∀ k : κ, LinearIndependent (carlitzKr Fq M k.1)
      (fun i : {i // blk i = k} => u i.1) := by
    intro k
    let e : {i // blk i = k} ≃ {i // r i = k.1} :=
      Equiv.subtypeEquivRight (fun i => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
    exact (hli k.1).comp e e.injective
  choose n w j hj hw hrelb using fun k : κ =>
    PhaseBExchange.functional_block (Fq := Fq) k.1 (hρ k) (π k) (hπ k)
      (fun i : {i // blk i = k} => u i.1) (hblk k)
  have hcase := case1_multiRank (Fq := Fq) (M := M) (fun k : κ => k.1) hρ
    (fun a b h => Subtype.ext h) n π hπ w hw N
  let g : ι → Σ k : κ, Fin (n k + 1) := fun i => ⟨blk i, j (blk i) ⟨i, rfl⟩⟩
  have hg : Function.Injective g := by
    have h1 := Function.Injective.sigma_map (β₁ := fun k : κ => {i // blk i = k})
      (β₂ := fun k : κ => Fin (n k + 1)) (f₁ := id) (f₂ := fun k => j k)
      Function.injective_id hj
    exact h1.comp (Equiv.sigmaFiberEquiv blk).symm.injective
  let gg : ι × Fin (N + 1) → (Σ k : κ, Fin (n k + 1)) × Fin (N + 1) := fun ia => (g ia.1, ia.2)
  have hgg : Function.Injective gg := hg.prodMap Function.injective_id
  let pt : ι → M := fun i =>
    (Fin.cons (π (blk i)) (w (blk i)) : Fin (n (blk i) + 1) → M) (j (blk i) ⟨i, rfl⟩)
  have hS : AlgebraicIndependent (RatFunc M) (fun ia : ι × Fin (N + 1) =>
      HahnSeries.ofPowerSeries ℤ M (hasseT ia.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (r ia.1) (hr ia.1)).fSeries (pt ia.1)))) :=
    hcase.comp gg hgg
  refine PhaseBExchange.algebraicIndependent_of_relations N
    (fun i => (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).fSeries (pt i))
    (fun i => (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).fSeries (u i)) hS ?_
  intro i hne
  have hne' : pt i ≠ u i := fun h => hne (by simp only [h])
  obtain ⟨D, A', qD, qS, hD, hA', hA0, hrl⟩ := hrelb (blk i) ⟨i, rfl⟩ hne'
  have hpt : ∀ (j' : ι) (k : κ) (h : blk j' = k),
      (Fin.cons (π k) (w k) : Fin (n k + 1) → M) (j k ⟨j', h⟩) = pt j' := by
    intro j' k h
    subst h
    rfl
  have hdata : ∀ (a b : ℕ) (hab : a = b) (ha : 0 < a) (hb : 0 < b),
      carlitzRankData (Fq := Fq) (K := M) a ha = carlitzRankData (Fq := Fq) (K := M) b hb := by
    intro a b hab ha hb
    subst hab
    rfl
  let A : ι → Polynomial M := fun j' => if h : blk j' = blk i then A' ⟨j', h⟩ else 0
  refine ⟨D, A, qD, qS, hD, by simpa [A] using hA', ?_, ?_⟩
  · intro j' hj' hne2
    by_cases h : blk j' = blk i
    · simp only [A, dif_pos h]
      refine hA0 ⟨j', h⟩ (fun hc => hj' (congrArg Subtype.val hc)) ?_
      rw [hpt j' (blk i) h]
      exact fun hc => hne2 (by simp only [hc])
    · simp only [A, dif_neg h]
  · have hsum : (∑ j', (A j' : PowerSeries M) *
        (carlitzRankData (Fq := Fq) (K := M) (r j') (hr j')).fSeries (u j')) =
        ∑ x : {x // blk x = blk i}, (A' x : PowerSeries M) *
          (carlitzRankData (Fq := Fq) (K := M) (blk i).1 (hρ (blk i))).fSeries (u x.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j' => blk j' = blk i)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j' => ¬ blk j' = blk i)
        (fun j' hj' => by
          rw [Finset.mem_filter] at hj'
          simp only [A, dif_neg hj'.2, Polynomial.coe_zero, zero_mul]), add_zero]
      rw [Finset.sum_subtype (Finset.univ.filter fun j' => blk j' = blk i)
        (p := fun j' => blk j' = blk i) (by simp)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [A, dif_pos x.2]
      rw [hdata (r x.1) (blk i).1 (congrArg Subtype.val x.2) (hr x.1) (hρ (blk i))]
    rw [hsum]
    exact hrl

/-- PB-F5 (`σ f` columns from `f`; `functional_of_general` for all ranks and an arbitrary index
type). `σ_{q_r} f = (t - θ) f + e_r(u)`, so the change of coordinates is triangular and
invertible over `M(t)`. Route: copy `algebraicIndependent_hasseT_linear` (private in
`Assembly.lean`) with `Fin n` replaced by `ι`, and `DrinfeldData.tel_series` for
`carlitzRankData` (`κ_1 = 1`, `r = 1`). -/
theorem functional_gcol_of_f {ι : Type*} [Fintype ι] (r : ι → ℕ) (hr : ∀ i, 0 < r i) (u : ι → M)
    (N : ℕ)
    (hgen : AlgebraicIndependent (RatFunc M) (fun ia : ι × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ M (hasseT ia.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (r ia.1) (hr ia.1)).fSeries (u ia.1))) :
        LaurentSeries M))) :
    AlgebraicIndependent (RatFunc M) (fun ia : ι × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ M (hasseT ia.2.1
        ((carlitzRankData (Fq := Fq) (K := M) (r ia.1) (hr ia.1)).Gcol (u ia.1)
          ⟨0, Nat.one_pos⟩)) : LaurentSeries M)) := by
  classical
  haveI : KinfAlg Fq M := CinfField.toKinfAlg (Fq := Fq) (K := M)
  refine pb_algebraicIndependent_hasseT_linear (theta Fq M)
    (fun i => (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).expVal (u i))
    (fun i => (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).fSeries (u i))
    (fun i => (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).Gcol (u i) ⟨0, Nat.one_pos⟩)
    (fun i => ?_) hgen
  have ht := (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).tel_series (u i)
  have hsum : ∑ j : Fin (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).r,
      PowerSeries.C ((carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).κ (j.1 + 1)) *
        (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).Gcol (u i) j =
      (carlitzRankData (Fq := Fq) (K := M) (r i) (hr i)).Gcol (u i) ⟨0, Nat.one_pos⟩ := by
    change ∑ j : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    simp [carlitzRankData]
  rw [hsum] at ht
  exact eq_add_of_sub_eq ht.symm

end Functional

/-- The numerical functional degree of all the retained entries: `d = ∑_i l_i`.
Proved from `functional_multiRank` and `functional_gcol_of_f` (restrict the rectangle
`a ≤ N` to `a < l_i`, `N = max l_i`). -/
theorem carlitzFunctionalDegree_sum {ι : Type*} [Fintype ι] (r : ι → ℕ) (hr : ∀ i, 0 < r i)
    (l : ι → ℕ) : CarlitzFunctionalDegree.{u} Fq r hr l (∑ i, l i) := by
  classical
  intro M _ _ _ u hli
  let N : ℕ := Finset.univ.sup l
  have hrect := functional_gcol_of_f (Fq := Fq) r hr u N
    (functional_multiRank (Fq := Fq) r hr u hli N)
  have hlN : ∀ i, l i < N + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := l) (Finset.mem_univ i))
  let g : (Σ i : ι, Fin (l i)) → ι × Fin (N + 1) :=
    fun j => (j.1, ⟨j.2.1, hlN j.1 |>.trans' j.2.2⟩)
  have hg : Function.Injective g := by
    intro j j' h
    rcases j with ⟨i, a⟩
    rcases j' with ⟨i', a'⟩
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : a = a' := Fin.ext (by simpa using congrArg Fin.val h2)
    rw [this]
  refine ⟨Finset.univ, ?_, ?_⟩
  · simp [Finset.card_univ, Fintype.card_sigma]
  · have := hrect.comp g hg
    exact this.comp (fun j : (Finset.univ : Finset (Σ i : ι, Fin (l i))) => j.1)
      Subtype.val_injective

/-! ### From functions to numbers: the second assertion of `thm:transfer` -/

/-- PB-T1 (`thm:transfer`, second assertion, setting (N), Carlitz modules of several ranks,
nonvanishing conditions = linear independence of the retained arguments over `k_ρ`).
`F` is a family of Carlitz modules `C^{(r_i)}`, `R` the set of retained indices, whose arguments
`ξ_i ∈ L` are linearly independent over `k_ρ` within each rank block. If the numerical
functional degree of the retained entries is at least `d` (`CarlitzFunctionalDegree`, at every
`M` and every `u ∈ M^R` with independent blocks), then for every `h ≤ dim S` there are `h + d`
observations algebraically independent over `k`.
Route: `theoremA_arithmetic_proof` / `Transfer/Main.lean` with `hD` replaced by the numerical
hypothesis: the determinants `D_b` of `§sec:transfer` are taken for the retained entries, and the
nonvanishing conditions `∑_{i ∈ R, r i = ρ} c_i U_i ≠ 0` (`c` a nonzero vector over the finite
extension `𝔽_Q(θ)`) are added to the list of elements that the prime `𝔮` must avoid
(`exists_graph_prime`, `x2c`), exactly as the `D_b`. Then `transferSystem_funIndep` is replaced by
the hypothesis at the point `u` given by `special`, whose entries `u_i` satisfy
`∑ c_i u_i ≠ 0`, so the block independence holds there. -/
theorem transfer_second_carlitz_arith {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (K := K) (r i) (hr i))
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    (R : Finset (Fin F.n)) (d : ℕ)
    (hR : ∀ ρ : ℕ, LinearIndependent (carlitzKr Fq (F.L 𝔭) ρ)
      (fun i : {i : R // r i.1 = ρ} => F.obs (arithEv c) 𝔭 ⟨i.1.1, Sum.inl ()⟩))
    (hnum : CarlitzFunctionalDegree.{u} Fq (fun i : R => r i.1) (fun i => hr i.1)
      (fun i : R => F.l i.1) d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  classical
  have hφF : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := K) (r i) (hr i) := fun i =>
    (hφ i).trans (carlitzRankData_eq_F _ _)
  haveI : IsAlgClosed K := (inferInstance : CinfField Fq K).algClosed
  refine theoremA2_arithmetic_proof F c 𝔭 h hh (fun j : LinIdx Fq K r R => linForm j)
    (finiteCoeffs_linForm hr) (fun j => algEntire_linForm j) (fun j hmem => ?_) d
    (numColHyp_linForm F r hr hφF R d hnum)
  apply linear_val_ne_zero F (arithEv c) 𝔭 r R hR j
  have hsh : (∑ i : {i : R // r i.1 = j.1}, MvPowerSeries.C (j.2.1 i : K) *
      (MvPowerSeries.C (arithEv c (F.φ i.1.1).Q0 DrinfeldData.inputCoeff i.1.1) +
        MvPowerSeries.X i.1.1)) = shiftSeries c (linForm j) := by
    rw [shiftSeries_linForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [arithEv, addConst_inputCoeff]
  rw [hsh, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

/-- PB-T2 (`thm:transfer`, second assertion, setting (F)). Same as PB-T1 with `C` algebraically
closed, `S = C⟦X⟧/𝔭`, `ξ_i = x_i`, base `C`. The numerical hypothesis ranges over `M : Type u`
(`C : Type u`), as in `Transfer/Relative.lean`. Route: as PB-T1 with
`theoremA_relative_proof` / `transfer_system_rel`. -/
theorem transfer_second_carlitz_rel {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭))
    (R : Finset (Fin F.n)) (d : ℕ)
    (hR : ∀ ρ : ℕ, LinearIndependent (carlitzKr Fq (F.L 𝔭) ρ)
      (fun i : {i : R // r i.1 = ρ} => F.obs relEv 𝔭 ⟨i.1.1, Sum.inl ()⟩))
    (hnum : CarlitzFunctionalDegree.{u} Fq (fun i : R => r i.1) (fun i => hr i.1)
      (fun i : R => F.l i.1) d) :
    ∃ s : Finset F.ObsIdx, s.card = h + d ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  classical
  refine theoremA2_relative_proof F 𝔭 h hh (fun j : LinIdx Fq C r R => linForm j)
    (finiteCoeffs_linForm hr) (fun j => algEntire_linForm j) (fun j hmem => ?_) d
    (numColHyp_linForm F r hr hφ R d hnum)
  apply linear_val_ne_zero F relEv 𝔭 r R hR j
  have hsh : (∑ i : {i : R // r i.1 = j.1}, MvPowerSeries.C (j.2.1 i : C) *
      (MvPowerSeries.C (relEv (F.φ i.1.1).Q0 DrinfeldData.inputCoeff i.1.1) +
        MvPowerSeries.X i.1.1)) = linForm j := by
    simp only [relEv, map_zero, zero_add]
    rfl
  rw [hsh, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

/-! ### Retained arguments and `Δ` -/

open Module in
/-- PB-R0 (one rank block of PB-R1): greedy retained set. Descending induction on the level `m`,
extending the retained set inside `{l_i ≥ m}` (`exists_linearIndepOn_extension`). -/
theorem exists_retained_block {E L ι : Type*} [Field E] [Field L] [Algebra E L] [Fintype ι]
    (ξ : ι → L) (ℓ : ι → ℕ) (J : ℕ) (hJ : ∀ i, ℓ i ≤ J) :
    ∃ R : Finset ι, LinearIndependent E (fun i : R => ξ i.1) ∧
      ∑ i ∈ R, ℓ i = ∑ j ∈ Finset.Icc 1 J,
        Module.finrank E (Submodule.span E {x : L | ∃ i, j ≤ ℓ i ∧ x = ξ i}) := by
  classical
  -- descending claim
  have claim : ∀ d : ℕ, d ≤ J → ∃ B : Set ι, (∀ i ∈ B, J + 1 - d ≤ ℓ i) ∧ LinearIndepOn E ξ B ∧
      ∀ j, J + 1 - d ≤ j → ξ '' {i | j ≤ ℓ i} ⊆ Submodule.span E (ξ '' {i ∈ B | j ≤ ℓ i}) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨∅, by simp, linearIndepOn_empty E ξ, fun j hj => ?_⟩
      have : {i | j ≤ ℓ i} = (∅ : Set ι) := by
        ext i; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have := hJ i; omega
      rw [this]; simp
    | succ d ih =>
      intro hd
      obtain ⟨B', hB'l, hB'i, hB'span⟩ := ih (by omega)
      obtain ⟨b, hbt, hB'b, hspan, hbi⟩ := exists_linearIndepOn_extension (K := E) (v := ξ)
        (s := B') (t := {i | J + 1 - (d + 1) ≤ ℓ i}) hB'i (by
          intro i hi; have := hB'l i hi; simp only [Set.mem_setOf_eq]; omega)
      refine ⟨b, fun i hi => hbt hi, hbi, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with hjm | hjm
      · subst hjm
        have : {i ∈ b | J + 1 - (d + 1) ≤ ℓ i} = b := by
          ext i; simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro hi; exact hbt hi
        rw [this]; exact hspan
      · refine (hB'span j (by omega)).trans (Submodule.span_mono (Set.image_mono ?_))
        intro i hi; exact ⟨hB'b hi.1, hi.2⟩
  obtain ⟨B, hBl, hBi, hBspan⟩ := claim J le_rfl
  have hB1 : J + 1 - J = 1 := by omega
  rw [hB1] at hBspan
  haveI : Fintype B := Fintype.ofFinite B
  refine ⟨B.toFinset, ?_, ?_⟩
  · exact hBi.linearIndependent.comp (fun i : B.toFinset => (⟨i.1, Set.mem_toFinset.mp i.2⟩ : B))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  · -- count
    have hspan_eq : ∀ j ∈ Finset.Icc 1 J, Module.finrank E
        (Submodule.span E {x : L | ∃ i, j ≤ ℓ i ∧ x = ξ i}) =
        (B.toFinset.filter (fun i => j ≤ ℓ i)).card := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hset : {x : L | ∃ i, j ≤ ℓ i ∧ x = ξ i} = ξ '' {i | j ≤ ℓ i} := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
      have hle : Submodule.span E (ξ '' {i ∈ B | j ≤ ℓ i}) ≤
          Submodule.span E (ξ '' {i | j ≤ ℓ i}) :=
        Submodule.span_mono (Set.image_mono (fun i hi => hi.2))
      have heq : Submodule.span E (ξ '' {i ∈ B | j ≤ ℓ i}) =
          Submodule.span E (ξ '' {i | j ≤ ℓ i}) :=
        le_antisymm hle (Submodule.span_le.mpr (hBspan j hj.1))
      rw [hset, ← heq]
      have hind : LinearIndependent E (fun i : {i ∈ B | j ≤ ℓ i} => ξ i.1) :=
        (hBi.linearIndependent).comp
          (fun i : {i ∈ B | j ≤ ℓ i} => (⟨i.1, i.2.1⟩ : B))
          (fun a b h => by apply Subtype.ext; simpa using congrArg Subtype.val h)
      haveI : Fintype {i ∈ B | j ≤ ℓ i} := Fintype.ofFinite _
      have hr : (Set.range (fun i : {i ∈ B | j ≤ ℓ i} => ξ i.1)) = ξ '' {i ∈ B | j ≤ ℓ i} := by
        ext x; simp
      rw [← hr, finrank_span_eq_card hind]
      rw [Fintype.card_subtype]
      congr 1
      ext i; simp
    rw [Finset.sum_congr rfl hspan_eq]
    have : ∀ i ∈ B.toFinset, ℓ i = ∑ j ∈ Finset.Icc 1 J, if j ≤ ℓ i then 1 else 0 := by
      intro i _
      rw [Finset.sum_boole]
      have : (Finset.filter (fun j => j ≤ ℓ i) (Finset.Icc 1 J)) = Finset.Icc 1 (ℓ i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        have := hJ i; omega
      rw [this]; simp
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]


/-- PB-R1 (end of the proof of `thm:main`(b)). Order each rank block by decreasing length and
retain an argument precisely when it enlarges the `k_ρ`-span of the preceding ones. Then the
retained arguments are linearly independent over `k_ρ` within each block and the sum of the
retained lengths is `Δ`. Route: for one block, at each threshold `j` the retained arguments with
`l_i ≥ j` are a basis of `Span{ξ_i : l_i ≥ j}` (induction on the threshold or on the greedy
list), so `∑_{retained} l_i = ∑_{j ≥ 1} dim Span{ξ_i : l_i ≥ j}` (`Finset.sum_comm` over
`l_i = ∑_{1 ≤ j ≤ l_i} 1`); sum over blocks, noting that levels `j > max_block l` contribute
`0`. -/
theorem exists_retained_carlitz {L : Type*} [Field L] [Algebra (RatFunc Fq) L] {n : ℕ}
    (r l : Fin n → ℕ) (ξ : Fin n → L) :
    ∃ R : Finset (Fin n),
      (∀ ρ : ℕ, LinearIndependent (carlitzKr Fq L ρ)
        (fun i : {i : R // r i.1 = ρ} => ξ i.1.1)) ∧
      ∑ i ∈ R, l i = carlitzDelta (Fq := Fq) r l ξ := by
  classical
  let J := Finset.univ.sup l
  have hJ : ∀ i, l i ≤ J := fun i => Finset.le_sup (Finset.mem_univ i)
  have hblock : ∀ ρ : ℕ, ∃ Rρ : Finset {i : Fin n // r i = ρ},
      LinearIndependent (carlitzKr Fq L ρ) (fun i : Rρ => ξ i.1.1) ∧
      ∑ i ∈ Rρ, l i.1 = ∑ j ∈ Finset.Icc 1 J, Module.finrank (carlitzKr Fq L ρ)
        (Submodule.span (carlitzKr Fq L ρ)
          {x : L | ∃ i : {i : Fin n // r i = ρ}, j ≤ l i.1 ∧ x = ξ i.1}) :=
    fun ρ => exists_retained_block (E := carlitzKr Fq L ρ) (fun i : {i : Fin n // r i = ρ} => ξ i.1)
      (fun i => l i.1) J (fun i => hJ i.1)
  choose Rρ hRli hRsum using hblock
  let R : Finset (Fin n) :=
    Finset.univ.filter (fun i => (⟨i, rfl⟩ : {i' : Fin n // r i' = r i}) ∈ Rρ (r i))
  have key : ∀ i : Fin n, i ∈ R → ∀ (ρ : ℕ) (h : r i = ρ), (⟨i, h⟩ : {i' : Fin n // r i' = ρ}) ∈ Rρ ρ := by
    intro i hi ρ h
    subst h
    simpa [R] using hi
  have key' : ∀ (ρ : ℕ) (x : {i' : Fin n // r i' = ρ}), x ∈ Rρ ρ → x.1 ∈ R := by
    rintro ρ ⟨i, h⟩ hx
    subst h
    simpa [R] using hx
  refine ⟨R, fun ρ => ?_, ?_⟩
  · refine (hRli ρ).comp (fun i : {i : R // r i.1 = ρ} =>
      (⟨⟨i.1.1, i.2⟩, key i.1.1 i.1.2 ρ i.2⟩ : Rρ ρ)) ?_
    intro a b h
    apply Subtype.ext; apply Subtype.ext
    simpa using congrArg (fun x : Rρ ρ => x.1.1) h
  · have hfib : ∑ i ∈ R, l i = ∑ ρ ∈ Finset.univ.image r, ∑ i ∈ R with r i = ρ, l i :=
      (Finset.sum_fiberwise_of_maps_to (s := R) (t := Finset.univ.image r) (g := r) (f := l)
        (fun i _ => Finset.mem_image_of_mem r (Finset.mem_univ i))).symm
    rw [hfib, carlitzDelta]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hbij : ∑ i ∈ R with r i = ρ, l i = ∑ i ∈ Rρ ρ, l i.1 := by
      symm
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨key' ρ x hx, x.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro i hi
        obtain ⟨hiR, hir⟩ := Finset.mem_filter.mp hi
        exact ⟨⟨i, hir⟩, key i hiR ρ hir, rfl⟩
      · intro x _; rfl
    rw [hbij, hRsum ρ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hset : {x : L | ∃ i : {i : Fin n // r i = ρ}, j ≤ l i.1 ∧ x = ξ i.1} =
        {x : L | ∃ i, r i = ρ ∧ j ≤ l i ∧ x = ξ i} := by
      ext x; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, i.2, hi, rfl⟩
      · rintro ⟨i, hir, hi, rfl⟩; exact ⟨⟨i, hir⟩, hi, rfl⟩
    rw [hset]

/-! ### Assembly of `thm:main`(b) -/

/-- `thm:main`(b), setting (N), from PB-T1, PB-R1 and `carlitzFunctionalDegree_sum`. -/
theorem mainB_carlitz_arith_proof {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (K := K) (r i) (hr i))
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx,
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => F.obs (arithEv c) 𝔭 j.1) := by
  classical
  obtain ⟨R, hRli, hRsum⟩ := exists_retained_carlitz (Fq := Fq) (L := F.L 𝔭) r F.l
    (fun i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩)
  have hnum := carlitzFunctionalDegree_sum.{u} (Fq := Fq) (ι := R) (fun i => r i.1)
    (fun i => hr i.1) (fun i => F.l i.1)
  obtain ⟨s, hs, hind⟩ := transfer_second_carlitz_arith (Fq := Fq) F r hr hφ c 𝔭 h hh R _ hRli hnum
  refine ⟨s, ?_, hind⟩
  rw [hs, ← hRsum, Finset.sum_coe_sort R F.l]

/-- `thm:main`(b), setting (F), from PB-T2, PB-R1 and `carlitzFunctionalDegree_sum`. -/
theorem mainB_carlitz_rel_proof {C : Type u} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset F.ObsIdx,
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent C (fun j : s => F.obs relEv 𝔭 j.1) := by
  classical
  obtain ⟨R, hRli, hRsum⟩ := exists_retained_carlitz (Fq := Fq) (L := F.L 𝔭) r F.l
    (fun i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩)
  have hnum := carlitzFunctionalDegree_sum.{u} (Fq := Fq) (ι := R) (fun i => r i.1)
    (fun i => hr i.1) (fun i => F.l i.1)
  obtain ⟨s, hs, hind⟩ := transfer_second_carlitz_rel (Fq := Fq) F r hr hφ 𝔭 h hh R _ hRli hnum
  refine ⟨s, ?_, hind⟩
  rw [hs, ← hRsum, Finset.sum_coe_sort R F.l]


/-! ### `cor:carlitz` from `thm:main`(b) and Lemma `tri` -/

/-- D10-3 helper: `Algebra.IsAlgebraic` for a subalgebra generated by algebraic elements. -/
private lemma isAlgebraic_adjoin_of_forall_gen {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    (s : Set S) (hs : ∀ x ∈ s, IsAlgebraic R x) :
    Algebra.IsAlgebraic R (Algebra.adjoin R s) := by
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  have hmem : ∀ x ∈ Algebra.adjoin R s, IsAlgebraic R x := by
    intro x hx
    refine Algebra.adjoin_induction hs ?_ ?_ ?_ hx
    · intro r; exact isAlgebraic_algebraMap r
    · intro a b _ _ ha hb; exact ha.add hb
    · intro a b _ _ ha hb; exact ha.mul hb
  obtain ⟨p, hp_ne, hp_eval⟩ := hmem w hw
  refine ⟨p, hp_ne, Subtype.ext ?_⟩
  rw [Polynomial.aeval_def] at hp_eval ⊢
  have hhom : (Algebra.adjoin R s).val.toRingHom
      (Polynomial.eval₂ (algebraMap R (Algebra.adjoin R s)) ⟨w, hw⟩ p) =
      Polynomial.eval₂ (algebraMap R S) w p := by
    rw [Polynomial.hom_eval₂]; rfl
  exact hhom.trans hp_eval


/-- PB-X1 (D10-3 generalized to an arbitrary base field `Bf` and ambient field `L`). Exchange: if every element of a family `y` is algebraic over the `k`-algebra generated
by a family `z`, and `d` elements of `y` are algebraically independent over `k`, then `d` elements
of `z` are algebraically independent over `k`. -/
theorem exists_algebraicIndependent_of_mem_adjoin {Bf : Type uB} {L : Type uL} [Field Bf] [Field L]
    [Algebra Bf L] {ι : Type uι} {κ : Type uκ} (y : ι → L) (z : κ → L)
    (hyz : ∀ i, IsAlgebraic (Algebra.adjoin (Bf) (Set.range z)) (y i)) (d : ℕ)
    (hy : ∃ s : Finset ι, s.card = d ∧ AlgebraicIndependent (Bf) (fun j : s => y j.1)) :
    ∃ s : Finset κ, s.card = d ∧ AlgebraicIndependent (Bf) (fun j : s => z j.1) := by
  classical
  obtain ⟨sy, hsy_card, hsy_ind⟩ := hy
  let Az : Subalgebra (Bf) L := Algebra.adjoin (Bf) (Set.range z)
  let A : Subalgebra Az L := Algebra.adjoin Az (y '' (sy : Set ι))
  haveI : FaithfulSMul (Bf) Az :=
    (faithfulSMul_iff_algebraMap_injective (Bf) Az).mpr fun a b h =>
      (algebraMap (Bf) L).injective (congr_arg Subtype.val h)
  haveI : FaithfulSMul Az L :=
    (faithfulSMul_iff_algebraMap_injective Az L).mpr Subtype.val_injective
  haveI : Algebra.IsAlgebraic Az A :=
    isAlgebraic_adjoin_of_forall_gen (y '' (sy : Set ι)) (by rintro _ ⟨i, _, rfl⟩; exact hyz i)
  -- Pick a transcendence basis `B ⊆ Set.range z` of `Az` over `k`.
  let zSet : Set Az := Set.range fun c : κ => (⟨z c, Algebra.subset_adjoin (Set.mem_range_self c)⟩ : Az)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin (Bf) zSet) Az := by
    have heq : Algebra.adjoin (Bf) zSet = ⊤ := by
      rw [eq_top_iff]
      intro ⟨w, hw⟩ _
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨c, rfl⟩; exact Algebra.subset_adjoin ⟨c, rfl⟩
      · intro r; exact Subalgebra.algebraMap_mem _ r
      · intro a b _ _ ha hb; exact Subalgebra.add_mem _ ha hb
      · intro a b _ _ ha hb; exact Subalgebra.mul_mem _ ha hb
    refine ⟨fun x => ?_⟩
    have hx : x ∈ Algebra.adjoin (Bf) zSet := by rw [heq]; trivial
    exact ⟨Polynomial.X - Polynomial.C ⟨x, hx⟩, Polynomial.X_sub_C_ne_zero _, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self x⟩
  obtain ⟨B, hB_sub, hB_tb⟩ := exists_isTranscendenceBasis_subset (R := Bf) (A := Az) zSet
  -- Compare cardinalities: `d ≤ trdeg_k A = trdeg_k Az = #B`.
  have hB_ind_K : AlgebraicIndependent (Bf) (fun b : B => b.1.1) :=
    hB_tb.1.map' (f := Az.val) Subtype.val_injective
  have hcard_ge : (d : Cardinal) ≤ Cardinal.mk B := by
    have htr_ge : (d : Cardinal) ≤ Algebra.trdeg (Bf) A := by
      let yA : sy → A := fun j => ⟨y j.1, Algebra.subset_adjoin ⟨j.1, j.2, rfl⟩⟩
      have hyA_ind : AlgebraicIndependent (Bf) yA :=
        hsy_ind.of_comp (A.val.restrictScalars (Bf))
      have h := hyA_ind.lift_cardinalMk_le_trdeg
      rw [Cardinal.mk_fintype, Fintype.card_coe, hsy_card, Cardinal.lift_natCast] at h
      have h' : Cardinal.lift.{uι, uL} (d : Cardinal.{uL}) ≤
          Cardinal.lift.{uι, uL} (Algebra.trdeg (Bf) A) := by
        simpa [Cardinal.lift_natCast] using h
      exact Cardinal.lift_le.mp h'
    have htr_eq : Algebra.trdeg (Bf) A = Algebra.trdeg (Bf) Az := by
      haveI : FaithfulSMul Az A :=
        (faithfulSMul_iff_algebraMap_injective Az A).mpr fun a b h =>
          Subtype.ext (congr_arg (fun x : A => x.1) h)
      have hadd := trdeg_add_eq (Bf) (S := Az) (A := A)
      rw [trdeg_eq_zero (R := Az) (A := A), add_zero] at hadd
      exact hadd.symm
    have htr_Az : Algebra.trdeg (Bf) Az = Cardinal.mk B :=
      hB_tb.cardinalMk_eq_trdeg.symm
    rw [← htr_Az, ← htr_eq]
    exact htr_ge
  -- Extract a `Finset κ` of cardinality `d` mapping injectively into `B`.
  have hmk_le : Cardinal.lift.{uL, 0} (Cardinal.mk (Fin d)) ≤
      Cardinal.lift.{0, uL} (Cardinal.mk B) := by
    rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
    simpa [Cardinal.lift_natCast] using Cardinal.lift_le.{0, uL}.mpr hcard_ge
  obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hmk_le
  have hchoose : ∀ j : Fin d, ∃ c : κ,
      (⟨z c, Algebra.subset_adjoin (Set.mem_range_self c)⟩ : Az) = (g j).1 :=
    fun j => hB_sub (g j).2
  choose f hf using hchoose
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    apply g.injective; apply Subtype.ext
    rw [← hf j₁, ← hf j₂, heq]
  have hzf_ind : AlgebraicIndependent (Bf) (fun j : Fin d => z (f j)) := by
    have h1 : AlgebraicIndependent (Bf) (fun j : Fin d => (g j).1.1) :=
      hB_ind_K.comp g g.injective
    convert h1 using 1
    funext j
    exact congr_arg Subtype.val (hf j)
  let sk : Finset κ := Finset.univ.image f
  have hsk_card : sk.card = d := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨sk, hsk_card, ?_⟩
  let fEquiv : Fin d ≃ sk :=
    Equiv.ofBijective (fun j => ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
      ⟨fun j₁ j₂ h => hf_inj (congr_arg Subtype.val h),
       fun ⟨c, hc⟩ => by
         obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
         exact ⟨j, rfl⟩⟩
  exact hzf_ind.comp fEquiv.symm fEquiv.symm.injective |> fun h => by
    convert h using 1
    funext ⟨c, hc⟩
    have := fEquiv.apply_symm_apply ⟨c, hc⟩
    exact congr_arg (fun x : sk => z x.1) this.symm


private lemma isAlgebraic_of_mem_adjoin' {Bf L : Type*} [Field Bf] [Field L] [Algebra Bf L]
    (S : Set L) {x : L} (hx : x ∈ Algebra.adjoin Bf S) :
    IsAlgebraic (Algebra.adjoin Bf S) x := by
  have h := isAlgebraic_algebraMap (R := Algebra.adjoin Bf S) (A := L) (⟨x, hx⟩ : Algebra.adjoin Bf S)
  simpa using h

private lemma mem_adjoin_tower {k C L : Type*} [CommSemiring k] [CommSemiring C] [Semiring L]
    [Algebra k C] [Algebra C L] [Algebra k L] [IsScalarTower k C L] {S : Set L} {x : L}
    (hx : x ∈ Algebra.adjoin k S) : x ∈ Algebra.adjoin C S := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro y hy; exact Algebra.subset_adjoin hy
  · intro r
    rw [IsScalarTower.algebraMap_apply k C L]
    exact Subalgebra.algebraMap_mem _ _
  · intro a b _ _ ha hb; exact Subalgebra.add_mem _ ha hb
  · intro a b _ _ ha hb; exact Subalgebra.mul_mem _ ha hb

/-- PB-L1 (Lemma `tri`, rank one, `C^{(r_i)}`, at the generic point of the family, setting (N)).
`e_{r_i}(ξ_i)` and the `γ_{1,a}(ξ_i)` (`a < l_i`) lie in the `k`-algebra generated by `ξ_i` and
the `e_{r_i}^{[b]}(ξ_i)` (`b < l_i`). Route: `tri_carlitz_rank_core` gives, for each `a ≥ 1`, a
polynomial `P_a` over `k` with `e_r^{[a]}(u) = γ_a(u) + P_a(γ_c(u), e_r^{[b]}(u), u, e_r(u))`
for all `u ∈ K`; since every term is an entire series in `u` with coefficients in `k`
(`carlitzRankHyperExp`, `colCoeff`, via the bridge `addConst (q^r) (carlitzRankHyperCoeff K r a) u
= carlitzRankHyperExp r a u`, a reindexing of the `tsum`), the identity theorem for entire series
(compare the lowest coefficient on a small disc) gives the same identity in `k⟦Z⟧`. The
expansion homomorphism at `c` followed by `Z ↦ x` (`exists_expansion_hom`) sends each additive
series `f` to `addConst f c + addX f`, i.e. to `addVal`, and is a ring homomorphism, so the
identity holds for the `addVal`s in `L`. Induct on `a` as in `tri_carlitz_rank` (with
`e_r = e_r^{[0]}`, `carlitzRankHyperExp_zero_eq_expVal`, and `γ_0 = e_r - ξ`). -/
theorem tri_family_mem_arith {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (K := K) (r i) (hr i))
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime] (i : Fin F.n) :
    F.obs (arithEv c) 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩ ∈
        Algebra.adjoin (RatFunc Fq) (insert (F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩)
          (Set.range fun b : Fin (F.l i) => F.hyperObs r (arithEv c) 𝔭 i b.1)) ∧
      ∀ (a : Fin (F.l i)) (j : Fin (F.φ i).r),
        F.obs (arithEv c) 𝔭 ⟨i, Sum.inr (Sum.inr (a, j))⟩ ∈
          Algebra.adjoin (RatFunc Fq) (insert (F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩)
            (Set.range fun b : Fin (F.l i) => F.hyperObs r (arithEv c) 𝔭 i b.1)) := by
  classical
  have hr1 : (F.φ i).r = 1 := by rw [hφ i]; rfl
  refine tri_mem_of_formal F (arithEv c) 𝔭 r i (by rw [hφ i]; rfl)
    (fun a => (carlitzRankData (Fq := Fq) (K := K) (r i) (hr i)).colCoeff a 0) (fun a j => ?_) ?_
    (tri_formal_arith (r i) (hr i) (c i))
  · have hj : j.1 = 0 := by have := j.2; omega
    rw [hj, hφ i]
  · rw [hφ i, carlitzRankData_eq_F]
    exact expCoeffF_eq_hyperCoeff_zero (r i) (hr i)

/-- PB-L2 (Lemma `tri` at the generic point, setting (F)). Same as PB-L1 with `relEv`, over an
arbitrary field `C ⊇ k` (no norm). The polynomials `P_a` are those of `tri_carlitz_rank_core` for
`K = Cinf Fq` (they have coefficients in `k`, independent of the field); then the formal identity
in `k⟦Z⟧` is substituted at `Z ↦ x_i` (`MvPowerSeries.subst`, a ring homomorphism, additive
series go to `addX`). -/
theorem tri_family_mem_rel {C : Type u} [Field C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] (i : Fin F.n) :
    F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩ ∈
        Algebra.adjoin (RatFunc Fq) (insert (F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩)
          (Set.range fun b : Fin (F.l i) => F.hyperObs r relEv 𝔭 i b.1)) ∧
      ∀ (a : Fin (F.l i)) (j : Fin (F.φ i).r),
        F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inr (a, j))⟩ ∈
          Algebra.adjoin (RatFunc Fq) (insert (F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩)
            (Set.range fun b : Fin (F.l i) => F.hyperObs r relEv 𝔭 i b.1)) := by
  classical
  have hr1 : (F.φ i).r = 1 := by rw [hφ i]; rfl
  refine tri_mem_of_formal F relEv 𝔭 r i (by rw [hφ i]; rfl)
    (fun a => (carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i)).colCoeff a 0) (fun a j => ?_) ?_
    (tri_formal_rel (r i) (hr i))
  · have hj : j.1 = 0 := by have := j.2; omega
    rw [hj, hφ i]
  · rw [hφ i]
    exact expCoeffF_eq_hyperCoeff_zero (r i) (hr i)

/-- `cor:carlitz`, setting (N), from `thm:main`(b), PB-L1 and PB-X1. -/
theorem carlitz_schanuel_arith_proof {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K]
    (F : Family Fq K) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankData (Fq := Fq) (K := K) (r i) (hr i))
    (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))),
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr ⟨i, a⟩ => F.hyperObs r (arithEv c) 𝔭 i a.1) := by
  classical
  obtain ⟨s, hs, hind⟩ := mainB_carlitz_arith_proof (Fq := Fq) F r hr hφ c 𝔭 h hh
  let Z : (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))) → F.L 𝔭 := fun x => match x with
    | Sum.inl i => F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩
    | Sum.inr ⟨i, a⟩ => F.hyperObs r (arithEv c) 𝔭 i a.1
  have hyz : ∀ j : F.ObsIdx, IsAlgebraic (Algebra.adjoin (RatFunc Fq) (Set.range Z))
      (F.obs (arithEv c) 𝔭 j) := by
    rintro ⟨i, x⟩
    have hsub : Algebra.adjoin (RatFunc Fq) (insert (F.obs (arithEv c) 𝔭 ⟨i, Sum.inl ()⟩)
        (Set.range fun b : Fin (F.l i) => F.hyperObs r (arithEv c) 𝔭 i b.1)) ≤
        Algebra.adjoin (RatFunc Fq) (Set.range Z) := by
      apply Algebra.adjoin_mono
      rintro y (rfl | ⟨b, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨i, b⟩, rfl⟩
    obtain ⟨he, hγ⟩ := tri_family_mem_arith (Fq := Fq) F r hr hφ c 𝔭 i
    rcases x with x | x | ⟨a, j⟩
    · exact isAlgebraic_of_mem_adjoin' _ (Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩)
    · exact isAlgebraic_of_mem_adjoin' _ (hsub he)
    · exact isAlgebraic_of_mem_adjoin' _ (hsub (hγ a j))
  obtain ⟨sZ, hsZ, hZ⟩ := exists_algebraicIndependent_of_mem_adjoin (Bf := RatFunc Fq)
    (fun j => F.obs (arithEv c) 𝔭 j) Z hyz _ ⟨s, hs, hind⟩
  exact ⟨sZ, hsZ, hZ⟩

/-- `cor:carlitz`, setting (F), from `thm:main`(b), PB-L2 and PB-X1. -/
theorem carlitz_schanuel_rel_proof {C : Type u} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (F : Family Fq C) (r : Fin F.n → ℕ) (hr : ∀ i, 0 < r i)
    (hφ : ∀ i, F.φ i = carlitzRankDataF (Fq := Fq) (C := C) (r i) (hr i))
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))),
      s.card = h + carlitzDelta (Fq := Fq) r F.l (fun i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩) ∧
      AlgebraicIndependent C (fun j : s => match j.1 with
        | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
        | Sum.inr ⟨i, a⟩ => F.hyperObs r relEv 𝔭 i a.1) := by
  classical
  obtain ⟨s, hs, hind⟩ := mainB_carlitz_rel_proof (Fq := Fq) F r hr hφ 𝔭 h hh
  let Z : (Fin F.n ⊕ (Σ i : Fin F.n, Fin (F.l i))) → F.L 𝔭 := fun x => match x with
    | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
    | Sum.inr ⟨i, a⟩ => F.hyperObs r relEv 𝔭 i a.1
  have hyz : ∀ j : F.ObsIdx, IsAlgebraic (Algebra.adjoin C (Set.range Z)) (F.obs relEv 𝔭 j) := by
    rintro ⟨i, x⟩
    have hsub : Algebra.adjoin (RatFunc Fq) (insert (F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩)
        (Set.range fun b : Fin (F.l i) => F.hyperObs r relEv 𝔭 i b.1)) ≤
        Algebra.adjoin (RatFunc Fq) (Set.range Z) := by
      apply Algebra.adjoin_mono
      rintro y (rfl | ⟨b, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨i, b⟩, rfl⟩
    obtain ⟨he, hγ⟩ := tri_family_mem_rel (Fq := Fq) F r hr hφ 𝔭 i
    rcases x with x | x | ⟨a, j⟩
    · exact isAlgebraic_of_mem_adjoin' _ (Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩)
    · exact isAlgebraic_of_mem_adjoin' _ (mem_adjoin_tower (k := RatFunc Fq) (hsub he))
    · exact isAlgebraic_of_mem_adjoin' _ (mem_adjoin_tower (k := RatFunc Fq) (hsub (hγ a j)))
  obtain ⟨sZ, hsZ, hZ⟩ := exists_algebraicIndependent_of_mem_adjoin (Bf := C)
    (fun j => F.obs relEv 𝔭 j) Z hyz _ ⟨s, hs, hind⟩
  exact ⟨sZ, hsZ, hZ⟩

end DenisAxSchanuel
