module

public import UnifiedDrinfeldSchanuel.Denis.TriRankOne
public import UnifiedDrinfeldSchanuel.Denis.Torsor
public import UnifiedDrinfeldSchanuel.Foundations.Setup
public import UnifiedDrinfeldSchanuel.Transfer.Main

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Assembly of Denis's conjecture (tasks T10, D10-1..D10-4)

Preprint `body.tex`, proofs of `thm:main`(b) and Corollary `cor:denis`, specialized to
`S = C_∞` (`𝔭` the maximal ideal, `h = 0`) and the Carlitz module.
-/

namespace DenisAxSchanuel

open MvPolynomial
open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

omit [Field Fq] [Fintype Fq] [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] in
/-- T10 helper: `hasseT a ((X - C θ) * f + C c)` for `a = 0` and `a = k + 1`. -/
private lemma hasseT_linear_mul_add_C {L : Type*} [CommRing L] (θ c : L) (f : PowerSeries L) :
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
noncomputable def triangularVal {F : Type*} [CommRing F] {n N : ℕ}
    (tθ : F) (c : Fin n → F) (ia : Fin n × Fin (N + 1)) :
    MvPolynomial (Fin n × Fin (N + 1)) F :=
  match ia.2 with
  | ⟨0, _⟩ => MvPolynomial.C tθ * MvPolynomial.X ia + MvPolynomial.C (c ia.1)
  | ⟨k + 1, hk⟩ => MvPolynomial.C tθ * MvPolynomial.X ia +
      MvPolynomial.X (ia.1, (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (N + 1)))

private lemma triangularVal_zero {F : Type*} [CommRing F] {n N : ℕ}
    (tθ : F) (c : Fin n → F) (i : Fin n) (h : 0 < N + 1) :
    triangularVal tθ c (i, ⟨0, h⟩) =
      MvPolynomial.C tθ * MvPolynomial.X (i, ⟨0, h⟩) + MvPolynomial.C (c i) := rfl

private lemma triangularVal_succ {F : Type*} [CommRing F] {n N : ℕ}
    (tθ : F) (c : Fin n → F) (i : Fin n) (k : ℕ) (h : k + 1 < N + 1) :
    triangularVal tθ c (i, ⟨k + 1, h⟩) =
      MvPolynomial.C tθ * MvPolynomial.X (i, ⟨k + 1, h⟩) +
        MvPolynomial.X (i, ⟨k, Nat.lt_of_succ_lt h⟩) := rfl

/-- T10 helper: inverse generator image for `triangularVal`. -/
private noncomputable def triangularInvAux {F : Type*} [Field F] {n N : ℕ}
    (tθ : F) (c : Fin n → F) (i : Fin n) : ∀ (a : ℕ), a < N + 1 →
      MvPolynomial (Fin n × Fin (N + 1)) F
  | 0, ha => MvPolynomial.C tθ⁻¹ *
      (MvPolynomial.X (i, (⟨0, ha⟩ : Fin (N + 1))) - MvPolynomial.C (c i))
  | k + 1, ha => MvPolynomial.C tθ⁻¹ *
      (MvPolynomial.X (i, (⟨k + 1, ha⟩ : Fin (N + 1))) -
        triangularInvAux tθ c i k (Nat.lt_of_succ_lt ha))

private lemma triangularInvAux_zero {F : Type*} [Field F] {n N : ℕ}
    (tθ : F) (c : Fin n → F) (i : Fin n) (ha : 0 < N + 1) :
    triangularInvAux tθ c i 0 ha =
      MvPolynomial.C tθ⁻¹ * (MvPolynomial.X (i, (⟨0, ha⟩ : Fin (N + 1))) - MvPolynomial.C (c i)) := rfl

private lemma triangularInvAux_succ {F : Type*} [Field F] {n N : ℕ}
    (tθ : F) (c : Fin n → F) (i : Fin n) (k : ℕ) (ha : k + 1 < N + 1) :
    triangularInvAux tθ c i (k + 1) ha =
      MvPolynomial.C tθ⁻¹ * (MvPolynomial.X (i, (⟨k + 1, ha⟩ : Fin (N + 1))) -
        triangularInvAux tθ c i k (Nat.lt_of_succ_lt ha)) := rfl

/-- T10 helper: `triangularVal` induces an injective `F`-algebra endomorphism when `tθ ≠ 0`. -/
private lemma triangular_aeval_injective {F : Type*} [Field F] {n N : ℕ}
    (tθ : F) (htθ : tθ ≠ 0) (c : Fin n → F) :
    Function.Injective (MvPolynomial.aeval (R := F) (triangularVal (N := N) tθ c)) := by
  let σ := Fin n × Fin (N + 1)
  let Φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := MvPolynomial.aeval (triangularVal tθ c)
  let Ψval : σ → MvPolynomial σ F := fun ia => triangularInvAux tθ c ia.1 ia.2.1 ia.2.2
  let Ψ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := MvPolynomial.aeval Ψval
  have hΨ_Φ : Ψ.comp Φ = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, ⟨a, ha⟩⟩
    rw [AlgHom.comp_apply, AlgHom.id_apply,
      show Φ (MvPolynomial.X (i, ⟨a, ha⟩)) = triangularVal tθ c (i, ⟨a, ha⟩) from
        MvPolynomial.aeval_X _ _]
    have hΨX : ∀ ia : σ, Ψ (MvPolynomial.X ia) = Ψval ia := fun ia => MvPolynomial.aeval_X Ψval ia
    have hΨC : ∀ r : F, Ψ (MvPolynomial.C r) = MvPolynomial.C r :=
      fun r => MvPolynomial.aeval_C Ψval r
    cases a with
    | zero =>
      rw [triangularVal_zero, map_add, map_mul, hΨC, hΨC, hΨX,
        show Ψval (i, ⟨0, ha⟩) = triangularInvAux tθ c i 0 ha from rfl,
        triangularInvAux_zero,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ htθ, map_one, one_mul, sub_add_cancel]
    | succ k =>
      rw [triangularVal_succ, map_add, map_mul, hΨC, hΨX, hΨX,
        show Ψval (i, ⟨k + 1, ha⟩) = triangularInvAux tθ c i (k + 1) ha from rfl,
        show Ψval (i, ⟨k, Nat.lt_of_succ_lt ha⟩) =
          triangularInvAux tθ c i k (Nat.lt_of_succ_lt ha) from rfl,
        triangularInvAux_succ,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ htθ, map_one, one_mul, sub_add_cancel]
  exact Function.HasLeftInverse.injective ⟨Ψ, fun P => DFunLike.congr_fun hΨ_Φ P⟩

/-- T10 helper: algebraic independence is preserved when replacing `f i` by
`g i = (X - C θ) * f i + C (c i)` under all Hasse operators `hasseT a`, `a ≤ N`. -/
private lemma algebraicIndependent_hasseT_linear {L : Type*} [Field L] {n N : ℕ}
    (θ : L) (c₀ : Fin n → L) (f g : Fin n → PowerSeries L)
    (htel : ∀ i, g i = (PowerSeries.X - PowerSeries.C θ) * f i + PowerSeries.C (c₀ i))
    (hgen : AlgebraicIndependent (RatFunc L) (fun ia : Fin n × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ L (hasseT ia.2.1 (f ia.1)) : LaurentSeries L))) :
    AlgebraicIndependent (RatFunc L) (fun ia : Fin n × Fin (N + 1) =>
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
  let c : Fin n → RatFunc L := fun i => RatFunc.C (c₀ i)
  have hΦ_inj : Function.Injective (MvPolynomial.aeval (R := RatFunc L) (triangularVal (N := N) tθ c)) :=
    triangular_aeval_injective tθ htθ_ne c
  have hcomp :
      MvPolynomial.aeval (R := RatFunc L)
        (fun ia : Fin n × Fin (N + 1) => (HahnSeries.ofPowerSeries ℤ L
          (hasseT ia.2.1 (g ia.1)) : LaurentSeries L)) =
      (MvPolynomial.aeval (R := RatFunc L)
        (fun ia : Fin n × Fin (N + 1) => (HahnSeries.ofPowerSeries ℤ L
          (hasseT ia.2.1 (f ia.1)) : LaurentSeries L))).comp
        (MvPolynomial.aeval (R := RatFunc L) (triangularVal (N := N) tθ c)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, ⟨a, ha⟩⟩
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, htel i]
    have ⟨h0, hsucc⟩ := hasseT_linear_mul_add_C θ (c₀ i) (f i)
    have hc_eq : algebraMap (RatFunc L) (LaurentSeries L) (c i) =
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.C (c₀ i)) := by
      have hp : c i = algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (c₀ i)) := rfl
      rw [hp, ← IsScalarTower.algebraMap_apply (Polynomial L) (RatFunc L) (LaurentSeries L)]
      change HahnSeries.ofPowerSeries ℤ L ((Polynomial.C (c₀ i) : Polynomial L) : PowerSeries L) = _
      simp [Polynomial.coe_C]
    cases a with
    | zero =>
      rw [triangularVal_zero, h0]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        htθ_laurent, hc_eq]
    | succ k =>
      rw [triangularVal_succ, hsucc k]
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

/-- T10. From `𝒟^{[a]} f_{u_i}` to `𝒟^{[a]} σ f_{u_i}`: `σ f = (t - θ) f + e(u)` makes the change
triangular and invertible over `K(t)`; this proves `functional_algebraicIndependent`.
(Stated as the implication; the frozen D8 statement follows with T9.) -/
theorem functional_of_general {n N : ℕ} (u : Fin n → K)
    (hgen : AlgebraicIndependent (RatFunc K) (fun ia : Fin n × Fin (N + 1) =>
      (HahnSeries.ofPowerSeries ℤ K
        (hasseT ia.2.1 ((carlitzData (Fq := Fq) (K := K)).fSeries (u ia.1))) : LaurentSeries K))) :
    AlgebraicIndependent (RatFunc K)
      (fun ia : Fin n × Fin (N + 1) => (HahnSeries.ofPowerSeries ℤ K
        (hasseT ia.2.1 ((carlitzData (Fq := Fq) (K := K)).Gcol (u ia.1) ⟨0, Nat.one_pos⟩)) :
          LaurentSeries K)) := by
  haveI : KinfAlg Fq K :=
    { ultrametric := CinfField.ultrametric (Fq := Fq)
      complete := CinfField.complete (Fq := Fq)
      norm_theta := CinfField.norm_theta (Fq := Fq)
      norm_const := CinfField.norm_const (Fq := Fq) }
  refine algebraicIndependent_hasseT_linear (theta Fq K)
    (fun i => (carlitzData (Fq := Fq) (K := K)).expVal (u i))
    (fun i => (carlitzData (Fq := Fq) (K := K)).fSeries (u i))
    (fun i => (carlitzData (Fq := Fq) (K := K)).Gcol (u i) ⟨0, Nat.one_pos⟩)
    (fun i => ?_) hgen
  have ht := (carlitzData (Fq := Fq) (K := K)).tel_series (u i)
  have hsum : ∑ j : Fin (carlitzData (Fq := Fq) (K := K)).r,
      PowerSeries.C ((carlitzData (Fq := Fq) (K := K)).κ (j.1 + 1)) *
        (carlitzData (Fq := Fq) (K := K)).Gcol (u i) j =
      (carlitzData (Fq := Fq) (K := K)).Gcol (u i) ⟨0, Nat.one_pos⟩ := by
    change ∑ j : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    simp [carlitzData]
  rw [hsum] at ht
  exact eq_add_of_sub_eq ht.symm

/-- D8 (`thm:functional`, `𝓡 = {1}`, `f`-form used by D10). Moved from `Denis/Basic` to break
the import cycle: this module sees both `functional_of_general` (DT10) and
`Torsor.general_algebraicIndependent` (DT9). -/
theorem functional_algebraicIndependent {n : ℕ} (u : Fin n → K)
    (hli : LinearIndependent (RatFunc Fq) u) (N : ℕ) :
    AlgebraicIndependent (RatFunc K)
      (fun ia : Fin n × Fin (N + 1) => (HahnSeries.ofPowerSeries ℤ K
        (hasseT ia.2.1 ((carlitzData (Fq := Fq) (K := K)).Gcol (u ia.1) ⟨0, Nat.one_pos⟩)) :
          LaurentSeries K)) := by
  exact functional_of_general (Fq := Fq) (K := K) (N := N) u
    (Torsor.general_algebraicIndependent (Fq := Fq) (K := K) (N := N) u hli)

/-- The Carlitz family with lengths `l` over `K`. -/
noncomputable abbrev carlitzFamily {n : ℕ} (l : Fin n → ℕ) (hl : ∀ i, 0 < l i) : Family Fq K where
  n := n
  φ := fun _ => carlitzData
  l := l
  l_pos := hl

/-- The maximal ideal `(X_1,…,X_n)` of `K⟦X⟧`. -/
noncomputable def maxIdealPS (n : ℕ) : Ideal (MvPowerSeries (Fin n) K) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := K))

instance (n : ℕ) : (maxIdealPS (K := K) n).IsPrime := RingHom.ker_isPrime _

/-- D10-1 helper: `constantCoeff` vanishes on every formal additive series `addX Q a i` (`Q > 0`). -/
private lemma constantCoeff_addX {n Q : ℕ} (hQ : 0 < Q) (a : ℕ → K) (i : Fin n) :
    MvPowerSeries.constantCoeff (addX Q a i) = 0 := by
  change addX Q a i 0 = 0
  simp only [addX]
  split_ifs with h
  · exfalso
    obtain ⟨k, hk⟩ := h
    have hpos : Q ^ k ≠ 0 := pow_ne_zero k (Nat.ne_of_gt hQ)
    have := congr_arg (fun f : Fin n →₀ ℕ => f i) hk
    simp [Finsupp.single_eq_same, hpos.symm] at this
  · rfl

/-- D10-1 helper: `K⟦X_1,…,X_n⟧ ⧸ (X_1,…,X_n) ≃ₐ[k] K`. -/
private noncomputable def maxIdealQuotEquiv (n : ℕ) :
    (MvPowerSeries (Fin n) K ⧸ maxIdealPS (K := K) n) ≃ₐ[RatFunc Fq] K :=
  let cc : MvPowerSeries (Fin n) K →ₐ[RatFunc Fq] K :=
    { toRingHom := MvPowerSeries.constantCoeff (σ := Fin n) (R := K)
      commutes' := fun r => by
        change MvPowerSeries.constantCoeff (algebraMap (RatFunc Fq) (MvPowerSeries (Fin n) K) r) = _
        rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K (MvPowerSeries (Fin n) K)]
        exact MvPowerSeries.constantCoeff_C _ }
  Ideal.quotientKerAlgEquivOfSurjective (f := cc)
    (fun x => ⟨MvPowerSeries.C x, MvPowerSeries.constantCoeff_C x⟩)

/-- D10-1. With `𝔭 = 𝔪`, `S ≅ K` and `L ≅ K` (as `k`-algebras); under this isomorphism the
observations at the centres `u` are `u_i`, `e(u_i)` and `addConst (colCoeff a 0) (u_i)`, and the
functional columns are `𝒟^{[a]} σ f_{u_i}`; and `dim S = 0`. -/
theorem maxIdeal_transport {n : ℕ} (l : Fin n → ℕ) (hl : ∀ i, 0 < l i) (u : Fin n → K) :
    ∃ e : (carlitzFamily (Fq := Fq) (K := K) l hl).L (maxIdealPS (K := K) n) ≃ₐ[RatFunc Fq] K,
      (∀ i, e ((carlitzFamily (Fq := Fq) (K := K) l hl).obs (arithEv u) (maxIdealPS n) ⟨i, Sum.inl ()⟩) = u i) ∧
      (∀ i, e ((carlitzFamily (Fq := Fq) (K := K) l hl).obs (arithEv u) (maxIdealPS n) ⟨i, Sum.inr (Sum.inl ())⟩) =
        (carlitzData (Fq := Fq) (K := K)).expVal (u i)) ∧
      (∀ i (a : Fin (l i)) (j : Fin ((carlitzFamily (Fq := Fq) (K := K) l hl).φ i).r), e ((carlitzFamily (Fq := Fq) (K := K) l hl).obs (arithEv u) (maxIdealPS n) ⟨i, Sum.inr (Sum.inr (a, j))⟩) =
        addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a.1 0) (u i)) ∧
      (∀ i (a : Fin (l i)) (j : Fin ((carlitzFamily (Fq := Fq) (K := K) l hl).φ i).r) (b : ℕ),
        e (PowerSeries.coeff b ((carlitzFamily (Fq := Fq) (K := K) l hl).funCol (arithEv u) (maxIdealPS n) ⟨i, (a, j)⟩)) =
          PowerSeries.coeff b (hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).Gcol (u i) ⟨0, Nat.one_pos⟩))) ∧
      ringKrullDim ((carlitzFamily (Fq := Fq) (K := K) l hl).S (maxIdealPS (K := K) n)) = 0 := by
  let F := carlitzFamily (Fq := Fq) (K := K) l hl
  let 𝔪 := maxIdealPS (K := K) n
  let eS : F.S 𝔪 ≃ₐ[RatFunc Fq] K := maxIdealQuotEquiv (Fq := Fq) (K := K) n
  have heS_mk : ∀ f : MvPowerSeries (Fin n) K, eS (Ideal.Quotient.mk 𝔪 f) =
      MvPowerSeries.constantCoeff f := fun f => rfl
  have heS_C : ∀ x : K, eS (algebraMap K (F.S 𝔪) x) = x := fun x => by
    rw [show algebraMap K (F.S 𝔪) x = Ideal.Quotient.mk 𝔪 (MvPowerSeries.C x) from rfl,
      heS_mk, MvPowerSeries.constantCoeff_C]
  have hS_field : IsField (F.S 𝔪) :=
    eS.toRingEquiv.isField (Field.toIsField K)
  letI : Field (F.S 𝔪) := hS_field.toField
  let eL_S : F.L 𝔪 ≃ₐ[RatFunc Fq] F.S 𝔪 :=
    { toFun := IsLocalization.lift (M := nonZeroDivisors (F.S 𝔪)) (g := RingHom.id (F.S 𝔪))
        (fun ⟨y, hy⟩ => isUnit_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hy))
      invFun := algebraMap (F.S 𝔪) (F.L 𝔪)
      left_inv := fun z => by
        obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (F.S 𝔪)) z
        rw [← hz]
        dsimp only
        have hb : IsUnit (algebraMap (F.S 𝔪) (F.L 𝔪) b.1) :=
          IsLocalization.map_units (F.L 𝔪) b
        apply hb.mul_left_cancel
        rw [← map_mul, IsLocalization.mk'_spec']
        congr 1
        let hg : ∀ y : nonZeroDivisors (F.S 𝔪), IsUnit (RingHom.id (F.S 𝔪) y) :=
          fun ⟨y, hy⟩ => isUnit_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hy)
        have hspec := (IsLocalization.lift_mk'_spec (M := nonZeroDivisors (F.S 𝔪))
          (g := RingHom.id (F.S 𝔪)) (hg := hg) (x := a) (y := b)
          (v := IsLocalization.lift hg (IsLocalization.mk' (F.L 𝔪) a b))).mp rfl
        simpa [mul_comm] using hspec.symm
      right_inv := fun s => by
        simp [IsLocalization.lift_eq]
      map_mul' := map_mul _
      map_add' := map_add _
      commutes' := fun r => by
        change IsLocalization.lift _ (algebraMap (F.S 𝔪) (F.L 𝔪) (algebraMap (RatFunc Fq) (F.S 𝔪) r)) = _
        simp [IsLocalization.lift_eq] }
  let e : F.L 𝔪 ≃ₐ[RatFunc Fq] K := eL_S.trans eS
  have he_alg : ∀ s : F.S 𝔪, e (algebraMap (F.S 𝔪) (F.L 𝔪) s) = eS s := fun s => by
    change eS (IsLocalization.lift _ (algebraMap (F.S 𝔪) (F.L 𝔪) s)) = eS s
    simp [IsLocalization.lift_eq]
  have he_addVal : ∀ (Q : ℕ) (hQ : 0 < Q) (a : ℕ → K) (i : Fin n),
      e (F.addVal (arithEv u) 𝔪 Q a i) = addConst Q a (u i) := by
    intro Q hQ a i
    rw [Family.addVal, he_alg, map_add, heS_C, heS_mk, constantCoeff_addX hQ a i, add_zero]
    rfl
  have hQ0_eq : (carlitzData (Fq := Fq) (K := K)).Q0 = Fintype.card Fq := by
    simp [DrinfeldData.Q0, carlitzData]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change e (F.addVal (arithEv u) 𝔪 (F.φ i).Q0 DrinfeldData.inputCoeff i) = u i
    rw [he_addVal _ (by rw [show F.φ i = carlitzData from rfl, hQ0_eq]; exact Fintype.card_pos)]
    rw [addConst, tsum_eq_single 0 (fun m hm => by simp [DrinfeldData.inputCoeff, hm])]
    simp [DrinfeldData.inputCoeff]
  · intro i
    change e (F.addVal (arithEv u) 𝔪 (F.φ i).Q0 (F.φ i).expCoeff i) =
      (carlitzData (Fq := Fq) (K := K)).expVal (u i)
    rw [he_addVal _ (by rw [show F.φ i = carlitzData from rfl, hQ0_eq]; exact Fintype.card_pos)]
    rfl
  · intro i a j
    change e (F.addVal (arithEv u) 𝔪 (F.φ i).Q0 ((F.φ i).colCoeff a.1 j.1) i) =
      addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a.1 0) (u i)
    have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
    rw [he_addVal _ (by rw [show F.φ i = carlitzData from rfl, hQ0_eq]; exact Fintype.card_pos), hj0]
    change addConst (carlitzData (Fq := Fq) (K := K)).Q0
      ((carlitzData (Fq := Fq) (K := K)).colCoeff a.1 0) (u i) = _
    rw [hQ0_eq]
  · intro i a j b
    have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
    change e (PowerSeries.coeff b (PowerSeries.mk fun m =>
        ((m + a.1).choose a.1 : F.L 𝔪) *
          F.addVal (arithEv u) 𝔪 (F.φ i).Q0 ((F.φ i).funCoeff (m + a.1)) i ^
            ((F.φ i).Q0 ^ (j.1 + 1)))) =
      PowerSeries.coeff b (hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).Gcol (u i) ⟨0, Nat.one_pos⟩))
    rw [PowerSeries.coeff_mk, map_mul, map_natCast, map_pow,
      he_addVal _ (by rw [show F.φ i = carlitzData from rfl, hQ0_eq]; exact Fintype.card_pos), hj0]
    change ((b + a.1).choose a.1 : K) *
        addConst (carlitzData (Fq := Fq) (K := K)).Q0
          ((carlitzData (Fq := Fq) (K := K)).funCoeff (b + a.1)) (u i) ^
          ((carlitzData (Fq := Fq) (K := K)).Q0 ^ 1) =
      PowerSeries.coeff b (hasseT a.1 ((carlitzData (Fq := Fq) (K := K)).Gcol (u i) ⟨0, Nat.one_pos⟩))
    rw [coeff_hasseT, DrinfeldData.Gcol, coeffPow, PowerSeries.coeff_mk,
      DrinfeldData.fSeries, PowerSeries.coeff_mk]
  · rw [ringKrullDim_eq_of_ringEquiv eS.toRingEquiv]
    exact ringKrullDim_eq_zero_of_isField (Field.toIsField K)

/-- D10-2 helper: coefficientwise ring equivalence on Laurent series. -/
noncomputable def laurentMapEquiv {L K : Type*} [Field L] [Field K] (e : L ≃+* K) :
    LaurentSeries L ≃+* LaurentSeries K where
  toFun f := f.map e.toRingHom.toZeroHom
  invFun g := g.map e.symm.toRingHom.toZeroHom
  left_inv f := by ext k; exact e.symm_apply_apply _
  right_inv g := by ext k; exact e.apply_symm_apply _
  map_mul' f g := HahnSeries.map_mul e.toRingHom.toNonUnitalRingHom
  map_add' f g := by ext k; exact e.map_add _ _

/-- D10-2 helper: `laurentMapEquiv e` commutes with `HahnSeries.ofPowerSeries`. -/
private lemma laurentMapEquiv_ofPowerSeries {L K : Type*} [Field L] [Field K]
    (e : L ≃+* K) (f : PowerSeries L) :
    laurentMapEquiv e (HahnSeries.ofPowerSeries ℤ L f) =
      HahnSeries.ofPowerSeries ℤ K (f.map e.toRingHom) := by
  ext k
  cases k with
  | ofNat n =>
    change e ((HahnSeries.ofPowerSeries ℤ L f).coeff (n : ℤ)) =
      (HahnSeries.ofPowerSeries ℤ K (f.map e.toRingHom)).coeff (n : ℤ)
    simp [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
  | negSucc n =>
    have hnotin : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
      rintro ⟨j, hj⟩
      change (j : ℤ) = Int.negSucc n at hj
      omega
    have h1 : (HahnSeries.ofPowerSeries ℤ L f).coeff (Int.negSucc n) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range hnotin
    have h2 : (HahnSeries.ofPowerSeries ℤ K (f.map e.toRingHom)).coeff (Int.negSucc n) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range hnotin
    change e ((HahnSeries.ofPowerSeries ℤ L f).coeff (Int.negSucc n)) =
      (HahnSeries.ofPowerSeries ℤ K (f.map e.toRingHom)).coeff (Int.negSucc n)
    rw [h1, h2, map_zero]

/-- D10-2 helper: `laurentMapEquiv e` intertwines `algebraMap (RatFunc _) (LaurentSeries _)`
with `RatFunc.mapRingHom (Polynomial.mapRingHom e)`. -/
private lemma laurentMapEquiv_algebraMap_ratFunc {L K : Type*} [Field L] [Field K]
    (e : L ≃+* K) (r : RatFunc L) :
    laurentMapEquiv e (algebraMap (RatFunc L) (LaurentSeries L) r) =
      algebraMap (RatFunc K) (LaurentSeries K)
        (RatFunc.mapRingHom (Polynomial.mapRingHom e.toRingHom)
          (by intro p hp
              rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
              rw [mem_nonZeroDivisors_iff_ne_zero] at hp
              exact fun h0 => hp (Polynomial.map_injective e.toRingHom e.injective
                (by rw [Polynomial.map_zero]; exact h0))) r) := by
  let hmem : nonZeroDivisors (Polynomial L) ≤
      (nonZeroDivisors (Polynomial K)).comap (Polynomial.mapRingHom e.toRingHom) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp
    exact fun h0 => hp (Polynomial.map_injective e.toRingHom e.injective
      (by rw [Polynomial.map_zero]; exact h0))
  let eRF : RatFunc L →+* RatFunc K := RatFunc.mapRingHom (Polynomial.mapRingHom e.toRingHom) hmem
  have hpoly : ∀ p : Polynomial L,
      laurentMapEquiv e (algebraMap (RatFunc L) (LaurentSeries L) (algebraMap (Polynomial L) (RatFunc L) p)) =
      algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) (p.map e.toRingHom)) := by
    intro p
    rw [← IsScalarTower.algebraMap_apply (Polynomial L) (RatFunc L) (LaurentSeries L),
        ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
    change laurentMapEquiv e (HahnSeries.ofPowerSeries ℤ L (p : PowerSeries L)) =
      HahnSeries.ofPowerSeries ℤ K ((p.map e.toRingHom : Polynomial K) : PowerSeries K)
    rw [laurentMapEquiv_ofPowerSeries]
    congr 1
    ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  obtain ⟨⟨n, d⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial L)) r
  rw [← hr]
  dsimp only
  have hd_ne : (d : Polynomial L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  have hspec : algebraMap (Polynomial L) (RatFunc L) d.1 * IsLocalization.mk' (RatFunc L) n d =
      algebraMap (Polynomial L) (RatFunc L) n := IsLocalization.mk'_spec' _ _ _
  have hd_map_ne : algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) (d.1.map e.toRingHom)) ≠ 0 := by
    have h1 : d.1.map e.toRingHom ≠ 0 := fun h0 =>
      hd_ne (Polynomial.map_injective e.toRingHom e.injective (by rw [Polynomial.map_zero]; exact h0))
    have h2 : algebraMap (Polynomial K) (RatFunc K) (d.1.map e.toRingHom) ≠ 0 := fun h0 =>
      h1 (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h0))
    exact fun h0 => h2 ((RingHom.injective (algebraMap (RatFunc K) (LaurentSeries K))) (by simpa using h0))
  apply mul_left_cancel₀ hd_map_ne
  change _ = _ * algebraMap (RatFunc K) (LaurentSeries K) (eRF (IsLocalization.mk' (RatFunc L) n d))
  have heRF_poly : ∀ p : Polynomial L,
      eRF (algebraMap (Polynomial L) (RatFunc L) p) =
        algebraMap (Polynomial K) (RatFunc K) (p.map e.toRingHom) := by
    intro p
    change RatFunc.map (Polynomial.mapRingHom e.toRingHom) hmem
      (algebraMap (Polynomial L) (RatFunc L) p) = _
    have h1 : algebraMap (Polynomial L) (RatFunc L) p =
        RatFunc.ofFractionRing (Localization.mk p (1 : nonZeroDivisors (Polynomial L))) := by
      simp [Localization.mk_one_eq_algebraMap]
    rw [h1, RatFunc.map_apply_ofFractionRing_mk]
    simp [Localization.mk_one_eq_algebraMap]
  have heRF_d := heRF_poly d.1
  have heRF_n := heRF_poly n
  rw [← hpoly d.1, ← map_mul, ← map_mul, hspec, hpoly n]
  rw [hpoly d.1, ← map_mul, ← heRF_d, ← map_mul, hspec, heRF_n]

/-- D10-2. Algebraic independence over `L(t)` in `L((t))` is transported along a field
isomorphism `L ≃ K` applied coefficientwise. -/
theorem algebraicIndependent_ratFunc_transport {L : Type*} [Field L] {ι : Type*}
    (e : L ≃+* K) (f : ι → PowerSeries L)
    (h : AlgebraicIndependent (RatFunc K)
      (fun i => (HahnSeries.ofPowerSeries ℤ K ((f i).map (e : L →+* K)) : LaurentSeries K))) :
    AlgebraicIndependent (RatFunc L) (fun i => (HahnSeries.ofPowerSeries ℤ L (f i) : LaurentSeries L)) := by
  let eRF : RatFunc L →+* RatFunc K :=
    RatFunc.mapRingHom (Polynomial.mapRingHom e.toRingHom)
      (by intro p hp
          rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
          rw [mem_nonZeroDivisors_iff_ne_zero] at hp
          exact fun h0 => hp (Polynomial.map_injective e.toRingHom e.injective
            (by rw [Polynomial.map_zero]; exact h0)))
  rw [algebraicIndependent_iff] at h ⊢
  intro P hP
  have hmap_eval : MvPolynomial.aeval
      (fun i => (HahnSeries.ofPowerSeries ℤ K ((f i).map (e : L →+* K)) : LaurentSeries K))
      (MvPolynomial.map eRF P) = 0 := by
    have h0 : laurentMapEquiv e (MvPolynomial.aeval
        (fun i => (HahnSeries.ofPowerSeries ℤ L (f i) : LaurentSeries L)) P) = 0 := by
      rw [hP, map_zero]
    rw [← h0, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    symm
    change (laurentMapEquiv e).toRingHom _ = _
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun r => laurentMapEquiv_algebraMap_ratFunc e r
    · funext i; exact laurentMapEquiv_ofPowerSeries e (f i)
  have hmap_zero : MvPolynomial.map eRF P = 0 := h _ hmap_eval
  exact MvPolynomial.map_injective eRF eRF.injective (by rw [map_zero]; exact hmap_zero)

/-- D10-3 helper: `Algebra.IsAlgebraic` for a subalgebra generated by algebraic elements. -/
private lemma isAlgebraic_adjoin_of_forall {R S : Type*} [CommRing R] [IsDomain R]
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

/-- D10-3. Exchange: if every element of a family `y` is algebraic over the `k`-algebra generated
by a family `z`, and `d` elements of `y` are algebraically independent over `k`, then `d` elements
of `z` are algebraically independent over `k`. -/
theorem exists_algebraicIndependent_of_isAlgebraic {ι κ : Type*} (y : ι → K) (z : κ → K)
    (hyz : ∀ i, IsAlgebraic (Algebra.adjoin (RatFunc Fq) (Set.range z)) (y i)) (d : ℕ)
    (hy : ∃ s : Finset ι, s.card = d ∧ AlgebraicIndependent (RatFunc Fq) (fun j : s => y j.1)) :
    ∃ s : Finset κ, s.card = d ∧ AlgebraicIndependent (RatFunc Fq) (fun j : s => z j.1) := by
  classical
  obtain ⟨sy, hsy_card, hsy_ind⟩ := hy
  let Az : Subalgebra (RatFunc Fq) K := Algebra.adjoin (RatFunc Fq) (Set.range z)
  let A : Subalgebra Az K := Algebra.adjoin Az (y '' (sy : Set ι))
  haveI : FaithfulSMul (RatFunc Fq) Az :=
    (faithfulSMul_iff_algebraMap_injective (RatFunc Fq) Az).mpr fun a b h =>
      (algebraMap (RatFunc Fq) K).injective (congr_arg Subtype.val h)
  haveI : FaithfulSMul Az K :=
    (faithfulSMul_iff_algebraMap_injective Az K).mpr Subtype.val_injective
  haveI : Algebra.IsAlgebraic Az A :=
    isAlgebraic_adjoin_of_forall (y '' (sy : Set ι)) (by rintro _ ⟨i, _, rfl⟩; exact hyz i)
  -- Pick a transcendence basis `B ⊆ Set.range z` of `Az` over `k`.
  let zSet : Set Az := Set.range fun c : κ => (⟨z c, Algebra.subset_adjoin (Set.mem_range_self c)⟩ : Az)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin (RatFunc Fq) zSet) Az := by
    have heq : Algebra.adjoin (RatFunc Fq) zSet = ⊤ := by
      rw [eq_top_iff]
      intro ⟨w, hw⟩ _
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨c, rfl⟩; exact Algebra.subset_adjoin ⟨c, rfl⟩
      · intro r; exact Subalgebra.algebraMap_mem _ r
      · intro a b _ _ ha hb; exact Subalgebra.add_mem _ ha hb
      · intro a b _ _ ha hb; exact Subalgebra.mul_mem _ ha hb
    refine ⟨fun x => ?_⟩
    have hx : x ∈ Algebra.adjoin (RatFunc Fq) zSet := by rw [heq]; trivial
    exact ⟨Polynomial.X - Polynomial.C ⟨x, hx⟩, Polynomial.X_sub_C_ne_zero _, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self x⟩
  obtain ⟨B, hB_sub, hB_tb⟩ := exists_isTranscendenceBasis_subset (R := RatFunc Fq) (A := Az) zSet
  -- Compare cardinalities: `d ≤ trdeg_k A = trdeg_k Az = #B`.
  have hB_ind_K : AlgebraicIndependent (RatFunc Fq) (fun b : B => b.1.1) :=
    hB_tb.1.map' (f := Az.val) Subtype.val_injective
  have hcard_ge : (d : Cardinal) ≤ Cardinal.mk B := by
    have htr_ge : (d : Cardinal) ≤ Algebra.trdeg (RatFunc Fq) A := by
      let yA : sy → A := fun j => ⟨y j.1, Algebra.subset_adjoin ⟨j.1, j.2, rfl⟩⟩
      have hyA_ind : AlgebraicIndependent (RatFunc Fq) yA :=
        hsy_ind.of_comp (A.val.restrictScalars (RatFunc Fq))
      have h := hyA_ind.lift_cardinalMk_le_trdeg
      rw [Cardinal.mk_fintype, Fintype.card_coe, hsy_card, Cardinal.lift_natCast] at h
      have h' : Cardinal.lift.{u_3, u_2} (d : Cardinal.{u_2}) ≤
          Cardinal.lift.{u_3, u_2} (Algebra.trdeg (RatFunc Fq) A) := by
        simpa [Cardinal.lift_natCast] using h
      exact Cardinal.lift_le.mp h'
    have htr_eq : Algebra.trdeg (RatFunc Fq) A = Algebra.trdeg (RatFunc Fq) Az := by
      haveI : FaithfulSMul Az A :=
        (faithfulSMul_iff_algebraMap_injective Az A).mpr fun a b h =>
          Subtype.ext (congr_arg (fun x : A => x.1) h)
      have hadd := trdeg_add_eq (RatFunc Fq) (S := Az) (A := A)
      rw [trdeg_eq_zero (R := Az) (A := A), add_zero] at hadd
      exact hadd.symm
    have htr_Az : Algebra.trdeg (RatFunc Fq) Az = Cardinal.mk B :=
      hB_tb.cardinalMk_eq_trdeg.symm
    rw [← htr_Az, ← htr_eq]
    exact htr_ge
  -- Extract a `Finset κ` of cardinality `d` mapping injectively into `B`.
  have hmk_le : Cardinal.lift.{u_2, 0} (Cardinal.mk (Fin d)) ≤
      Cardinal.lift.{0, u_2} (Cardinal.mk B) := by
    rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
    simpa [Cardinal.lift_natCast] using Cardinal.lift_le.{0, u_2}.mpr hcard_ge
  obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hmk_le
  have hchoose : ∀ j : Fin d, ∃ c : κ,
      (⟨z c, Algebra.subset_adjoin (Set.mem_range_self c)⟩ : Az) = (g j).1 :=
    fun j => hB_sub (g j).2
  choose f hf using hchoose
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    apply g.injective; apply Subtype.ext
    rw [← hf j₁, ← hf j₂, heq]
  have hzf_ind : AlgebraicIndependent (RatFunc Fq) (fun j : Fin d => z (f j)) := by
    have h1 : AlgebraicIndependent (RatFunc Fq) (fun j : Fin d => (g j).1.1) :=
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

/-- Positive-length part of D10-4: all lengths are positive. -/
private theorem denis_schanuel_proof_pos (n : ℕ) (u : Fin n → K)
    (hu : LinearIndependent (RatFunc Fq) u) (l : Fin n → ℕ) (hl : ∀ i, 0 < l i) :
    ∃ s : Finset (Fin n ⊕ (Σ i : Fin n, Fin (l i))), s.card = ∑ i, l i ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => u i
        | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)) := by
  classical
  let F : Family Fq K := carlitzFamily (Fq := Fq) (K := K) l hl
  let 𝔭 : Ideal (MvPowerSeries (Fin n) K) := maxIdealPS (K := K) n
  let D0 : ℕ := ∑ i, l i
  obtain ⟨e, hobs_u, hobs_e, hobs_γ, hcoeff, hdim⟩ :=
    maxIdeal_transport (Fq := Fq) (K := K) l hl u
  let eR : F.L 𝔭 ≃+* K := e.toRingEquiv
  let eHom : F.L 𝔭 →+* K := eR.toRingHom
  let f : F.FunIdx → PowerSeries (F.L 𝔭) := F.funCol (arithEv u) 𝔭
  have hmaps_eq (j : F.FunIdx) :
      PowerSeries.map eHom (f j) =
        hasseT j.2.1.1 ((carlitzData (Fq := Fq) (K := K)).Gcol
          (u j.1) ⟨0, Nat.one_pos⟩) := by
    rcases j with ⟨i, a, j0⟩
    apply PowerSeries.ext
    intro b
    rw [PowerSeries.coeff_map]
    have hc := hcoeff i a j0 b
    change eHom _ = _
    simpa [eHom, eR, f, F, 𝔭, arithEv] using hc
  let idxFun : F.FunIdx → Fin n × Fin (D0 + 1) := fun j =>
    (j.1, ⟨j.2.1.1, by
      have hlt : j.2.1.1 < l j.1 := j.2.1.2
      have hle : l j.1 ≤ D0 := by
        dsimp [D0]
        exact Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j.1)
      omega⟩)
  have hidx_inj : Function.Injective idxFun := by
    intro j₁ j₂ h
    rcases j₁ with ⟨i₁, a₁, j₁⟩
    rcases j₂ with ⟨i₂, a₂, j₂⟩
    simp only [idxFun, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨hi, ha⟩ := h
    subst hi
    have hafin : a₁ = a₂ := Fin.ext ha
    subst hafin
    have hprod : (a₁, j₁) = (a₁, j₂) := by
      apply Prod.ext
      · rfl
      · haveI : Subsingleton (Fin ((F.φ i₁).r)) := by
          rw [show (F.φ i₁).r = 1 by simp [F, carlitzFamily, carlitzData]]
          infer_instance
        exact Subsingleton.elim j₁ j₂
    rw [hprod]
  have hgen := Torsor.general_algebraicIndependent (Fq := Fq) (K := K) (N := D0) u hu
  have hD8 := functional_of_general (Fq := Fq) (K := K) (n := n) (N := D0) u hgen
  have hD8comp := hD8.comp idxFun hidx_inj
  have hfunInd : AlgebraicIndependent (RatFunc K)
      (fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map eHom (f j)) :
          LaurentSeries K)) := by
    have hfeq : (fun j : F.FunIdx =>
          (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map eHom (f j)) :
            LaurentSeries K)) =
        (fun j : F.FunIdx =>
          (HahnSeries.ofPowerSeries ℤ K
            (hasseT (idxFun j).2.1 ((carlitzData (Fq := Fq) (K := K)).Gcol
              (u (idxFun j).1) ⟨0, Nat.one_pos⟩)) : LaurentSeries K)) := by
      funext j
      rw [hmaps_eq j]
    rw [hfeq]
    simpa [Function.comp_def, idxFun] using hD8comp
  have hDfun : AlgebraicIndependent (RatFunc (F.L 𝔭))
      (fun j : F.FunIdx =>
        (HahnSeries.ofPowerSeries ℤ (F.L 𝔭) (f j) : LaurentSeries (F.L 𝔭))) :=
    algebraicIndependent_ratFunc_transport (L := F.L 𝔭) (K := K) eR f hfunInd
  have hcardFun : Fintype.card F.FunIdx = D0 := by
    change Fintype.card (Σ i : Fin n, Fin (l i) × Fin 1) = ∑ i, l i
    rw [Fintype.card_sigma]
    simp [D0]
  have hD : ∃ s : Finset F.FunIdx, s.card = D0 ∧
      AlgebraicIndependent (RatFunc (F.L 𝔭))
        (fun j : s =>
          (HahnSeries.ofPowerSeries ℤ (F.L 𝔭)
            (F.funCol (arithEv u) 𝔭 j.1) : LaurentSeries (F.L 𝔭))) := by
    refine ⟨Finset.univ, ?_, ?_⟩
    · simpa using hcardFun
    · have hres := hDfun.comp (fun j : (Finset.univ : Finset F.FunIdx) => j.1)
        Subtype.val_injective
      simpa [Function.comp_def, f] using hres
  have hthA := theoremA_arithmetic_proof (Fq := Fq) (K := K) F u 𝔭 0 (by rw [hdim]; simp) D0 hD
  obtain ⟨sA, hsA_card, hsA_ind⟩ := hthA
  let obsK : F.ObsIdx → K := fun j => e (F.obs (arithEv u) 𝔭 j)
  have hobs_ind : AlgebraicIndependent (RatFunc Fq) (fun j : sA => obsK j.1) := by
    have hm := hsA_ind.map' (f := e.toAlgHom) e.injective
    simpa [Function.comp_def, obsK] using hm
  have hobs_eq : ∀ j : F.ObsIdx, obsK j = match j with
      | ⟨i, Sum.inl _⟩ => u i
      | ⟨i, Sum.inr (Sum.inl _)⟩ => (carlitzData (Fq := Fq) (K := K)).expVal (u i)
      | ⟨i, Sum.inr (Sum.inr (a, _))⟩ =>
          addConst (Fintype.card Fq) ((carlitzData (Fq := Fq) (K := K)).colCoeff a.1 0) (u i) := by
    rintro ⟨i, uu | uu | ⟨a, j⟩⟩
    · exact hobs_u i
    · exact hobs_e i
    · exact hobs_γ i a j
  let targetVal : Fin n ⊕ (Σ i : Fin n, Fin (l i)) → K := fun j => match j with
    | Sum.inl i => u i
    | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)
  let A : Subalgebra (RatFunc Fq) K :=
    Algebra.adjoin (RatFunc Fq) (Set.range targetVal)
  have hu_mem : ∀ i : Fin n, u i ∈ A := fun i =>
    Algebra.subset_adjoin (Set.mem_range_self (f := targetVal) (Sum.inl i))
  have hhyp_mem : ∀ (i : Fin n) (b : Fin (l i)),
      carlitzHyperExp (Fq := Fq) b.1 (u i) ∈ A := fun i b =>
    Algebra.subset_adjoin (Set.mem_range_self (f := targetVal) (Sum.inr ⟨i, b⟩))
  have htarget_le : ∀ (i : Fin n),
      Algebra.adjoin (RatFunc Fq)
        (insert (u i) (Set.range fun b : Fin (l i) => carlitzHyperExp (Fq := Fq) b.1 (u i)))
        ≤ A := by
    intro i
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | ⟨b, rfl⟩
    · exact hu_mem i
    · exact hhyp_mem i b
  have hobs_alg : ∀ j : F.ObsIdx, IsAlgebraic A (obsK j) := by
    rintro ⟨i, uu | uu | ⟨a, j⟩⟩
    · rw [hobs_eq]
      exact ⟨Polynomial.X - Polynomial.C ⟨u i, hu_mem i⟩, Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self (u i)⟩
    · rw [hobs_eq]
      have htri := (tri_carlitz (Fq := Fq) (K := K) (u i) (l i) (hl i)).2.1
      exact IsAlgebraic.tower_top_of_subalgebra_le (htarget_le i) htri
    · rw [hobs_eq]
      have htri := (tri_carlitz (Fq := Fq) (K := K) (u i) (l i) (hl i)).1 a.1 a.2
      exact IsAlgebraic.tower_top_of_subalgebra_le (htarget_le i) htri
  have hy_mem_ind : ∃ s : Finset F.ObsIdx, s.card = D0 ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => obsK j.1) :=
    ⟨sA, by simpa using hsA_card, hobs_ind⟩
  obtain ⟨sT, hsT_card, hsT_ind⟩ :=
    exists_algebraicIndependent_of_isAlgebraic (Fq := Fq) (K := K) obsK targetVal hobs_alg D0 hy_mem_ind
  refine ⟨sT, hsT_card, ?_⟩
  simpa [targetVal] using hsT_ind


/-- D10-4. Assembly of `denis_schanuel` from `theoremA_arithmetic`, D8 (with `N = max l_i - 1`,
restricted to `a < l_i`), D10-1, D10-2, D9 and D10-3. (The frozen statement is
`DenisAxSchanuel.denis_schanuel` in `Statement.lean`; this task replaces its `sorry`.) -/
theorem denis_schanuel_proof (n : ℕ) (u : Fin n → K) (hu : LinearIndependent (RatFunc Fq) u)
    (l : Fin n → ℕ) :
    ∃ s : Finset (Fin n ⊕ (Σ i : Fin n, Fin (l i))), s.card = ∑ i, l i ∧
      AlgebraicIndependent (RatFunc Fq) (fun j : s => match j.1 with
        | Sum.inl i => u i
        | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)) := by
  classical
  let P := {i : Fin n // 0 < l i}
  let m : ℕ := Fintype.card P
  let eP : P ≃ Fin m := Fintype.equivFin P
  let u' : Fin m → K := fun j => u (eP.symm j).1
  let l' : Fin m → ℕ := fun j => l (eP.symm j).1
  have hl' : ∀ j : Fin m, 0 < l' j := fun j => (eP.symm j).2
  have hu' : LinearIndependent (RatFunc Fq) u' := by
    have hinj : Function.Injective (fun j : Fin m => (eP.symm j).1) := by
      intro j₁ j₂ h
      exact eP.symm.injective (Subtype.ext h)
    simpa [u', Function.comp_def] using hu.comp (fun j : Fin m => (eP.symm j).1) hinj
  obtain ⟨s', hs'card, hs'ind⟩ := denis_schanuel_proof_pos m u' hu' l' hl'
  let mapIdx : Fin m ⊕ (Σ j : Fin m, Fin (l' j)) →
      Fin n ⊕ (Σ i : Fin n, Fin (l i)) := fun x =>
    match x with
    | Sum.inl j => Sum.inl (eP.symm j).1
    | Sum.inr ⟨j, a⟩ => Sum.inr ⟨(eP.symm j).1, a⟩
  have hmapIdx_inj : Function.Injective mapIdx := by
    intro x y h
    rcases x with j | ⟨j, a⟩ <;> rcases y with k | ⟨k, b⟩
    · have hv : (eP.symm j).1 = (eP.symm k).1 := by simpa [mapIdx] using h
      have hjk : j = k := eP.symm.injective (Subtype.ext hv)
      simp [hjk]
    · simp [mapIdx] at h
    · simp [mapIdx] at h
    · have hsig : (⟨(eP.symm j).1, a⟩ : Σ i : Fin n, Fin (l i)) =
          ⟨(eP.symm k).1, b⟩ := by simpa [mapIdx] using h
      injection hsig with hv ha
      have hjk : j = k := eP.symm.injective (Subtype.ext hv)
      have hab : HEq a b := by simpa [← hjk] using ha
      cases hjk
      have hab' : a = b := eq_of_heq hab
      cases hab'
      rfl
  have hsum_l' : (∑ j : Fin m, l' j) = ∑ i : Fin n, l i := by
    have h1 : (∑ j : Fin m, l' j) = ∑ i : P, l i.1 := by
      rw [← Equiv.sum_comp eP (fun j : Fin m => l' j)]
      simp [l']
    have h2 : (∑ i : P, l i.1) = ∑ i : Fin n, l i := by
      have hsplit := Fintype.sum_subtype_add_sum_subtype
        (ι := Fin n) (fun i => 0 < l i) (fun i => l i)
      have hzero : (∑ i : {i : Fin n // ¬ 0 < l i}, l i.1) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ 0 < l i.1 := i.2
        omega
      rw [hzero, add_zero] at hsplit
      exact hsplit
    exact h1.trans h2
  let gTarget : Fin n ⊕ (Σ i : Fin n, Fin (l i)) → K := fun x =>
    match x with
    | Sum.inl i => u i
    | Sum.inr ⟨i, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u i)
  let gPos : Fin m ⊕ (Σ j : Fin m, Fin (l' j)) → K := fun x =>
    match x with
    | Sum.inl j => u' j
    | Sum.inr ⟨j, a⟩ => carlitzHyperExp (Fq := Fq) a.1 (u' j)
  have hmap_val : ∀ x : Fin m ⊕ (Σ j : Fin m, Fin (l' j)),
      gTarget (mapIdx x) = gPos x := by
    rintro (j | ⟨j, a⟩) <;> simp [gPos, gTarget, mapIdx, u']
  have hs_comp : AlgebraicIndependent (RatFunc Fq)
      (fun x : (s' : Set _) => gTarget (mapIdx x.1)) := by
    have hfun : (fun x : (s' : Set _) => gTarget (mapIdx x.1)) =
        (fun x : (s' : Set _) => gPos x.1) := by
      funext x
      exact hmap_val x.1
    rw [hfun]
    simpa [gPos] using hs'ind
  let s : Finset (Fin n ⊕ (Σ i : Fin n, Fin (l i))) := s'.image mapIdx
  have hs_ind : AlgebraicIndependent (RatFunc Fq) (fun j : s => gTarget j.1) := by
    have himg := AlgebraicIndependent.image_of_comp (s := (s' : Set _))
      (f := mapIdx) (g := gTarget) hs_comp
    have hset : mapIdx '' (s' : Set _) = (s : Set _) := by
      ext y
      simp [s, Finset.mem_image]
    rw [hset] at himg
    exact himg
  refine ⟨s, ?_, ?_⟩
  · rw [show s = s'.image mapIdx from rfl]
    rw [Finset.card_image_of_injective s' hmapIdx_inj, hs'card]
    exact hsum_l'
  · convert hs_ind using 1
    funext j
    rcases j with ⟨j | ⟨i, a⟩, hj⟩ <;> rfl


end DenisAxSchanuel
