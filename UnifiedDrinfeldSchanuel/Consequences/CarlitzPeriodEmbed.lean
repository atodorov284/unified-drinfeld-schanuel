module

public import UnifiedDrinfeldSchanuel.Foundations.Cinf
public import UnifiedDrinfeldSchanuel.MixedRank.RankFactorial
public import UnifiedDrinfeldSchanuel.Carlitz.Period.LagrangeHead
public import UnifiedDrinfeldSchanuel.Carlitz.Algebraic.Ambient

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# PE-P7c-1 helper: the Carlitz period in an abstract `C_∞`-like field

Worker `opus-p7a`. For a `CinfField` `K` we build a continuous isometric ring map
`j : K_∞ = 𝔽_q((1/θ)) → K` extending `k → K` (`exists_kinfEmb`), by extending
`ι ∘ fractionMap⁻¹` from the dense subfield `fractionMap(k)` (density from Mathlib's
`LaurentSeries.coe_range_dense`, isometry from the norm formula `‖f‖ = q^{deg f}` on `k`).
Transporting the period relation `∑_h (-θ)^{s_h}/(D_h H^{q^h}) = 1`
(`Carlitz.hasSum_periodRelTerm`, `Verified/Carlitz/Period/PeriodRelation.lean`) through `j` gives
`e_C(λ/H) = λ` and then `e_C(θλ/H) = θλ + λ^q = 0` for `λ^{q-1} = -θ`
(`exists_carlitzPeriod_closure`), with `H = ∏_{i ≥ 1}(1 - θ^{1-q^i})` of norm one.
-/

namespace DenisAxSchanuel

open Filter Topology

noncomputable section

section PeriodEmbed

variable {Fq : Type*} [Field Fq] [Fintype Fq]

omit [Fintype Fq] in
/-- `fractionMap` restricted to polynomials is `polynomialMap`. -/
theorem fractionMap_algebraMap_polynomial (P : Polynomial Fq) :
    Carlitz.fractionMap (F := Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) P) =
      Carlitz.polynomialMap P := by
  unfold Carlitz.fractionMap
  have hφ : nonZeroDivisors (Polynomial Fq) ≤
      (nonZeroDivisors (LaurentSeries Fq)).comap (Carlitz.polynomialMap (F := Fq)) := by
    intro P hP
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (map_ne_zero_iff Carlitz.polynomialMap Carlitz.polynomialMap_injective |>.2
        (mem_nonZeroDivisors_iff_ne_zero.mp hP))
  have h := RatFunc.liftAlgHom_apply_div
    (φ := Carlitz.polynomialMap (F := Fq)) hφ P (1 : Polynomial Fq)
  simpa using h

/-- `fractionMap θ = θ`. -/
theorem fractionMap_X : Carlitz.fractionMap (F := Fq) RatFunc.X = Carlitz.theta :=
  algebraMap_ratFunc_X_KInfN Fq

/-- The image of the Mathlib coercion `k → 𝔽_q((X))` lies in `fractionMap(k)`. -/
theorem coe_mem_range_fractionMap (c : RatFunc Fq) :
    (c : LaurentSeries Fq) ∈ (Carlitz.fractionMap (F := Fq)).toRingHom.fieldRange := by
  set T := (Carlitz.fractionMap (F := Fq)).toRingHom.fieldRange
  have hpoly : ∀ P : Polynomial Fq,
      ((algebraMap (Polynomial Fq) (RatFunc Fq) P : RatFunc Fq) : LaurentSeries Fq) ∈ T := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
      refine (RingHom.mem_fieldRange).2 ⟨algebraMap Fq (RatFunc Fq) a, ?_⟩
      refine Eq.trans ?_ (RatFunc.coe_coe (Polynomial.C a))
      rw [Polynomial.coe_C, PowerSeries.coe_C, HahnSeries.C_apply]
      change Carlitz.fractionMap (F := Fq) (algebraMap Fq (RatFunc Fq) a) = _
      rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | add p r hp hr => rw [map_add, map_add]; exact add_mem hp hr
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem h ((RingHom.mem_fieldRange).2 ⟨RatFunc.X⁻¹, ?_⟩)
      rw [RatFunc.algebraMap_X, RatFunc.coe_X]
      change Carlitz.fractionMap (F := Fq) RatFunc.X⁻¹ = _
      rw [map_inv₀, fractionMap_X, Carlitz.theta, inv_inv]
      rfl
  rw [← RatFunc.num_div_denom c, map_div₀]
  exact div_mem (hpoly _) (hpoly _)

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- `‖fractionMap c‖ = ‖c‖_K`: both are `q^{deg c}` (through the concrete `C_∞`). -/
theorem norm_fractionMap_eq (c : RatFunc Fq) :
    ‖Carlitz.fractionMap (F := Fq) c‖ = ‖algebraMap (RatFunc Fq) K c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  have h1 : ‖algebraMap (RatFunc Fq) (Cinf Fq) c‖ = ‖Carlitz.fractionMap (F := Fq) c‖ :=
    norm_toCompletedAlgCl (L := KInfN Fq) _
  rw [← h1, CinfField.norm_algebraMap_ratFunc c hc, CinfField.norm_algebraMap_ratFunc c hc]

variable (Fq K) in
/-- **The embedding `K_∞ → K`.** A continuous isometric ring map `j : 𝔽_q((1/θ)) → K` with
`j ∘ fractionMap = ι`, landing in the closure of `ι(k)`. -/
theorem exists_kinfEmb : ∃ j : KInfN Fq →+* K, Continuous j ∧
    (∀ c, j (Carlitz.fractionMap (F := Fq) c) = algebraMap (RatFunc Fq) K c) ∧
    (∀ x, ‖j x‖ = ‖x‖) ∧ (∀ x, j x ∈ closure (Set.range (algebraMap (RatFunc Fq) K))) := by
  have : CompleteSpace K := CinfField.complete (Fq := Fq)
  let T : Subfield (KInfN Fq) := (Carlitz.fractionMap (F := Fq)).toRingHom.fieldRange
  let i : T →+* KInfN Fq := T.subtype
  let e : RatFunc Fq ≃+* T := (Carlitz.fractionMap (F := Fq)).toRingHom.rangeRestrictFieldEquiv
  let f : T →+* K := (algebraMap (RatFunc Fq) K).comp e.symm.toRingHom
  have he : ∀ c, ((e c : T) : KInfN Fq) = Carlitz.fractionMap (F := Fq) c := fun c => rfl
  have hfe : ∀ c, f (e c) = algebraMap (RatFunc Fq) K c := fun c => by
    simp [f]
  have hnorm : ∀ x : T, ‖f x‖ = ‖(x : KInfN Fq)‖ := by
    intro x
    obtain ⟨c, rfl⟩ := e.surjective x
    rw [hfe, he]
    exact (norm_fractionMap_eq c).symm
  have ue : IsUniformInducing i := isUniformEmbedding_subtype_val.isUniformInducing
  have dr : DenseRange i := by
    have hsub : Set.range ((↑) : RatFunc Fq → LaurentSeries Fq) ⊆ Set.range i := by
      rintro _ ⟨c, rfl⟩
      obtain ⟨d, hd⟩ := (RingHom.mem_fieldRange).1 (coe_mem_range_fractionMap c)
      exact ⟨e d, hd⟩
    exact LaurentSeries.coe_range_dense.mono hsub
  have hf : UniformContinuous f :=
    AddMonoidHomClass.uniformContinuous_of_bound f 1 (fun x => by
      rw [one_mul, hnorm]; exact le_rfl)
  let j : KInfN Fq →+* K := IsDenseInducing.extendRingHom ue dr hf
  have hjc : Continuous j := (uniformContinuous_uniformly_extend ue dr hf).continuous
  have hji : ∀ a : T, j (i a) = f a := fun a =>
    IsDenseInducing.extend_eq (ue.isDenseInducing dr) hf.continuous a
  refine ⟨j, hjc, fun c => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← he, show ((e c : T) : KInfN Fq) = i (e c) from rfl, hji, hfe]
  · refine DenseRange.induction_on dr x
      (isClosed_eq (continuous_norm.comp hjc) continuous_norm) (fun a => ?_)
    rw [hji, hnorm]
    rfl
  · refine DenseRange.induction_on dr x (isClosed_closure.preimage hjc) (fun a => ?_)
    rw [hji]
    exact subset_closure ⟨e.symm a, rfl⟩

/-- The `q`-power map of `K` as an additive map (characteristic `p`, `q = p^n`). -/
def powCardAddHom : K →+ K where
  toFun x := x ^ Fintype.card Fq
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' x y := by
    have : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
    have hch : CharP (RatFunc Fq) (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
    have : CharP K (ringChar Fq) :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch
    rw [hk, add_pow_char_pow]

omit [CinfField Fq K] in
/-- `ι(D_{h+1}) = (θ^{q^{h+1}} - θ) ι(D_h)^q`. -/
theorem algebraMap_DrankRat_succ (h : ℕ) :
    algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 (h + 1)) =
      (theta Fq K ^ (Fintype.card Fq ^ (h + 1)) - theta Fq K) *
        algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h) ^
          Fintype.card Fq := by
  simp only [CarlitzAxSchanuelB.DrankRat, CarlitzAxSchanuelB.Drank,
    CarlitzAxSchanuelB.qRank, pow_one, map_mul, map_sub, map_pow, RatFunc.algebraMap_X]
  rfl

omit [CinfField Fq K] in
theorem algebraMap_DrankRat_ne_zero (h : ℕ) :
    algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h) ≠ 0 := by
  rw [map_ne_zero_iff _ (algebraMap (RatFunc Fq) K).injective, CarlitzAxSchanuelB.DrankRat,
    map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)),
    CarlitzAxSchanuelB.Drank_one_eq]
  exact Carlitz.D_ne_zero Fintype.one_lt_card h

/-- **Functional equation on series.** If `∑_h z^{q^h}/D_h = s` then
`∑_h (θz)^{q^h}/D_h = θ s + s^q`. -/
theorem hasSum_carlitz_theta_mul (z s : K)
    (hs : HasSum (fun h => (algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h))⁻¹ * z ^ (Fintype.card Fq ^ h)) s) :
    HasSum (fun h => (algebraMap (RatFunc Fq) K
      (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h))⁻¹ * (theta Fq K * z) ^ (Fintype.card Fq ^ h))
      (theta Fq K * s + s ^ Fintype.card Fq) := by
  have hg0 : (theta Fq K ^ (Fintype.card Fq ^ 0) - theta Fq K) *
      ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 0))⁻¹ *
        z ^ (Fintype.card Fq ^ 0)) = 0 := by simp
  have hgs : ∀ h : ℕ, (theta Fq K ^ (Fintype.card Fq ^ (h + 1)) - theta Fq K) *
      ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 (h + 1)))⁻¹ *
        z ^ (Fintype.card Fq ^ (h + 1))) =
      ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h))⁻¹ *
        z ^ (Fintype.card Fq ^ h)) ^ Fintype.card Fq := by
    intro h
    have hD := algebraMap_DrankRat_ne_zero (Fq := Fq) (K := K) (h + 1)
    have hD' := algebraMap_DrankRat_ne_zero (Fq := Fq) (K := K) h
    rw [algebraMap_DrankRat_succ] at hD
    have hb := left_ne_zero_of_mul hD
    rw [algebraMap_DrankRat_succ, mul_pow, inv_pow, ← pow_mul, ← pow_succ]
    field_simp
  have hfrob := hs.map (powCardAddHom (Fq := Fq) (K := K)) (continuous_pow (Fintype.card Fq))
  have hgsum : HasSum (fun h : ℕ => (theta Fq K ^ (Fintype.card Fq ^ h) - theta Fq K) *
      ((algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h))⁻¹ *
        z ^ (Fintype.card Fq ^ h))) (s ^ Fintype.card Fq) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, hg0, sub_zero, hgs]
    exact hfrob
  refine ((hs.mul_left (theta Fq K)).add hgsum).congr_fun fun h => ?_
  rw [mul_pow]
  ring

variable (Fq) in
/-- **PE-P7c-1 core.** For `λ^{q-1} = -θ` there is `H ∈ closure(ι(k))`, `‖H‖ = 1`, with
`e_C(θλ/H) = 0`. -/
theorem exists_carlitzPeriod_closure (lam : K)
    (hlam : lam ^ (Fintype.card Fq - 1) = -theta Fq K) :
    ∃ Hk : K, Hk ∈ closure (Set.range (algebraMap (RatFunc Fq) K)) ∧ ‖Hk‖ = 1 ∧
      carlitzHyperExp (Fq := Fq) 0 (theta Fq K * lam / Hk) = 0 := by
  classical
  obtain ⟨j, hjc, hjf, hjn, hjcl⟩ := exists_kinfEmb Fq K
  have hq : 1 < (Fintype.card Fq) := Fintype.one_lt_card
  have hH1 : ‖(Carlitz.H (F := Fq) : KInfN Fq)‖ = 1 := by
    rw [kinf_norm_eq]
    have hv : laurentVal Fq (Carlitz.H (F := Fq)) = 1 := Carlitz.w_H
    rw [hv]
    simp [kinfExpHom]
  have hHk : ‖(j (Carlitz.H (F := Fq)))‖ = 1 := by rw [hjn, hH1]
  have hHk0 : (j (Carlitz.H (F := Fq))) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hHk; exact zero_ne_one hHk
  have hjθ : j Carlitz.theta = theta Fq K := by
    rw [← fractionMap_X, hjf]; rfl
  have hjP : ∀ P : Polynomial Fq,
      j (Carlitz.polynomialMap P) = algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) P) := by
    intro P; rw [← fractionMap_algebraMap_polynomial, hjf]
  -- the period relation in `K`
  have hT : HasSum (fun h => j (Carlitz.periodRelTerm (F := Fq) h)) 1 := by
    have := (Carlitz.hasSum_periodRelTerm (F := Fq)).map j.toAddMonoidHom hjc
    have h1 : j.toAddMonoidHom 1 = 1 := map_one j
    rw [h1] at this
    exact this
  -- `e_C(λ/H) = λ`
  have hterm : ∀ h, (algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h))⁻¹ * (lam / (j (Carlitz.H (F := Fq)))) ^ ((Fintype.card Fq) ^ h) =
      lam * j (Carlitz.periodRelTerm (F := Fq) h) := by
    intro h
    have hD := algebraMap_DrankRat_ne_zero (Fq := Fq) (K := K) h
    have hlag := congrArg j (Carlitz.lagHead_mul_D (F := Fq) h)
    rw [map_mul, map_pow, map_neg, hjθ, hjP, ← CarlitzAxSchanuelB.Drank_one_eq] at hlag
    have hpow : lam ^ ((Fintype.card Fq) ^ h) = lam * (-theta Fq K) ^ Carlitz.sq (F := Fq) h := by
      have h1 : (Fintype.card Fq) ^ h = ((Fintype.card Fq) - 1) * Carlitz.sq (F := Fq) h + 1 := by
        have := Carlitz.sq_mul (F := Fq) h
        have h2 := Nat.one_le_pow h (Fintype.card Fq) (by omega)
        simp only [Carlitz.q] at this
        omega
      rw [h1, pow_succ, pow_mul, hlam, mul_comm]
    rw [Carlitz.periodRelTerm, map_mul, map_inv₀, map_pow, div_pow, hpow, ← hlag]
    change (algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) (CarlitzAxSchanuelB.Drank 1 h)))⁻¹ * _ = _
    have hD' : algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) (CarlitzAxSchanuelB.Drank 1 h)) ≠ 0 := hD
    simp only [Carlitz.q] at *
    field_simp
  have hrho : HasSum (fun h => (algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.DrankRat (Fq := Fq) 1 h))⁻¹ *
      (lam / (j (Carlitz.H (F := Fq)))) ^ ((Fintype.card Fq) ^ h)) lam := by
    simpa [hterm] using hT.mul_left lam
  have hπ := hasSum_carlitz_theta_mul (Fq := Fq) (K := K) _ _ hrho
  have hzero : theta Fq K * lam + lam ^ (Fintype.card Fq) = 0 := by
    have : lam ^ (Fintype.card Fq) = lam * lam ^ ((Fintype.card Fq) - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this, hlam]; ring
  rw [hzero] at hπ
  -- reindex to `carlitzHyperExp`
  refine ⟨(j (Carlitz.H (F := Fq))), hjcl _, hHk, ?_⟩
  have hqr : CarlitzAxSchanuelB.qRank (Fq := Fq) 1 = (Fintype.card Fq) := by simp [CarlitzAxSchanuelB.qRank]
  have hinj : Function.Injective (fun h : ℕ => (Fintype.card Fq) ^ h) := Nat.pow_right_injective hq
  have hsum : HasSum (fun m => algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 0 m) *
      (theta Fq K * lam / (j (Carlitz.H (F := Fq)))) ^ m) 0 := by
    refine (hinj.hasSum_iff ?_).1 ?_
    · intro m hm
      have hnot : ¬ ∃ a : ℕ, m = CarlitzAxSchanuelB.qRank (Fq := Fq) 1 ^ a := by
        rintro ⟨a, rfl⟩; exact hm ⟨a, by simp [hqr]⟩
      rw [CarlitzAxSchanuelB.expRankCoeff_eq_zero_of_not_pow 1 0 m hnot, map_zero, zero_mul]
    · refine hπ.congr_fun fun h => ?_
      simp only [Function.comp_apply]
      rw [← hqr, CarlitzAxSchanuelB.expRankCoeff_eq_of_pow 1 Nat.one_pos 0 h,
        CarlitzAxSchanuelB.hasseDerivRat_zero, map_inv₀, hqr, mul_div_assoc]
  exact hsum.tsum_eq

end PeriodEmbed

end

end DenisAxSchanuel
