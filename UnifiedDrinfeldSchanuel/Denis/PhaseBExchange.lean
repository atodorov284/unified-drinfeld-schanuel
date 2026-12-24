module

public import UnifiedDrinfeldSchanuel.Foundations.DefsB
public import UnifiedDrinfeldSchanuel.Denis.Torsor

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Exchange step of `thm:functional` for several ranks (helpers for PB-F4)

Preprint `body.tex`, proof of `thm:functional` (last paragraph): when the period `π_ρ` lies in
the `k_ρ`-span of the arguments of its rank block, it replaces one argument `u_{i₀}` and the
Taylor coordinates of the two lists generate the same field over `M(t)`.

* `ex_*`: copies of private helpers of `Denis/Torsor.lean` (`ex_relation_mod_subalgebra`,
  `ex_algebraicIndependent_of_subalgebra_span`, ...), generic in the coefficient field.
* `algebraicIndependent_of_relations`: if `𝒟^{[a]} f_S` are independent and every `f_{S,i}`
  differing from `f_{Y,i}` satisfies a polynomial relation `D f_{S,i} + q_D = ∑ A_j f_{Y,j} + q_S`
  with `D, A_i ≠ 0` (other changed indices not involved), then `𝒟^{[a]} f_Y` are independent.
* `functional_block`: the basis change inside one rank block.
-/

namespace DenisAxSchanuel.PhaseBExchange

open scoped RatFunc

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K]


theorem ex_hasseT_zero_aux (f : PowerSeries K) : hasseT 0 f = f := by
  ext b; simp

theorem ex_hasseT_add_aux (a : ℕ) (f g : PowerSeries K) :
    hasseT a (f + g) = hasseT a f + hasseT a g := by
  ext b; simp [mul_add]

theorem ex_hasseT_poly_coe_aux (b : ℕ) (p : Polynomial K) :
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

theorem ex_H_poly_scalar (q : Polynomial K) :
    HahnSeries.ofPowerSeries ℤ K (q : PowerSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K)
        (algebraMap (Polynomial K) (RatFunc K) q) := by
  rw [← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  rfl

theorem ex_H_poly_mem (T : Subalgebra (RatFunc K) (LaurentSeries K))
    (p : Polynomial K) :
    HahnSeries.ofPowerSeries ℤ K (p : PowerSeries K) ∈ T := by
  rw [ex_H_poly_scalar]
  exact Subalgebra.algebraMap_mem T _

/-- Modulo lower derivatives, `hasseT r (A f)` is `A * hasseT r f`. -/
theorem ex_hasseT_mul_sub_mem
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
    rw [ex_hasseT_zero_aux, ex_H_poly_scalar]
  rw [hterm0, add_sub_cancel_right]
  refine T.sum_mem fun i hi => ?_
  rw [Finset.mem_range] at hi
  refine T.mul_mem ?_ (hf (r - (i + 1)) (by omega))
  obtain ⟨q, hq⟩ := ex_hasseT_poly_coe_aux (i + 1) A
  rw [hq]
  exact ex_H_poly_mem T q

theorem ex_hasseT_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ℕ)
    (f : ι → PowerSeries K) :
    hasseT a (∑ i ∈ s, f i) = ∑ i ∈ s, hasseT a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasseT]; ext b; simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ex_hasseT_add_aux, ih]

/-- A polynomial relation yields a relation among leading Hasse derivatives modulo lower order terms. -/
theorem ex_relation_mod_subalgebra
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
  rw [ex_hasseT_add_aux, ex_hasseT_add_aux, ex_hasseT_sum_aux] at hstep
  have hstepH : X + QD = Y + QS := by
    have hmap := congrArg H hstep
    simpa [H, X, Y, QD, QS, map_add, map_sum] using hmap
  have hDmem : X - leadπ ∈ T := by
    simpa [H, X, leadπ, scD] using ex_hasseT_mul_sub_mem T r D fπ hπ
  have hAmem : ∀ i, H (hasseT r ((A i : PowerSeries K) * f i)) -
      scA i * H (hasseT r (f i)) ∈ T := fun i => by
    simpa [H, scA] using ex_hasseT_mul_sub_mem T r (A i) (f i) (hf i)
  have hQDmem : QD ∈ T := by
    obtain ⟨q, hq⟩ := ex_hasseT_poly_coe_aux r qD
    have hq' : QD = H (q : PowerSeries K) := by
      simp [QD, H, hq]
    rw [hq']
    exact ex_H_poly_mem T q
  have hQSmem : QS ∈ T := by
    obtain ⟨q, hq⟩ := ex_hasseT_poly_coe_aux r qS
    have hq' : QS = H (q : PowerSeries K) := by
      simp [QS, H, hq]
    rw [hq']
    exact ex_H_poly_mem T q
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

/-- If `S` and `Y` generate the same `L`-subalgebra and `S` is independent, then `Y` is independent. -/
theorem ex_algebraicIndependent_of_subalgebra_span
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

theorem ex_poly_scalar_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) p) ≠ 0 := by
  intro h0
  have h1 : algebraMap (Polynomial K) (RatFunc K) p = 0 :=
    RingHom.injective (algebraMap (RatFunc K) (LaurentSeries K)) (by simpa using h0)
  exact hp (IsFractionRing.injective (Polynomial K) (RatFunc K) (by simpa using h1))

/-- Membership of a scalar multiple by a nonzero rational function implies membership. -/
theorem ex_mem_of_poly_scalar_mul_mem
    (T : Subalgebra (RatFunc K) (LaurentSeries K))
    {p : Polynomial K} (hp : p ≠ 0) {x : LaurentSeries K}
    (hx : algebraMap (RatFunc K) (LaurentSeries K)
      (algebraMap (Polynomial K) (RatFunc K) p) * x ∈ T) : x ∈ T := by
  let r : RatFunc K := algebraMap (Polynomial K) (RatFunc K) p
  have hr : algebraMap (RatFunc K) (LaurentSeries K) r ≠ 0 := ex_poly_scalar_ne_zero hp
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
theorem ex_isolate_term_mem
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


/-- Exchange of generators: if the `𝒟^{[a]} f_{S,i}` are independent and each changed
`f_{S,i}` satisfies a relation `D f_{S,i} + q_D = ∑_j A_j f_{Y,j} + q_S` (`D, A_i ≠ 0`, no other
changed index involved), then the `𝒟^{[a]} f_{Y,i}` are independent. -/
theorem algebraicIndependent_of_relations {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (fS fY : ι → PowerSeries K)
    (hS : AlgebraicIndependent (RatFunc K) (fun ia : ι × Fin (N + 1) =>
      HahnSeries.ofPowerSeries ℤ K (hasseT ia.2.1 (fS ia.1))))
    (hrel : ∀ i, fS i ≠ fY i → ∃ (D : Polynomial K) (A : ι → Polynomial K) (qD qS : Polynomial K),
      D ≠ 0 ∧ A i ≠ 0 ∧ (∀ j, j ≠ i → fS j ≠ fY j → A j = 0) ∧
      (D : PowerSeries K) * fS i + (qD : PowerSeries K) =
        (∑ j, (A j : PowerSeries K) * fY j) + (qS : PowerSeries K)) :
    AlgebraicIndependent (RatFunc K) (fun ia : ι × Fin (N + 1) =>
      HahnSeries.ofPowerSeries ℤ K (hasseT ia.2.1 (fY ia.1))) := by
  classical
  set S : ι × Fin (N + 1) → LaurentSeries K := fun ia =>
    HahnSeries.ofPowerSeries ℤ K (hasseT ia.2.1 (fS ia.1)) with hSdef
  set Y : ι × Fin (N + 1) → LaurentSeries K := fun ia =>
    HahnSeries.ofPowerSeries ℤ K (hasseT ia.2.1 (fY ia.1)) with hYdef
  set TY := Algebra.adjoin (RatFunc K) (Set.range Y) with hTY
  set TS := Algebra.adjoin (RatFunc K) (Set.range S) with hTS
  have hYin : ∀ (i : ι) (b : ℕ) (hb : b < N + 1),
      HahnSeries.ofPowerSeries ℤ K (hasseT b (fY i)) ∈ TY := fun i b hb =>
    Algebra.subset_adjoin ⟨(i, ⟨b, hb⟩), rfl⟩
  have hSin : ∀ (i : ι) (b : ℕ) (hb : b < N + 1),
      HahnSeries.ofPowerSeries ℤ K (hasseT b (fS i)) ∈ TS := fun i b hb =>
    Algebra.subset_adjoin ⟨(i, ⟨b, hb⟩), rfl⟩
  have keyS : ∀ r, r < N + 1 → ∀ i, HahnSeries.ofPowerSeries ℤ K (hasseT r (fS i)) ∈ TY := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr i
      by_cases hi : fS i = fY i
      · rw [hi]; exact hYin i r hr
      · obtain ⟨D, A, qD, qS, hD, -, -, hrl⟩ := hrel i hi
        have hstep := ex_relation_mod_subalgebra TY r D A (fS i) fY qD qS hrl
          (fun b hb => ih b hb (by omega) i) (fun j b hb => hYin j b (by omega))
        have hsum : (∑ j, algebraMap (RatFunc K) (LaurentSeries K)
            (algebraMap (Polynomial K) (RatFunc K) (A j)) *
              HahnSeries.ofPowerSeries ℤ K (hasseT r (fY j))) ∈ TY :=
          TY.sum_mem fun j _ => TY.mul_mem (Subalgebra.algebraMap_mem TY _) (hYin j r hr)
        have h2 := TY.add_mem hstep hsum
        rw [sub_add_cancel] at h2
        exact ex_mem_of_poly_scalar_mul_mem TY hD h2
  have keyY : ∀ r, r < N + 1 → ∀ i, HahnSeries.ofPowerSeries ℤ K (hasseT r (fY i)) ∈ TS := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr i
      by_cases hi : fS i = fY i
      · rw [← hi]; exact hSin i r hr
      · obtain ⟨D, A, qD, qS, hD, hA, hA0, hrl⟩ := hrel i hi
        set f' : ι → PowerSeries K := fun j => if A j = 0 then 0 else fY j with hf'
        have hrl' : (D : PowerSeries K) * fS i + (qD : PowerSeries K) =
            (∑ j, (A j : PowerSeries K) * f' j) + (qS : PowerSeries K) := by
          rw [hrl]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : A j = 0
          · simp [hf', hj]
          · simp [hf', hj]
        have hf'mem : ∀ j b, b ≤ r → (j ≠ i ∨ b < r) →
            HahnSeries.ofPowerSeries ℤ K (hasseT b (f' j)) ∈ TS := by
          intro j b hb hjb
          by_cases hj : A j = 0
          · simp only [hf', hj, if_true]
            have : hasseT b (0 : PowerSeries K) = 0 := by ext; simp
            rw [this, map_zero]
            exact TS.zero_mem
          · simp only [hf', hj, if_false]
            by_cases hji : j = i
            · subst hji
              rcases hjb with h | h
              · exact absurd rfl h
              · exact ih b h (by omega) j
            · have : fS j = fY j := by
                by_contra hne
                exact hj (hA0 j hji hne)
              rw [← this]
              exact hSin j b (by omega)
        have hstep := ex_relation_mod_subalgebra TS r D A (fS i) f' qD qS hrl'
          (fun b hb => hSin i b (by omega)) (fun j b hb => hf'mem j b hb.le (Or.inr hb))
        have hiso := ex_isolate_term_mem TS i _ _ _ _
          (Subalgebra.algebraMap_mem TS _) (fun j => Subalgebra.algebraMap_mem TS _) hstep
          (hSin i r hr) (fun j hj => hf'mem j r le_rfl (Or.inl hj))
        have hfi : f' i = fY i := by simp [hf', hA]
        rw [hfi] at hiso
        exact ex_mem_of_poly_scalar_mul_mem TS hA hiso
  exact ex_algebraicIndependent_of_subalgebra_span S Y hS
    (fun ia => keyS ia.2.1 ia.2.2 ia.1) (fun ia => keyY ia.2.1 ia.2.2 ia.1)

section RankF

variable {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]

/-- `f` is additive for `C^{(ρ)}`. -/
theorem rk_fSeries_add (ρ : ℕ) (hρ : 0 < ρ) (x y : M) :
    (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries (x + y) =
      (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries x +
        (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries y := by
  letI : KinfAlg Fq M := CinfField.toKinfAlg (Fq := Fq) (K := M)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  obtain ⟨k, _, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  haveI : CharP M (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) M) (ringChar Fq)).mp hch
  set φ := carlitzRankData (Fq := Fq) (K := M) ρ hρ with hφ
  ext b
  simp only [map_add, DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst]
  obtain ⟨C, hC⟩ := φ.exists_growth_funCoeff b
  have hQ2 : 2 ≤ φ.Q0 := by
    have hcard2 : 2 ≤ Fintype.card Fq := by
      have := Fintype.one_lt_card (α := Fq)
      omega
    exact le_trans hcard2 (Nat.le_self_pow (Nat.ne_of_gt hρ) (Fintype.card Fq))
  have hs₁ := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := M) hQ2 φ.r_pos hC x
  have hs₂ := DrinfeldData.summable_addConst_of_growth (Fq := Fq) (K := M) hQ2 φ.r_pos hC y
  rw [← hs₁.tsum_add hs₂]
  congr 1; funext m
  have hQ0 : φ.Q0 = ringChar Fq ^ (k.1 * ρ) := by
    change Fintype.card Fq ^ ρ = _
    rw [hk, ← pow_mul]
    rfl
  rw [show (x + y) ^ φ.Q0 ^ m = x ^ φ.Q0 ^ m + y ^ φ.Q0 ^ m by
    rw [hQ0, ← pow_mul, add_pow_char_pow], mul_add]

theorem rk_fSeries_sum (ρ : ℕ) (hρ : 0 < ρ) {γ : Type*} (s : Finset γ) (x : γ → M) :
    (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries (∑ g ∈ s, x g) =
      ∑ g ∈ s, (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries (x g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 := rk_fSeries_add (Fq := Fq) ρ hρ (0 : M) 0
      simp only [add_zero] at h0
      simpa using h0
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, rk_fSeries_add, ih]

/-- `f_{ζ v} = ζ f_v` for `ζ ∈ 𝔽_{q^ρ}`. -/
theorem rk_fSeries_root_mul (ρ : ℕ) (hρ : 0 < ρ) (ζ : M) (hζ : ζ ^ (Fintype.card Fq ^ ρ) = ζ)
    (v : M) :
    (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries (ζ * v) =
      PowerSeries.C ζ * (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries v := by
  ext b
  simp only [PowerSeries.coeff_C_mul, DrinfeldData.fSeries, PowerSeries.coeff_mk, addConst]
  rw [← tsum_mul_left]
  congr 1; funext m
  have hpow : ζ ^ ((carlitzRankData (Fq := Fq) (K := M) ρ hρ).Q0 ^ m) = ζ := by
    change ζ ^ ((Fintype.card Fq ^ ρ) ^ m) = ζ
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, hζ]
  rw [mul_pow, hpow]; ring

/-- `f_{a(θ) v} = a(t) f_v + (polynomial)` for `a ∈ 𝔽_q[θ]`. -/
theorem rk_fSeries_poly_mul (ρ : ℕ) (hρ : 0 < ρ) (a : Polynomial Fq) (v : M) :
    ∃ P : Polynomial M,
      (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries
          (algebraMap (RatFunc Fq) M (algebraMap (Polynomial Fq) (RatFunc Fq) a) * v) =
        ((a.map ((algebraMap (RatFunc Fq) M).comp (algebraMap Fq (RatFunc Fq))) : Polynomial M) :
          PowerSeries M) * (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries v +
          (P : PowerSeries M) := by
  letI : KinfAlg Fq M := CinfField.toKinfAlg (Fq := Fq) (K := M)
  set φ := carlitzRankData (Fq := Fq) (K := M) ρ hρ with hφ
  set emb : Fq →+* M := (algebraMap (RatFunc Fq) M).comp (algebraMap Fq (RatFunc Fq)) with hemb
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨Pp + Pq, ?_⟩
    rw [map_add, map_add, add_mul, rk_fSeries_add, hPp, hPq, Polynomial.map_add,
      Polynomial.coe_add, Polynomial.coe_add]
    ring
  | monomial k b =>
    have hpow : ∀ (m : ℕ) (w : M), ∃ P : Polynomial M,
        φ.fSeries (theta Fq M ^ m * w) = (PowerSeries.X ^ m : PowerSeries M) * φ.fSeries w +
          (P : PowerSeries M) := fun m => by
      induction m with
      | zero => intro w; exact ⟨0, by simp⟩
      | succ m ih =>
        intro w
        obtain ⟨Pm, hPm⟩ := ih (theta Fq M * w)
        refine ⟨Polynomial.X ^ m * Polynomial.C (φ.expVal w) + Pm, ?_⟩
        rw [show theta Fq M ^ (m + 1) * w = theta Fq M ^ m * (theta Fq M * w) by ring, hPm,
          φ.fSeries_theta_mul w, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
          Polynomial.coe_X, Polynomial.coe_C]
        ring
    obtain ⟨Pk, hPk⟩ := hpow k v
    have hb : (emb b) ^ (Fintype.card Fq ^ ρ) = emb b := by
      rw [← map_pow, FiniteField.pow_card_pow]
    refine ⟨Polynomial.C (emb b) * Pk, ?_⟩
    have hval : algebraMap (RatFunc Fq) M (algebraMap (Polynomial Fq) (RatFunc Fq)
        (Polynomial.monomial k b)) = emb b * theta Fq M ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rfl
    rw [hval, show emb b * theta Fq M ^ k * v = emb b * (theta Fq M ^ k * v) by ring,
      rk_fSeries_root_mul ρ hρ (emb b) hb, hPk, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    ring

end RankF

/-- `k_ρ = k[𝔽_{q^ρ}]` is the `k`-span of the roots of `x^{q^ρ} = x`. -/
theorem carlitzKr_le_span {L : Type*} [Field L] [Algebra (RatFunc Fq) L] (ρ : ℕ) (hρ : 0 < ρ)
    {c : L} (hc : c ∈ carlitzKr Fq L ρ) :
    c ∈ Submodule.span (RatFunc Fq) {x : L | x ^ (Fintype.card Fq ^ ρ) = x} := by
  classical
  set S : Set L := {x : L | x ^ (Fintype.card Fq ^ ρ) = x} with hS
  have hN : 1 < Fintype.card Fq ^ ρ := lt_of_lt_of_le Fintype.one_lt_card (Nat.le_self_pow hρ.ne' _)
  have halg : ∀ x ∈ S, IsAlgebraic (RatFunc Fq) x := by
    intro x hx
    refine ⟨Polynomial.X ^ (Fintype.card Fq ^ ρ) - Polynomial.X,
      Polynomial.X_pow_sub_X_ne_zero hN, ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X]
    rw [hx.out, sub_self]
  let T : Submonoid L :=
    { carrier := S
      mul_mem' := fun {a b} ha hb => by
        simp only [hS, Set.mem_setOf_eq] at ha hb ⊢
        rw [mul_pow, ha, hb]
      one_mem' := by simp [hS] }
  have hcl : Submonoid.closure S ≤ T := Submonoid.closure_le.mpr (fun x hx => hx)
  have h1 : c ∈ (IntermediateField.adjoin (RatFunc Fq) S).toSubalgebra := hc
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at h1
  have h2 : c ∈ Subalgebra.toSubmodule (Algebra.adjoin (RatFunc Fq) S) := h1
  rw [Algebra.adjoin_eq_span] at h2
  exact Submodule.span_mono (fun x hx => hcl hx) h2

/-- The polynomial relation of the span case (`f_{c(θ)u} - c(t) f_u ∈ M[t]`, extended to
`c ∈ k_ρ = 𝔽_{q^ρ}(θ)`): if `π = ∑ c_i v_i` with `c_i ∈ k_ρ` and `c_{i₀} ≠ 0`, then
`D f_π + q_D = ∑ A_i f_{v_i} + q_S` with `D ≠ 0`, `A_{i₀} ≠ 0` in `M[t]`. Route: write
`d(θ) c_i = ∑_s a_{i,s}(θ) s` over the roots `s` of `x^{q^ρ} = x` (`k_ρ = k[𝔽_{q^ρ}]`), use
additivity of `f`, `f_{s v} = s f_v` and `f_{θ v} = t f_v + e(v)`; `A_i = ∑_s s a_{i,s}(t)`
and `A_{i₀}(θ) = d(θ) c_{i₀} ≠ 0`. -/
theorem fSeries_rank_relation {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M]
    [CinfField Fq M] (ρ : ℕ) (hρ : 0 < ρ) {β : Type*} [Fintype β] (π : M) (v : β → M)
    (c : β → M) (hc : ∀ i, c i ∈ carlitzKr Fq M ρ) (hπ : π = ∑ i, c i * v i) (i0 : β)
    (hc0 : c i0 ≠ 0) :
    ∃ (D : Polynomial M) (A : β → Polynomial M) (qD qS : Polynomial M), D ≠ 0 ∧ A i0 ≠ 0 ∧
      (D : PowerSeries M) * (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries π +
          (qD : PowerSeries M) =
        (∑ i, (A i : PowerSeries M) * (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries (v i)) +
          (qS : PowerSeries M) := by
  classical
  set φ := carlitzRankData (Fq := Fq) (K := M) ρ hρ with hφ
  set emb : Fq →+* M := (algebraMap (RatFunc Fq) M).comp (algebraMap Fq (RatFunc Fq)) with hemb
  let ev : Polynomial Fq → M := fun a =>
    algebraMap (RatFunc Fq) M (algebraMap (Polynomial Fq) (RatFunc Fq) a)
  have hev : ∀ a : Polynomial Fq, ev a = Polynomial.eval₂ emb (theta Fq M) a := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [ev, map_add] at hp hq ⊢; rw [hp, hq, Polynomial.eval₂_add]
    | monomial k b =>
      simp only [ev]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      rfl
  have hrep : ∀ i, ∃ (m : ℕ) (lam : Fin m → RatFunc Fq)
      (g : Fin m → {x : M | x ^ (Fintype.card Fq ^ ρ) = x}), ∑ k, lam k • (g k : M) = c i :=
    fun i => (Submodule.mem_span_set' (R := RatFunc Fq)).mp (carlitzKr_le_span ρ hρ (hc i))
  choose m lam g hg using hrep
  let den : (Σ i, Fin (m i)) → Polynomial Fq := fun p => RatFunc.denom (lam p.1 p.2)
  let d : Polynomial Fq := ∏ p, den p
  let a : (Σ i, Fin (m i)) → Polynomial Fq := fun p =>
    RatFunc.num (lam p.1 p.2) * ∏ p' ∈ Finset.univ.erase p, den p'
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => RatFunc.denom_ne_zero _)
  have hinjP : Function.Injective (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
    IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)
  have ha : ∀ p, algebraMap (Polynomial Fq) (RatFunc Fq) (a p) =
      lam p.1 p.2 * algebraMap (Polynomial Fq) (RatFunc Fq) d := by
    intro p
    have hden : algebraMap (Polynomial Fq) (RatFunc Fq) (den p) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap (Polynomial Fq) (RatFunc Fq))]
      exact fun h => RatFunc.denom_ne_zero _ (hinjP h)
    have hsplit : d = den p * ∏ p' ∈ Finset.univ.erase p, den p' :=
      (Finset.mul_prod_erase _ den (Finset.mem_univ p)).symm
    have hl : lam p.1 p.2 * algebraMap (Polynomial Fq) (RatFunc Fq) (den p) =
        algebraMap (Polynomial Fq) (RatFunc Fq) (RatFunc.num (lam p.1 p.2)) := by
      conv_lhs => rw [← RatFunc.num_div_denom (lam p.1 p.2)]
      exact div_mul_cancel₀ _ hden
    show algebraMap (Polynomial Fq) (RatFunc Fq)
      (RatFunc.num (lam p.1 p.2) * ∏ p' ∈ Finset.univ.erase p, den p') = _
    rw [hsplit, map_mul, map_mul, ← hl]
    ring
  have hevd : ev d ≠ 0 := by
    simp only [ev]
    rw [Ne, ← map_zero (algebraMap (RatFunc Fq) M), (algebraMap (RatFunc Fq) M).injective.eq_iff,
      ← map_zero (algebraMap (Polynomial Fq) (RatFunc Fq)), hinjP.eq_iff]
    exact hd
  have hca : ∀ i, ev d * c i = ∑ k, ev (a ⟨i, k⟩) * (g i k : M) := by
    intro i
    rw [← hg i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ev, ha, Algebra.smul_def, map_mul]
    ring
  have hkey : ev d * π = ∑ i, ∑ k, ev (a ⟨i, k⟩) * ((g i k : M) * v i) := by
    rw [hπ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hca i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨qD, hqD⟩ := rk_fSeries_poly_mul (Fq := Fq) ρ hρ d π
  choose P hP using fun (p : Σ i, Fin (m i)) =>
    rk_fSeries_poly_mul (Fq := Fq) ρ hρ (a p) ((g p.1 p.2 : M) * v p.1)
  let A : β → Polynomial M := fun i =>
    ∑ k, Polynomial.C (g i k : M) * (a ⟨i, k⟩).map emb
  refine ⟨d.map emb, A, qD, ∑ i, ∑ k, P ⟨i, k⟩, ?_, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff emb.injective).mpr hd
  · intro hA
    have h0 := congrArg (Polynomial.eval (theta Fq M)) hA
    simp only [A, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval_zero] at h0
    simp only [← hev] at h0
    have h1 : ev d * c i0 = 0 := by
      rw [hca i0, ← h0]
      exact Finset.sum_congr rfl fun k _ => by ring
    exact mul_ne_zero hevd hc0 h1
  · have hterm : ∀ i k, φ.fSeries (ev (a ⟨i, k⟩) * ((g i k : M) * v i)) =
        ((Polynomial.C (g i k : M) * (a ⟨i, k⟩).map emb : Polynomial M) : PowerSeries M) *
          φ.fSeries (v i) + (P ⟨i, k⟩ : PowerSeries M) := by
      intro i k
      rw [hP ⟨i, k⟩, rk_fSeries_root_mul ρ hρ _ (g i k).2, Polynomial.coe_mul, Polynomial.coe_C]
      ring
    have hcs : ∀ (F : Polynomial M), (F : PowerSeries M) = Polynomial.coeToPowerSeries.ringHom F :=
      fun F => (Polynomial.coeToPowerSeries.ringHom_apply (φ := F)).symm
    calc ((d.map emb : Polynomial M) : PowerSeries M) * φ.fSeries π + (qD : PowerSeries M)
        = φ.fSeries (ev d * π) := hqD.symm
      _ = φ.fSeries (∑ i, ∑ k, ev (a ⟨i, k⟩) * ((g i k : M) * v i)) := by rw [hkey]
      _ = ∑ i, ∑ k, φ.fSeries (ev (a ⟨i, k⟩) * ((g i k : M) * v i)) := by
          rw [rk_fSeries_sum]
          exact Finset.sum_congr rfl fun i _ => rk_fSeries_sum ρ hρ _ _
      _ = ∑ i, ∑ k, (((Polynomial.C (g i k : M) * (a ⟨i, k⟩).map emb : Polynomial M) :
            PowerSeries M) * φ.fSeries (v i) + (P ⟨i, k⟩ : PowerSeries M)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hterm i k
      _ = _ := by
          simp only [A, hcs, map_sum, Finset.sum_add_distrib, Finset.sum_mul]

/-- Basis change inside one rank block (`thm:functional`, last paragraph). Given a period `π` of
`C^{(ρ)}` and arguments `v` linearly independent over `k_ρ`, there is a list `π, w` linearly
independent over `k_ρ` and an injection `j` of the block into it such that every argument not
kept (`(π, w)_{j i} ≠ v_i`, at most one, replaced by `π`) satisfies a polynomial relation between
`f_{(π,w)_{j i}}` and the `f_{v_{i'}}` with `D, A_i ≠ 0`. -/
theorem functional_block {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [CinfField Fq M]
    (ρ : ℕ) (hρ : 0 < ρ) {β : Type*} [Fintype β] [DecidableEq β] (π : M)
    (hπ : π ≠ 0 ∧ (carlitzRankData (Fq := Fq) (K := M) ρ hρ).expVal π = 0) (v : β → M)
    (hv : LinearIndependent (carlitzKr Fq M ρ) v) :
    ∃ (n : ℕ) (w : Fin n → M) (j : β → Fin (n + 1)), Function.Injective j ∧
      LinearIndependent (carlitzKr Fq M ρ) (Fin.cons π w : Fin (n + 1) → M) ∧
      ∀ i, (Fin.cons π w : Fin (n + 1) → M) (j i) ≠ v i →
        ∃ (D : Polynomial M) (A : β → Polynomial M) (qD qS : Polynomial M),
          D ≠ 0 ∧ A i ≠ 0 ∧
          (∀ i', i' ≠ i → (Fin.cons π w : Fin (n + 1) → M) (j i') ≠ v i' → A i' = 0) ∧
          (D : PowerSeries M) * (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries
              ((Fin.cons π w : Fin (n + 1) → M) (j i)) + (qD : PowerSeries M) =
            (∑ i', (A i' : PowerSeries M) *
              (carlitzRankData (Fq := Fq) (K := M) ρ hρ).fSeries (v i')) +
              (qS : PowerSeries M) := by
  classical
  set E := carlitzKr Fq M ρ
  by_cases hmem : π ∈ Submodule.span E (Set.range v)
  · obtain ⟨c, hcsum⟩ := (Submodule.mem_span_range_iff_exists_fun (R := E) (v := v) (x := π)).mp hmem
    have hex : ∃ i0, c i0 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hπ.1
      rw [← hcsum]
      simp [h]
    obtain ⟨i0, hc0⟩ := hex
    let β' := {i : β // i ≠ i0}
    let n := Fintype.card β'
    let e : β' ≃ Fin n := Fintype.equivFin β'
    let w : Fin n → M := fun x => v (e.symm x).1
    let j : β → Fin (n + 1) := fun i => if h : i = i0 then 0 else (e ⟨i, h⟩).succ
    have hcons_ne : ∀ i, i ≠ i0 → (Fin.cons π w : Fin (n + 1) → M) (j i) = v i := by
      intro i hi
      simp only [j, dif_neg hi, Fin.cons_succ, w, Equiv.symm_apply_apply]
    refine ⟨n, w, j, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = i0 <;> by_cases hb : b = i0
      · rw [ha, hb]
      · simp only [j, dif_pos ha, dif_neg hb] at hab
        exact absurd hab.symm (Fin.succ_ne_zero _)
      · simp only [j, dif_neg ha, dif_pos hb] at hab
        exact absurd hab (Fin.succ_ne_zero _)
      · simp only [j, dif_neg ha, dif_neg hb] at hab
        have := e.injective (Fin.succ_injective _ hab)
        exact congrArg Subtype.val this
    · rw [linearIndependent_finCons]
      have hw : LinearIndependent E w :=
        (hv.comp (fun x : β' => x.1) Subtype.val_injective).comp e.symm e.symm.injective
      refine ⟨hw, fun hπmem => ?_⟩
      have hrange : Set.range w = v '' {i0}ᶜ := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨(e.symm y).1, (e.symm y).2, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨e ⟨i, hi⟩, by simp [w]⟩
      rw [hrange] at hπmem
      have hrest : (∑ i ∈ Finset.univ.erase i0, c i • v i) ∈ Submodule.span E (v '' {i0}ᶜ) :=
        Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩)
      have hterm : c i0 • v i0 ∈ Submodule.span E (v '' {i0}ᶜ) := by
        have hsplit : π = c i0 • v i0 + ∑ i ∈ Finset.univ.erase i0, c i • v i := by
          rw [← hcsum]
          exact (Finset.add_sum_erase _ (fun i => c i • v i) (Finset.mem_univ i0)).symm
        have : c i0 • v i0 = π - ∑ i ∈ Finset.univ.erase i0, c i • v i := by
          rw [hsplit]; abel
        rw [this]
        exact Submodule.sub_mem _ hπmem hrest
      have hv0 : v i0 ∈ Submodule.span E (v '' {i0}ᶜ) := by
        have := Submodule.smul_mem _ (c i0)⁻¹ hterm
        rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
      exact hv.notMem_span_image (s := {i0}ᶜ) (x := i0) (by simp) hv0
    · intro i hne
      have hi : i = i0 := by
        by_contra hi
        exact hne (hcons_ne i hi)
      subst hi
      have hπ' : π = ∑ i', ((c i' : E) : M) * v i' := by
        rw [← hcsum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rfl
      obtain ⟨D, A, qD, qS, hD, hA, hrel⟩ := fSeries_rank_relation (Fq := Fq) ρ hρ π v
        (fun i' => (c i' : M)) (fun i' => (c i').2) hπ' i (fun h => hc0 (Subtype.ext h))
      refine ⟨D, A, qD, qS, hD, hA, fun i' hi' hne' => absurd (hcons_ne i' hi') hne', ?_⟩
      have hj : (Fin.cons π w : Fin (n + 1) → M) (j i) = π := by
        simp [j]
      rw [hj]
      exact hrel
  · let n := Fintype.card β
    let e : β ≃ Fin n := Fintype.equivFin β
    let w : Fin n → M := fun x => v (e.symm x)
    refine ⟨n, w, fun i => (e i).succ, fun a b hab => e.injective (Fin.succ_injective _ hab), ?_, ?_⟩
    · rw [linearIndependent_finCons]
      refine ⟨hv.comp e.symm e.symm.injective, fun h => hmem ?_⟩
      have hrange : Set.range w = Set.range v := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩; exact ⟨e.symm y, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨e i, by simp [w]⟩
      rwa [hrange] at h
    · intro i hne
      exact absurd (by simp [w]) hne

end DenisAxSchanuel.PhaseBExchange
