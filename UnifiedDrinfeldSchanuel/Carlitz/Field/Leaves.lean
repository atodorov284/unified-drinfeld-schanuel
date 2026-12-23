module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Layer L1, wave 2: differentials in characteristic p (task L1.1a)

Goal document `goals/carlitz-ax-schanuel/README.md`, task L1.1a (ms §2, proof of Lemma
`differential`: "`ds₁ = 0` if and only if `s₁ ∈ K^p`").
-/

namespace CarlitzAxSchanuel.Field

/-- A **p-basis** of `K` (characteristic `p`): the monomials `t^e = ∏ᵢ tᵢ^{eᵢ}` with exponents
`eᵢ < p` form a basis of `K` over the subfield `K^p`. -/
def IsPBasis (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ} (t : Fin d → K) :
    Prop :=
  LinearIndependent (frobenius K p).fieldRange
      (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ)) ∧
    Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) = ⊤

/-- Helper for L1.1a-1a: the image of a perfect base field lies in `K^p`. -/
lemma algebraMap_mem_frobenius_fieldRange {C K : Type*} [Field C] [Field K] [Algebra C K]
    (p : ℕ) [Fact p.Prime] [CharP C p] [PerfectRing C p] [CharP K p] (c : C) :
    algebraMap C K c ∈ (frobenius K p).fieldRange := by
  obtain ⟨y, hy⟩ := surjective_frobenius C p c
  refine ⟨algebraMap C K y, ?_⟩
  rw [frobenius_def, ← map_pow, ← frobenius_def, hy]

/-- Helper for L1.1a-1a: division with remainder, `n = n % p + p * (n / p)`. -/
private lemma nat_eq_mod_add_div_mul (p n : ℕ) : n = n % p + p * (n / p) := by
  have := Nat.div_add_mod n p
  omega

/-- L1.1a-1a. Generators span over `K^p`: if `K = C(g₁,…,g_r)` with `C` perfect, then the
monomials `g^e` (`eᵢ < p`) span `K` over `K^p`. (`C ⊆ K^p`, and each `gᵢ` is a root of
`X^p − gᵢ^p ∈ K^p[X]`, so `K = K^p[g]`.) -/
theorem span_monomials_eq_top {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ)
    [Fact p.Prime] [CharP C p] [PerfectRing C p] [CharP K p] {r : ℕ} (g : Fin r → K)
    (hg : IntermediateField.adjoin C (Set.range g) = ⊤) :
    Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin r → Fin p => ∏ i, g i ^ (e i : ℕ))) = ⊤ := by
  classical
  let R : Subfield K := (frobenius K p).fieldRange
  let mono : (Fin r → Fin p) → K := fun e => ∏ i, g i ^ (e i : ℕ)
  let S : Submodule R K := Submodule.span R (Set.range mono)
  have hR_le_S : ∀ x : K, x ∈ R → x ∈ S := by
    intro x hx
    have hmem : algebraMap R K ⟨x, hx⟩ ∈ S := by
      have h1 : (1 : K) ∈ S := by
        apply Submodule.subset_span
        refine ⟨fun _ => ⟨0, (Fact.out : p.Prime).pos⟩, ?_⟩
        simp [mono]
      have := S.smul_mem (⟨x, hx⟩ : R) h1
      simpa [Algebra.smul_def] using this
    rw [show algebraMap R K ⟨x, hx⟩ = x from rfl] at hmem
    exact hmem
  have h1 : (1 : K) ∈ S := by
    apply Submodule.subset_span
    refine ⟨fun _ => ⟨0, (Fact.out : p.Prime).pos⟩, ?_⟩
    simp [mono]
  -- multiplication of monomials
  have hmul_mono : ∀ e f : Fin r → Fin p, mono e * mono f ∈ S := by
    intro e f
    let h : Fin r → Fin p := fun i => ⟨((e i : ℕ) + (f i : ℕ)) % p,
      Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
    let q : Fin r → ℕ := fun i => ((e i : ℕ) + (f i : ℕ)) / p
    let rFactor : K := ∏ i, (g i ^ p) ^ (q i)
    have hrFactor_mem : rFactor ∈ R := by
      apply Subfield.prod_mem
      intro i _
      apply R.pow_mem
      rw [RingHom.mem_fieldRange]
      exact ⟨g i, by rw [frobenius_def]⟩
    have heq : mono e * mono f = mono h * rFactor := by
      simp only [mono, rFactor]
      rw [← Finset.prod_mul_distrib]
      have step : ∀ i, g i ^ (e i : ℕ) * g i ^ (f i : ℕ) =
          g i ^ (h i : ℕ) * (g i ^ p) ^ (q i) := by
        intro i
        rw [← pow_add]
        have hdm : (e i : ℕ) + (f i : ℕ) =
            ((e i : ℕ) + (f i : ℕ)) % p + p * (((e i : ℕ) + (f i : ℕ)) / p) :=
          nat_eq_mod_add_div_mul p _
        rw [hdm, pow_add, pow_mul]
      rw [Finset.prod_congr rfl (fun i _ => step i)]
      rw [Finset.prod_mul_distrib]
    rw [heq, mul_comm]
    have hmono_mem : mono h ∈ S := Submodule.subset_span ⟨h, rfl⟩
    have hsm : (⟨rFactor, hrFactor_mem⟩ : R) • mono h ∈ S :=
      S.smul_mem (⟨rFactor, hrFactor_mem⟩ : R) hmono_mem
    rw [Algebra.smul_def] at hsm
    rw [show algebraMap R K ⟨rFactor, hrFactor_mem⟩ = rFactor from rfl] at hsm
    exact hsm
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro a ha
      obtain ⟨e, rfl⟩ := ha
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro b hb
        obtain ⟨f, rfl⟩ := hb
        exact hmul_mono e f
      · simp
      · intro y1 y2 hy1 hy2 h1 h2
        rw [mul_add]
        exact S.add_mem h1 h2
      · intro c y hy h
        rw [mul_smul_comm]
        exact S.smul_mem c h
    · intro y hy
      simp
    · intro x1 x2 hx1 hx2 h1 h2 y hy
      rw [add_mul]
      exact S.add_mem (h1 y hy) (h2 y hy)
    · intro c x hx h y hy
      rw [smul_mul_assoc]
      exact S.smul_mem c (h y hy)
  have hgi : ∀ i, g i ∈ S := by
    intro i
    let e : Fin r → Fin p := fun j =>
      if j = i then ⟨1, (Fact.out : p.Prime).one_lt⟩ else ⟨0, (Fact.out : p.Prime).pos⟩
    have hmono : mono e = g i := by
      simp only [mono, e]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [← hmono]
    exact Submodule.subset_span ⟨e, rfl⟩
  have hRalg : ∀ x : R, algebraMap R K x ∈ S := by
    intro x
    exact hR_le_S _ x.2
  let T : Subalgebra R K :=
    { carrier := S
      mul_mem' := fun {x y} hx hy => hmul x hx y hy
      one_mem' := h1
      add_mem' := fun {x y} hx hy => S.add_mem hx hy
      zero_mem' := S.zero_mem
      algebraMap_mem' := hRalg }
  haveI : Module.Finite R T := by
    have hfin : (Set.range mono).Finite := Set.finite_range mono
    have := Module.Finite.span_of_finite R hfin
    exact this
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    have hintT : IsIntegral R (⟨x, hx⟩ : T) := IsIntegral.of_finite R _
    have hint : IsIntegral R x := by
      have hmap : IsIntegral R ((Subalgebra.val T) ⟨x, hx⟩) :=
        IsIntegral.map (Subalgebra.val T) hintT
      simpa using hmap
    exact hint.inv_mem (A := T) hx
  have hCalg : ∀ c : C, algebraMap C K c ∈ S := by
    intro c
    exact hR_le_S _ (algebraMap_mem_frobenius_fieldRange p c)
  let TC : Subalgebra C K :=
    { carrier := S
      mul_mem' := fun {x y} hx hy => hmul x hx y hy
      one_mem' := h1
      add_mem' := fun {x y} hx hy => S.add_mem hx hy
      zero_mem' := S.zero_mem
      algebraMap_mem' := hCalg }
  let I : IntermediateField C K := TC.toIntermediateField hinv
  have hI : IntermediateField.adjoin C (Set.range g) ≤ I := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨i, rfl⟩
    exact hgi i
  rw [hg] at hI
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hxI : x ∈ I := hI IntermediateField.mem_top
  exact hxI

-- Helpers from CarlitzQuill's draft (rescued and completed by claude-formal).
/-- Multiply two bounded-exponent monomials, reducing exponents modulo `p`. -/
private theorem boundedMonomial_mul {F K : Type*} [Field F] [Field K] [Algebra F K]
    {r p : ℕ} (hp : 0 < p) (g : Fin r → K)
    (hg : ∀ i, ∃ a : F, algebraMap F K a = g i ^ p)
    (e f : Fin r → Fin p) :
    (∏ i, g i ^ (e i : ℕ)) * (∏ i, g i ^ (f i : ℕ)) =
      algebraMap F K (∏ i, (Classical.choose (hg i)) ^ (((e i : ℕ) + (f i : ℕ)) / p)) *
        ∏ i, g i ^ ((⟨((e i : ℕ) + (f i : ℕ)) % p, Nat.mod_lt _ hp⟩ : Fin p) : ℕ) := by
  classical
  let c : Fin r → F := fun i => Classical.choose (hg i)
  have hc : ∀ i, algebraMap F K (c i) = g i ^ p := fun i => Classical.choose_spec (hg i)
  calc
    (∏ i, g i ^ (e i : ℕ)) * (∏ i, g i ^ (f i : ℕ))
        = ∏ i, (g i ^ (e i : ℕ) * g i ^ (f i : ℕ)) := by rw [Finset.prod_mul_distrib]
    _ = ∏ i, ((g i ^ p) ^ (((e i : ℕ) + (f i : ℕ)) / p) *
          g i ^ (((e i : ℕ) + (f i : ℕ)) % p)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hdiv := (Nat.div_add_mod ((e i : ℕ) + (f i : ℕ)) p).symm
        calc
          g i ^ (e i : ℕ) * g i ^ (f i : ℕ) =
              g i ^ ((e i : ℕ) + (f i : ℕ)) := by rw [← pow_add]
          _ = g i ^ (p * (((e i : ℕ) + (f i : ℕ)) / p) +
              (((e i : ℕ) + (f i : ℕ)) % p)) := by
            congr 1
          _ = (g i ^ p) ^ (((e i : ℕ) + (f i : ℕ)) / p) *
              g i ^ (((e i : ℕ) + (f i : ℕ)) % p) := by rw [pow_add, pow_mul]
    _ = (∏ i, (g i ^ p) ^ (((e i : ℕ) + (f i : ℕ)) / p)) *
          ∏ i, g i ^ (((e i : ℕ) + (f i : ℕ)) % p) := by rw [Finset.prod_mul_distrib]
    _ = algebraMap F K (∏ i, c i ^ (((e i : ℕ) + (f i : ℕ)) / p)) *
          ∏ i, g i ^ (((e i : ℕ) + (f i : ℕ)) % p) := by
        congr 1
        simp_rw [map_prod, map_pow, hc]
    _ = algebraMap F K (∏ i, c i ^ (((e i : ℕ) + (f i : ℕ)) / p)) *
          ∏ i, g i ^ ((⟨((e i : ℕ) + (f i : ℕ)) % p, Nat.mod_lt _ hp⟩ : Fin p) : ℕ) := by
        rfl


theorem span_monomials_of_field_generators {F K : Type*} [Field F] [Field K]
    [Algebra F K] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] {r : ℕ}
    (g : Fin r → K) (hgpow : ∀ i, ∃ a : F, algebraMap F K a = g i ^ p)
    (hgen : IntermediateField.adjoin F (Set.range g) = ⊤) :
    Submodule.span F
      (Set.range (fun e : Fin r → Fin p => ∏ i, g i ^ (e i : ℕ))) = ⊤ := by
  classical
  let mon : (Fin r → Fin p) → K := fun e => ∏ i, g i ^ (e i : ℕ)
  let M : Submodule F K := Submodule.span F (Set.range mon)
  have hone : (1 : K) ∈ M := by
    apply Submodule.subset_span
    refine ⟨fun _ => 0, ?_⟩
    simp [mon]
  have hmonMul : ∀ e f, mon e * mon f ∈ M := by
    intro e f
    rw [boundedMonomial_mul (p := p) (Fact.out : Nat.Prime p).pos g hgpow e f]
    simpa [Algebra.smul_def] using
      (M.smul_mem (∏ i, (Classical.choose (hgpow i)) ^ (((e i : ℕ) + (f i : ℕ)) / p))
        (Submodule.subset_span ⟨
          fun i => ⟨((e i : ℕ) + (f i : ℕ)) % p,
            Nat.mod_lt _ (Fact.out : Nat.Prime p).pos⟩, rfl⟩))
  have hmul : M * M ≤ M := by
    change Submodule.span F (Set.range mon) * Submodule.span F (Set.range mon) ≤ M
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨e, rfl⟩, y, ⟨f, rfl⟩, rfl⟩
    exact hmonMul e f
  have hgens : Set.range g ⊆ M := by
    intro x hx
    rcases hx with ⟨i, rfl⟩
    apply Submodule.subset_span
    let e : Fin r → Fin p := fun j => if j = i then ⟨1, (Fact.out : Nat.Prime p).one_lt⟩ else 0
    refine ⟨e, ?_⟩
    have heVal : ∀ j, (e j : ℕ) = if j = i then 1 else 0 := by
      intro j
      dsimp [e]
      split_ifs with h
      · subst j
        rfl
      · rfl
    simp_rw [mon, heVal]
    simp [Finset.prod_ite_eq]
  let A : Subalgebra F K :=
    M.toSubalgebra hone (fun x y hx hy => hmul (Submodule.mul_mem_mul hx hy))
  letI finiteM : FiniteDimensional F M :=
    FiniteDimensional.span_of_finite F (Set.finite_range mon)
  letI finiteA : FiniteDimensional F A := by
    change FiniteDimensional F M
    exact finiteM
  letI fieldA : Field A := fieldOfFiniteDimensional F A
  let AF : IntermediateField F K := A.toIntermediateField' (Field.toIsField A)
  have hAgen : Set.range g ⊆ AF := by
    intro x hx
    have hxM : x ∈ M := hgens hx
    change x ∈ A
    simpa [A] using hxM
  have hle : IntermediateField.adjoin F (Set.range g) ≤ AF :=
    IntermediateField.adjoin_le_iff.mpr hAgen
  have hAF : AF = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact hle
  have hA : A = ⊤ := by
    calc
      A = AF.toSubalgebra :=
        (toSubalgebra_toIntermediateField' A (Field.toIsField A)).symm
      _ = (⊤ : IntermediateField F K).toSubalgebra := congrArg IntermediateField.toSubalgebra hAF
      _ = ⊤ := by simp
  have hM : M = ⊤ := by
    simpa [A] using congrArg Subalgebra.toSubmodule hA
  change M = ⊤
  exact hM

/-- In a height-one purely inseparable extension, an element outside the base
has minimal polynomial of degree `p`. -/
private theorem minpoly_natDegree_eq_prime_of_pow_mem {E K : Type*} [Field E] [Field K]
    [Algebra E K] (p : ℕ) [Fact p.Prime] [CharP E p] [IsPurelyInseparable E K]
    (x : K) (hxp : x ^ p ∈ (algebraMap E K).range)
    (hx : x ∉ (algebraMap E K).range) : (minpoly E x).natDegree = p := by
  letI expE : ExpChar E p := .prime (Fact.out : Nat.Prime p)
  have he : IsPurelyInseparable.elemExponent E x ≤ 1 :=
    IsPurelyInseparable.elemExponent_le_of_pow_mem' p (by simpa using hxp)
  have hne : IsPurelyInseparable.elemExponent E x ≠ 0 := by
    intro hzero
    apply hx
    refine ⟨IsPurelyInseparable.elemReduct E x, ?_⟩
    have hred := IsPurelyInseparable.algebraMap_elemReduct_eq' E p x
    rw [hzero] at hred
    simpa using hred
  have heq : IsPurelyInseparable.elemExponent E x = 1 := by omega
  rw [IsPurelyInseparable.minpoly_natDegree_eq' E p x, heq, pow_one]

/-- A set of irredundant exponent-one generators gives a tower of degree-`p`
simple extensions. -/
private theorem finrank_adjoin_image_eq_pow {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] (t : ι → K)
    (hpow : ∀ x : K, ∃ a : F, algebraMap F K a = x ^ p)
    (hnot : ∀ i, t i ∉ IntermediateField.adjoin F
      (t '' {j | j ≠ i})) :
    ∀ s : Finset ι,
      FiniteDimensional F (IntermediateField.adjoin F (t '' (s : Set ι))) ∧
      Module.finrank F (IntermediateField.adjoin F (t '' (s : Set ι))) = p ^ s.card := by
  classical
  letI expF : ExpChar F p := .prime (Fact.out : Nat.Prime p)
  letI pureFK : IsPurelyInseparable F K :=
    (isPurelyInseparable_iff_pow_mem F p).2 fun x => by
      obtain ⟨a, ha⟩ := hpow x
      exact ⟨1, ⟨a, by simpa using ha⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]
      exact ⟨inferInstance, by simp⟩
  | @insert i s his ih =>
      let E : IntermediateField F K := IntermediateField.adjoin F (t '' (s : Set ι))
      have hsubset : t '' (s : Set ι) ⊆ t '' {j | j ≠ i} := by
        intro x hx
        rcases hx with ⟨j, hj, rfl⟩
        refine ⟨j, ?_, rfl⟩
        intro hji
        exact his (hji ▸ hj)
      have hnotE : t i ∉ E := by
        intro hx
        have hle : E ≤ IntermediateField.adjoin F (t '' {j | j ≠ i}) :=
          IntermediateField.adjoin_le_iff.mpr
            (hsubset.trans (IntermediateField.subset_adjoin F (t '' {j | j ≠ i})))
        exact hnot i (hle hx)
      obtain ⟨a, ha⟩ := hpow (t i)
      have hpowE : (t i) ^ p ∈ E := by
        rw [← ha]
        exact E.algebraMap_mem a
      have hnotRange : t i ∉ (algebraMap E K).range := by
        intro hx
        rcases hx with ⟨a, ha'⟩
        apply hnotE
        rw [← ha']
        exact a.2
      letI pureEK : IsPurelyInseparable E K := IsPurelyInseparable.tower_top F E K
      have hpowRange : (t i) ^ p ∈ (algebraMap E K).range := by
        exact ⟨algebraMap F E a, by
          change algebraMap F K a = (t i) ^ p
          exact ha⟩
      have hdeg : (minpoly E (t i)).natDegree = p :=
        minpoly_natDegree_eq_prime_of_pow_mem p (t i) hpowRange hnotRange
      have hxInt : IsIntegral E (t i) := IsPurelyInseparable.isIntegral' E (t i)
      let Q : IntermediateField E K := IntermediateField.adjoin E {t i}
      have hsimple : Module.finrank E Q = p := by
        rw [IntermediateField.adjoin.finrank hxInt, hdeg]
      let E' : IntermediateField F K := IntermediateField.adjoin F
        (t '' (insert i s : Set ι))
      have hE' : E' = Q.restrictScalars F := by
        change IntermediateField.adjoin F (t '' (insert i s : Set ι)) =
          Q.restrictScalars F
        rw [Set.image_insert_eq]
        simpa [Set.union_comm] using
          (IntermediateField.adjoin_adjoin_left F (t '' (s : Set ι)) {t i}).symm
      obtain ⟨ihFin, ihRank⟩ := ih
      letI finE : FiniteDimensional F E := by simpa [E] using ihFin
      letI finQ : FiniteDimensional E Q := IntermediateField.adjoin.finiteDimensional hxInt
      letI finQE : FiniteDimensional F Q := Module.Finite.trans E Q
      have hRank : Module.finrank F E' = p ^ (s.card + 1) := by
        rw [hE']
        have hTower := Module.finrank_mul_finrank F E Q
        calc
          Module.finrank F (Q.restrictScalars F) = Module.finrank F Q := by rfl
          _ = Module.finrank F E * Module.finrank E Q := hTower.symm
          _ = p ^ s.card * p := by rw [ihRank, hsimple]
          _ = p ^ (s.card + 1) := by rw [pow_succ]
      rw [Finset.coe_insert]
      refine ⟨?_, ?_⟩
      · change FiniteDimensional F E'
        rw [hE']
        exact finQE
      · change Module.finrank F E' = _
        rw [hRank, Finset.card_insert_of_notMem his]


/-- L1.1a-1b. A spanning family of minimal length is a p-basis: if the monomials of `t` span `K`
over `K^p`, and no family of smaller length does, then they are linearly independent.
(Tower `K^p ⊆ K^p(t₁) ⊆ …`: each step has degree `1` or `p`; minimality excludes `1`, so
`[K:K^p] = p^d` equals the number of monomials.) -/
theorem linearIndependent_monomials_of_minimal {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {d : ℕ} (t : Fin d → K)
    (hspan : Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) = ⊤)
    (hmin : ∀ d' < d, ∀ t' : Fin d' → K, Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin d' → Fin p => ∏ i, t' i ^ (e i : ℕ))) ≠ ⊤) :
    LinearIndependent (frobenius K p).fieldRange
      (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ)) := by
  classical
  let mon : (Fin d → Fin p) → K := fun e => ∏ i, t i ^ (e i : ℕ)
  let F : Subfield K := (frobenius K p).fieldRange
  have hgpow : ∀ i, ∃ a : F, algebraMap F K a = t i ^ p := by
    intro i
    refine ⟨⟨t i ^ p, ?_⟩, rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨t i, rfl⟩
  have hgen : IntermediateField.adjoin F (Set.range t) = ⊤ := by
    have hle : Submodule.span F
        (Set.range fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ)) ≤
        (IntermediateField.adjoin F (Set.range t)).toSubalgebra.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, rfl⟩
      change (∏ i, t i ^ (e i : ℕ)) ∈
        (IntermediateField.adjoin F (Set.range t)).toSubfield
      apply (IntermediateField.adjoin F (Set.range t)).toSubfield.prod_mem
      intro i hi
      exact pow_mem (IntermediateField.subset_adjoin F (Set.range t) ⟨i, rfl⟩) _
    have htop : (⊤ : Submodule F K) ≤
        (IntermediateField.adjoin F (Set.range t)).toSubalgebra.toSubmodule := by
      rw [← hspan]
      exact hle
    apply IntermediateField.toSubalgebra_inj.mp
    apply Subalgebra.toSubmodule_injective
    exact le_antisymm le_top htop
  cases d with
  | zero =>
      rw [linearIndependent_unique_iff]
      simp [mon]
  | succ n =>
      have hnot : ∀ i : Fin (n + 1),
          t i ∉ IntermediateField.adjoin F
            (Set.range fun j : Fin n => t (i.succAbove j)) := by
        intro i hi
        let u : Fin n → K := fun j => t (i.succAbove j)
        have hgenU : IntermediateField.adjoin F (Set.range u) = ⊤ := by
          apply top_unique
          have hle : IntermediateField.adjoin F (Set.range t) ≤
              IntermediateField.adjoin F (Set.range u) :=
            IntermediateField.adjoin_le_iff.mpr (by
              intro x hx
              rcases hx with ⟨j, rfl⟩
              by_cases hj : j = i
              · subst j
                exact hi
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
                exact IntermediateField.subset_adjoin F (Set.range u) ⟨k, rfl⟩)
          rw [hgen] at hle
          exact hle
        have hspanU := span_monomials_of_field_generators p u
          (fun j => hgpow (i.succAbove j)) hgenU
        exact hmin n (Nat.lt_succ_self n) u hspanU
      -- Completion by claude-formal: tower degree p^(n+1), then spanning + card = finrank.
      have charF : CharP F p := Subfield.charP F p
      have hnot' : ∀ i : Fin (n + 1), t i ∉ IntermediateField.adjoin F (t '' {j | j ≠ i}) := by
        intro i
        have hs : t '' {j | j ≠ i} = Set.range fun j : Fin n => t (i.succAbove j) := by
          rw [show {j | j ≠ i} = Set.range i.succAbove by
            rw [Fin.range_succAbove]; ext j; simp, ← Set.range_comp]
          rfl
        rw [hs]; exact hnot i
      have hpow' : ∀ x : K, ∃ a : F, algebraMap F K a = x ^ p := fun x =>
        ⟨⟨x ^ p, RingHom.mem_fieldRange.mpr ⟨x, rfl⟩⟩, rfl⟩
      obtain ⟨_, hrank⟩ := finrank_adjoin_image_eq_pow p t hpow' hnot' Finset.univ
      have huniv : IntermediateField.adjoin F (t '' ((Finset.univ : Finset (Fin (n + 1))) : Set _))
          = ⊤ := by
        rw [Finset.coe_univ, Set.image_univ]; exact hgen
      rw [huniv, IntermediateField.finrank_top', Finset.card_univ, Fintype.card_fin] at hrank
      refine linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan]) ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hrank]
/-- L1.1a-1. A finitely generated extension of a perfect field has a finite p-basis.

Route (now split): L1.1a-1a gives a spanning family; take one of minimal length (`Nat.find`) and apply L1.1a-1b. Original sketch: `K = K^p(g₁,…,g_r)`, because `C ⊆ K^p` and the `gᵢ` generate. A minimal subfamily
`t ⊆ g` with `K = K^p(t)` works. Each step of the tower `K^p ⊆ K^p(t₁) ⊆ …` has degree `p` (it is
adjoining a root of `X^p − tᵢ^p`, and minimality excludes degree 1), so the monomials form a
basis. -/
theorem exists_pBasis {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ) [Fact p.Prime]
    [CharP C p] [PerfectRing C p] [CharP K p] (hfg : (⊤ : IntermediateField C K).FG) :
    ∃ (d : ℕ) (t : Fin d → K), IsPBasis K p t := by
  classical
  obtain ⟨S, hS⟩ := hfg
  let g : Fin S.card → K := fun i => (S.equivFin.symm i : K)
  have hrange : Set.range g = (S : Set K) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp [g]⟩
  have hg : IntermediateField.adjoin C (Set.range g) = ⊤ := by rw [hrange]; exact hS
  have hex : ∃ d, ∃ t : Fin d → K, Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) = ⊤ :=
    ⟨_, g, span_monomials_eq_top p g hg⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, t, linearIndependent_monomials_of_minimal p t ht ?_, ht⟩
  intro d' hd' t' ht'
  exact Nat.find_min hex hd' ⟨t', ht'⟩

/-- L1.1a-2a. **`d/dX` descends to `E[X]/(X^p − a)`.** In characteristic `p`, for any `a ∈ E` there is
an `E`-derivation of `AdjoinRoot (X^p − C a)` sending the root to `1`. (`d/dX (X^p − a) = 0`, so
`Polynomial.derivative` preserves the ideal; Mathlib's `Derivation` on `E[X]` is
`Polynomial.derivative'`/`mkDerivation`.) -/
theorem exists_derivation_adjoinRoot_X_pow_sub_C {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]
    [CharP E p] (a : E) :
    ∃ D : Derivation E (AdjoinRoot (Polynomial.X ^ p - Polynomial.C a))
        (AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)),
      D (AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C a)) = 1 := by
  set f : Polynomial E := Polynomial.X ^ p - Polynomial.C a with hf
  set A := AdjoinRoot f with hA
  let x : TrivSqZeroExt A A := TrivSqZeroExt.inl (AdjoinRoot.root f) + TrivSqZeroExt.inr 1
  have hx : Polynomial.aeval x f = 0 := by
    have hroot : AdjoinRoot.root f ^ p = algebraMap E A a := by
      have := AdjoinRoot.eval₂_root f
      rw [AdjoinRoot.algebraMap_eq]
      simpa [hf, sub_eq_zero] using this
    simp only [hf, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    apply TrivSqZeroExt.ext
    · simp [x, TrivSqZeroExt.fst_pow, hroot, TrivSqZeroExt.algebraMap_eq_inl']
    · rw [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_pow_of_smul_comm]
      · have hp0 : ((p : ℕ) : A) = 0 := by
          rw [← map_natCast (algebraMap E A), CharP.cast_eq_zero, map_zero]
        simp [x, hp0, TrivSqZeroExt.algebraMap_eq_inl']
      · simp [x]
  let ψ : A →ₐ[E] TrivSqZeroExt A A := AdjoinRoot.liftAlgHom f (Algebra.ofId E _) x hx
  have hfst : ∀ r, (ψ r).fst = r := by
    intro r
    have : (TrivSqZeroExt.fstHom E A A).comp ψ = AlgHom.id E A := by
      apply AdjoinRoot.algHom_ext
      simp [ψ, x]; rfl
    exact congrArg (fun g => g r) (congrArg DFunLike.coe this)
  refine ⟨{ toFun := fun r => (ψ r).snd
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_⟩
  · intro u v; simp
  · intro c u; simp
  · simp
  · intro u v
    show (ψ (u * v)).snd = u * (ψ v).snd + v * (ψ u).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  · have : ψ (AdjoinRoot.root f) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
    simp [this, x]


/-- L1.1a-2b. **A p-basis element is not in the field of the others.** With `F = K^p`,
`tᵢ ∉ F(tⱼ : j ≠ i)` (from linear independence of the monomials: an expression of `tᵢ` would give
a nontrivial relation). -/
theorem pBasis_not_mem_adjoin_others {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} {t : Fin d → K} (ht : IsPBasis K p t) (i : Fin d) :
    t i ∉ IntermediateField.adjoin (frobenius K p).fieldRange (t '' {j | j ≠ i}) := by
  classical
  intro hmem
  set F := (frobenius K p).fieldRange with hF
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpow : ∀ j, ∃ a : F, algebraMap F K a = t j ^ p := fun j => ⟨⟨t j ^ p, t j, rfl⟩, rfl⟩
  have halg : ∀ x ∈ t '' {j | j ≠ i}, IsAlgebraic F x := by
    rintro _ ⟨j, _, rfl⟩
    obtain ⟨a, ha⟩ := hpow j
    have : IsIntegral F (t j ^ p) := by rw [← ha]; exact isIntegral_algebraMap
    exact (this.of_pow hp0).isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hmem
  let mon : (Fin d → Fin p) → K := fun e => ∏ j, t j ^ (e j : ℕ)
  let S0 : Set (Fin d → Fin p) := {e | (e i : ℕ) = 0}
  let M : Submodule F K := Submodule.span F (mon '' S0)
  have hone : (1 : K) ∈ M := by
    apply Submodule.subset_span
    exact ⟨fun _ => 0, by simp [S0], by simp [mon]⟩
  have hmonMul : ∀ e ∈ S0, ∀ f ∈ S0, mon e * mon f ∈ M := by
    intro e he f hf
    rw [boundedMonomial_mul (p := p) hp0 t hpow e f]
    have : mon (fun j => ⟨((e j : ℕ) + (f j : ℕ)) % p, Nat.mod_lt _ hp0⟩) ∈ M :=
      Submodule.subset_span ⟨_, by simp [S0, he, hf, show (e i : ℕ) = 0 from he, show (f i : ℕ) = 0 from hf], rfl⟩
    have h2 := M.smul_mem (∏ j, (Classical.choose (hpow j)) ^ (((e j : ℕ) + (f j : ℕ)) / p)) this
    simpa [Algebra.smul_def, mon] using h2
  have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx y hy
    have : M * M ≤ M := by
      rw [Submodule.mul_le]
      intro a ha b hb
      induction ha using Submodule.span_induction with
      | mem a ha =>
        induction hb using Submodule.span_induction with
        | mem b hb =>
          obtain ⟨e, he, rfl⟩ := ha
          obtain ⟨f, hf, rfl⟩ := hb
          exact hmonMul e he f hf
        | zero => simp
        | add u v _ _ hu hv => rw [mul_add]; exact M.add_mem hu hv
        | smul c u _ hu => rw [mul_smul_comm]; exact M.smul_mem c hu
      | zero => simp
      | add u v _ _ hu hv => rw [add_mul]; exact M.add_mem hu hv
      | smul c u _ hu => rw [smul_mul_assoc]; exact M.smul_mem c hu
    exact this (Submodule.mul_mem_mul hx hy)
  let A : Subalgebra F K := M.toSubalgebra hone (fun x y hx hy => hmul x hx y hy)
  have hsub : Algebra.adjoin F (t '' {j | j ≠ i}) ≤ A := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, hj, rfl⟩
    show t j ∈ M
    apply Submodule.subset_span
    refine ⟨fun l => if l = j then ⟨1, (Fact.out : p.Prime).one_lt⟩ else 0, ?_, ?_⟩
    · have hji : i ≠ j := fun h => hj h.symm
      show (((if i = j then (⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin p) else 0 : Fin p)) : ℕ) = 0
      rw [if_neg hji]; rfl
    · show ∏ l, t l ^ (((if l = j then (⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin p) else 0 : Fin p)) : ℕ) = t j
      have : ∀ l, t l ^ (((if l = j then (⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin p) else 0 : Fin p)) : ℕ)
          = if l = j then t l else 1 := by
        intro l; split_ifs <;> simp
      simp_rw [this]
      simp
  have hti : t i ∈ M := hsub hmem
  let e0 : Fin d → Fin p := fun l => if l = i then ⟨1, (Fact.out : p.Prime).one_lt⟩ else 0
  have hmon_e0 : mon e0 = t i := by
    show ∏ l, t l ^ (((if l = i then (⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin p) else 0 : Fin p)) : ℕ) = t i
    have : ∀ l, t l ^ (((if l = i then (⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin p) else 0 : Fin p)) : ℕ)
        = if l = i then t l else 1 := by
      intro l; split_ifs <;> simp
    simp_rw [this]
    simp
  have hnot : e0 ∉ S0 := by
    show ¬ (((if i = i then (⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin p) else 0 : Fin p)) : ℕ) = 0
    simp
  have h' : mon e0 ∈ M := by rw [hmon_e0]; exact hti
  exact ht.1.notMem_span_image hnot h'

/-- Helper for L1.1a-2: if `K = K'(x)` with `x ∉ K'`, `x^p ∈ K'`, then there is a `K'`-derivation of `K`
sending `x` to `1`. -/
private theorem exists_derivation_of_adjoin_root {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (K' : Subfield K) (x : K)
    (hx : x ∉ K') (hxp : x ^ p ∈ K')
    (htop : Algebra.adjoin K' {x} = ⊤) :
    ∃ D : Derivation K' K K, D x = 1 := by
  classical
  set a : K' := ⟨x ^ p, hxp⟩ with ha
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a : Polynomial K') := by
    apply irreducible_X_pow_sub_C_of_prime (Fact.out : p.Prime)
    intro b hb
    apply hx
    have h1 : (b : K) ^ p = x ^ p := by
      have := congrArg (fun z : K' => (z : K)) hb
      simpa [ha] using this
    have : (b : K) = x := (frobenius_inj K p) (by simpa [frobenius_def] using h1)
    rw [← this]; exact b.2
  haveI : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C a : Polynomial K')) := ⟨hirr⟩
  have hroot : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C a : Polynomial K') = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [sub_eq_zero]; rfl
  let Φ : AdjoinRoot (Polynomial.X ^ p - Polynomial.C a : Polynomial K') →ₐ[K'] K := AdjoinRoot.liftAlgHom _ (Algebra.ofId K' K) x
    (by simpa using hroot)
  have hΦinj : Function.Injective Φ := Φ.toRingHom.injective
  have hΦsurj : Function.Surjective Φ := by
    intro y
    have hy : y ∈ Algebra.adjoin K' {x} := by rw [htop]; trivial
    have hle : Algebra.adjoin K' {x} ≤ Φ.range := by
      apply Algebra.adjoin_le
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨AdjoinRoot.root _, by simp [Φ]⟩
    exact hle hy
  have hΦroot : Φ (AdjoinRoot.root _) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  let e : AdjoinRoot (Polynomial.X ^ p - Polynomial.C a : Polynomial K') ≃ₐ[K'] K := AlgEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
  obtain ⟨D0, hD0⟩ := exists_derivation_adjoinRoot_X_pow_sub_C (E := K') p a
  have hroot' : e.symm x = AdjoinRoot.root _ := by
    rw [AlgEquiv.symm_apply_eq]; exact hΦroot.symm
  refine ⟨{ toFun := fun y => e (D0 (e.symm y))
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_⟩
  · intro u v; simp
  · intro c u; simp
  · simp
  · intro u v
    simp [smul_eq_mul]
  · show e (D0 (e.symm x)) = 1
    rw [hroot', hD0]; simp


/-- L1.1a-2. Partial derivatives along a p-basis: for each `i` there is a `C`-derivation `∂ᵢ` with
`∂ᵢ tᵢ = 1` and `∂ᵢ tⱼ = 0` for `j ≠ i`.

Route: `K = K'(tᵢ)` with `K' = K^p(tⱼ : j ≠ i)` and minimal polynomial `X^p − tᵢ^p`. The derivative
`d/dX` on `K'[X]` preserves the ideal `(X^p − tᵢ^p)` (its derivative is `0`), so it descends to
`K ≅ K'[X]/(X^p − tᵢ^p)`. It kills `K' ⊇ C`.
Split: L1.1a-2a (the derivation on the quotient), L1.1a-2b (`tᵢ ∉ K'`, so `X^p − tᵢ^p` is the minimal
polynomial over `K'`, by `irreducible_X_pow_sub_C_of_prime`), then transport along
`K'⟮tᵢ⟯ ≅ AdjoinRoot (minpoly)` (`IntermediateField.adjoinRootEquivAdjoin`) and `restrictScalars` to `C`. -/
theorem exists_derivation_pBasis {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ)
    [Fact p.Prime] [CharP C p] [PerfectRing C p] [CharP K p] {d : ℕ} {t : Fin d → K}
    (ht : IsPBasis K p t) (i : Fin d) :
    ∃ D : Derivation C K K, D (t i) = 1 ∧ ∀ j, j ≠ i → D (t j) = 0 := by
  classical
  set F := (frobenius K p).fieldRange with hF
  set K' : Subfield K := (IntermediateField.adjoin F (t '' {j | j ≠ i})).toSubfield with hK'
  have hFK' : ∀ z : K, z ∈ F → z ∈ K' := fun z hz =>
    (IntermediateField.adjoin F (t '' {j | j ≠ i})).algebraMap_mem ⟨z, hz⟩
  have hxK' : t i ∉ K' := pBasis_not_mem_adjoin_others p ht i
  have hxp : t i ^ p ∈ K' := hFK' _ ⟨t i, rfl⟩
  have htj : ∀ j, j ≠ i → t j ∈ K' := fun j hj =>
    IntermediateField.subset_adjoin F _ ⟨j, hj, rfl⟩
  have htop : Algebra.adjoin K' {t i} = ⊤ := by
    rw [eq_top_iff]
    intro y hy0
    clear hy0
    have hy : y ∈ Submodule.span F (Set.range (fun e : Fin d → Fin p => ∏ j, t j ^ (e j : ℕ))) := by
      rw [ht.2]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨e, rfl⟩ := hz
      refine Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ?_ _
      by_cases hj : j = i
      · subst hj; exact Algebra.subset_adjoin rfl
      · exact (Algebra.adjoin K' {t i}).algebraMap_mem ⟨t j, htj j hj⟩
    | zero => exact Subalgebra.zero_mem _
    | add u v _ _ hu hv => exact Subalgebra.add_mem _ hu hv
    | smul c u _ hu =>
      have : c • u = algebraMap K' K ⟨(c : K), hFK' _ c.2⟩ * u := rfl
      rw [this]
      exact Subalgebra.mul_mem _ ((Algebra.adjoin K' {t i}).algebraMap_mem _) hu
  obtain ⟨D1, hD1⟩ := exists_derivation_of_adjoin_root p K' (t i) hxK' hxp htop
  have hCK' : ∀ c : C, algebraMap C K c ∈ K' := fun c =>
    hFK' _ (algebraMap_mem_frobenius_fieldRange p c)
  refine ⟨{ toFun := D1
            map_add' := D1.map_add
            map_smul' := ?_
            map_one_eq_zero' := D1.map_one_eq_zero
            leibniz' := D1.leibniz }, hD1, ?_⟩
  · intro c y
    have h1 : c • y = (⟨algebraMap C K c, hCK' c⟩ : K') • y := by
      rw [Algebra.smul_def]; rfl
    have h2 : c • D1 y = (⟨algebraMap C K c, hCK' c⟩ : K') • D1 y := by
      rw [Algebra.smul_def]; rfl
    show D1 (c • y) = c • D1 y
    rw [h1, h2, D1.map_smul]
  · intro j hj
    have : t j = (⟨t j, htj j hj⟩ : K') • (1 : K) := by
      rw [Algebra.smul_def, mul_one]; rfl
    show D1 (t j) = 0
    rw [this, D1.map_smul, D1.map_one_eq_zero, smul_zero]

/-- Helper for L1.1a-3: a derivation kills `p`-th powers in characteristic `p`. -/
private lemma derivation_pow_prime {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (D : Derivation C K K) (y : K) : D (y ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp [CharP.cast_eq_zero]

/-- Helper for L1.1a-3: lower the `i`-th exponent by one (when it is `0` it stays `0`). -/
private def decAt {d p : ℕ} (i : Fin d) (e : Fin d → Fin p) : Fin d → Fin p :=
  Function.update e i ⟨(e i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) (e i).2⟩

/-- Helper for L1.1a-3: raise the `i`-th exponent by one when this stays below `p`. -/
private def incAt {d p : ℕ} (i : Fin d) (e : Fin d → Fin p) : Fin d → Fin p :=
  if h : (e i : ℕ) + 1 < p then Function.update e i ⟨(e i : ℕ) + 1, h⟩ else e

private lemma incAt_apply {d p : ℕ} (i : Fin d) (e : Fin d → Fin p) (h : (e i : ℕ) + 1 < p) :
    ((incAt i e) i : ℕ) = (e i : ℕ) + 1 := by
  simp [incAt, h]

private lemma decAt_apply {d p : ℕ} (i : Fin d) (e : Fin d → Fin p) :
    ((decAt i e) i : ℕ) = (e i : ℕ) - 1 := by
  simp [decAt]

private lemma decAt_incAt {d p : ℕ} (i : Fin d) (e : Fin d → Fin p) (h : (e i : ℕ) + 1 < p) :
    decAt i (incAt i e) = e := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [decAt, incAt, h]
  · simp [decAt, incAt, h, Function.update_of_ne hj]

private lemma incAt_decAt {d p : ℕ} (i : Fin d) (e : Fin d → Fin p) (h : (e i : ℕ) ≠ 0) :
    incAt i (decAt i e) = e := by
  funext j
  have hlt : (e i : ℕ) - 1 + 1 < p := by have := (e i).2; omega
  have hdec : ((decAt i e) i : ℕ) + 1 < p := by rw [decAt_apply]; exact hlt
  by_cases hj : j = i
  · subst hj
    apply Fin.ext
    rw [incAt, dif_pos hdec]
    simp only [Function.update_self, decAt_apply]
    omega
  · rw [incAt, dif_pos hdec, Function.update_of_ne hj]
    simp [decAt, Function.update_of_ne hj]

/-- Helper for L1.1a-3: the derivative of a monomial along a derivation with `D tᵢ = 1`
and `D tⱼ = 0` (`j ≠ i`): `D (t^e) = eᵢ · t^{e − 1ᵢ}`. -/
private lemma derivation_monomial {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ)
    [Fact p.Prime] [CharP K p] {d : ℕ} (t : Fin d → K) (i : Fin d) (D : Derivation C K K)
    (h1 : D (t i) = 1) (h0 : ∀ j, j ≠ i → D (t j) = 0) (e : Fin d → Fin p) :
    D (∏ j, t j ^ (e j : ℕ)) = ((e i : ℕ) : K) * ∏ j, t j ^ ((decAt i e j : Fin p) : ℕ) := by
  classical
  have hsplit : ∀ f : Fin d → ℕ, ∏ j, t j ^ f j = t i ^ f i * ∏ j ∈ Finset.univ.erase i, t j ^ f j :=
    fun f => (Finset.mul_prod_erase Finset.univ (fun j => t j ^ f j) (Finset.mem_univ i)).symm
  have hker : ∀ f : Fin d → ℕ, D (∏ j ∈ Finset.univ.erase i, t j ^ f j) = 0 := by
    intro f
    refine Finset.prod_induction _ (fun z => D z = 0) ?_ (by simp) ?_
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb]; simp
    · intro j hj
      rw [Derivation.leibniz_pow, h0 j (Finset.ne_of_mem_erase hj)]; simp
  rw [hsplit (fun j => (e j : ℕ)), hsplit (fun j => ((decAt i e j : Fin p) : ℕ))]
  rw [Derivation.leibniz, hker, Derivation.leibniz_pow, h1]
  have herase : ∏ j ∈ Finset.univ.erase i, t j ^ ((decAt i e j : Fin p) : ℕ) =
      ∏ j ∈ Finset.univ.erase i, t j ^ (e j : ℕ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [decAt, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, decAt_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
  ring

/-- L1.1a-3. An element killed by every `C`-derivation of `K` lies in `K^p`.

Route: write `x = Σ_e c_e t^e` with `c_e ∈ K^p`. Then `∂ᵢ x = Σ_e eᵢ c_e t^{e − 1ᵢ}`, and since
`1 ≤ eᵢ < p` is invertible mod `p`, uniqueness of coordinates forces `c_e = 0` for every
`e ≠ 0`. -/
theorem mem_frobenius_fieldRange_of_forall_derivation {C K : Type*} [Field C] [Field K]
    [Algebra C K] (p : ℕ) [Fact p.Prime] [CharP C p] [PerfectRing C p] [CharP K p] {d : ℕ}
    {t : Fin d → K} (ht : IsPBasis K p t) (x : K) (hx : ∀ D : Derivation C K K, D x = 0) :
    x ∈ (frobenius K p).fieldRange := by
  classical
  set R : Subfield K := (frobenius K p).fieldRange with hR
  set M : (Fin d → Fin p) → K := fun e => ∏ i, t i ^ (e i : ℕ) with hM
  obtain ⟨c, hc⟩ : ∃ c : (Fin d → Fin p) → R, ∑ e, c e • M e = x :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (by rw [ht.2]; trivial)
  have hcD : ∀ (D : Derivation C K K) (r : R), D (r : K) = 0 := by
    intro D r
    obtain ⟨y, hy⟩ := r.2
    rw [← hy]
    exact derivation_pow_prime p D y
  -- key claim: `c e = 0` whenever some exponent is nonzero
  have key : ∀ (i : Fin d) (e : Fin d → Fin p), (e i : ℕ) ≠ 0 → c e = 0 := by
    intro i e hei
    obtain ⟨D, h1, h0⟩ := exists_derivation_pBasis (C := C) p ht i
    have hDx : D x = 0 := hx D
    have hsum : D x = ∑ e, (c e : K) * (((e i : ℕ) : K) * M (decAt i e)) := by
      rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsm : c e • M e = (c e : K) * M e := rfl
      have hmon : D (M e) = ((e i : ℕ) : K) * M (decAt i e) :=
        derivation_monomial p t i D h1 h0 e
      rw [hsm, Derivation.leibniz, hcD D (c e), hmon]
      simp only [smul_eq_mul, mul_zero, add_zero]
    -- reindex
    set g : (Fin d → Fin p) → R := fun e' =>
      if h : (e' i : ℕ) + 1 < p then c (incAt i e') * (((e' i : ℕ) + 1 : ℕ) : R) else 0 with hg
    have hgK : ∀ e', (g e' : K) * M e' =
        if (e' i : ℕ) + 1 < p then
          (c (incAt i e') : K) * ((((e' i : ℕ) + 1 : ℕ) : K) * M e') else 0 := by
      intro e'
      by_cases h : (e' i : ℕ) + 1 < p
      · simp only [hg, dif_pos h, if_pos h]
        push_cast; ring
      · simp [hg, h]
    have hLHS : ∑ e', g e' • M e' = 0 := by
      have hsm : ∀ e', g e' • M e' = (g e' : K) * M e' := fun e' => rfl
      have h1 : ∑ e', (g e' : K) * M e' = D x := by
        rw [hsum]
        simp only [hgK]
        rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun e : Fin d → Fin p => (e i : ℕ) ≠ 0)
          (s := Finset.univ) (f := fun e => (c e : K) * (((e i : ℕ) : K) * M (decAt i e)))]
        · refine Finset.sum_bij' (fun e' _ => incAt i e') (fun e _ => decAt i e) ?_ ?_ ?_ ?_ ?_
          · intro e' he'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
            rw [incAt_apply i e' he']; omega
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            rw [decAt_apply]; have := (e i).2; omega
          · intro e' he'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
            exact decAt_incAt i e' he'
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact incAt_decAt i e he
          · intro e' he'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
            rw [decAt_incAt i e' he', incAt_apply i e' he']
        · intro e _ hne hzero
          apply hne
          simp [hzero]
      simp only [hsm]
      rw [h1, hDx]
    have hgz := Fintype.linearIndependent_iff.mp ht.1 g hLHS
    have hlt : (decAt i e i : ℕ) + 1 < p := by
      rw [decAt_apply]; have := (e i).2; omega
    have hz := hgz (decAt i e)
    have hg' : g (decAt i e) = c e * (((e i : ℕ) : ℕ) : R) := by
      simp only [hg]
      rw [dif_pos hlt, incAt_decAt i e hei, decAt_apply]
      have : (e i : ℕ) - 1 + 1 = (e i : ℕ) := by omega
      rw [this]
    rw [hg'] at hz
    have hne : ((e i : ℕ) : K) ≠ 0 := by
      intro h
      rw [CharP.cast_eq_zero_iff K p] at h
      exact hei (Nat.eq_zero_of_dvd_of_lt h (e i).2)
    have h3 : (c e : K) * ((e i : ℕ) : K) = 0 := by
      have := congrArg (fun r : R => (r : K)) hz
      simpa using this
    rcases mul_eq_zero.mp h3 with h | h
    · exact Subtype.ext (by simpa using h)
    · exact absurd h hne
  let e0 : Fin d → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩
  have hx0 : x = (c e0 : K) := by
    rw [← hc, Finset.sum_eq_single e0]
    · have : M e0 = 1 := by simp [hM, e0]
      show (c e0 : K) * M e0 = _
      rw [this, mul_one]
    · intro e _ hne
      have : ∃ i, (e i : ℕ) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext fun i => Fin.ext (by simpa [e0] using hall i))
      obtain ⟨i, hi⟩ := this
      rw [key i e hi]; simp
    · intro h; exact absurd (Finset.mem_univ e0) h
  rw [hx0]
  exact (c e0).2

/-- L1.1a. For a finitely generated field extension `K` of a perfect field `C` of
characteristic `p`, an element has zero Kähler differential iff it is a `p`-th power. -/
theorem kaehlerD_eq_zero_iff {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ)
    [Fact p.Prime] [CharP C p] [PerfectRing C p] (hfg : (⊤ : IntermediateField C K).FG)
    (x : K) : KaehlerDifferential.D C K x = 0 ↔ ∃ y : K, x = y ^ p := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  constructor
  · intro h
    obtain ⟨d, t, ht⟩ := exists_pBasis p hfg
    have hD : ∀ D : Derivation C K K, D x = 0 := by
      intro D
      have := Derivation.liftKaehlerDifferential_comp_D D x
      rw [← this, h, map_zero]
    obtain ⟨y, hy⟩ := mem_frobenius_fieldRange_of_forall_derivation p ht x hD
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]

end CarlitzAxSchanuel.Field
