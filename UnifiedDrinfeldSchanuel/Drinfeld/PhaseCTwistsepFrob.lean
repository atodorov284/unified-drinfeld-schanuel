module

public import UnifiedDrinfeldSchanuel.Drinfeld.PhaseC

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Phase C wave 3: Frobenius-twisted coefficient structure for Lemma `twistsep` (`m = p^a > 1`)

Helpers for `twistsep_KT_right` / `twistsep_KT_left` (TS-3, TS-4) of `PhaseCTwistsep.lean`.

Preprint `main.tex`, §`sec:galois`, proof of Lemma `twistsep`, and §`sec:norm`, converse
construction. Instead of the module `χ` with `χ_T = (ψ_T^{(1/m)})^{∘m}` over a purely inseparable
extension, we use the equivalent `m`-th power picture, which stays over `K₀`: let
`A' = 𝔽_q[τ]` act on `K₀` through the Frobenius-twisted structure map `x ↦ x^m` on `k`
(`FrobField`), so `τ ↦ θ^m` and `c ∈ 𝔽_q` acts as `c^m`. Then

* `twistData ψ a`: `ψ^{(m)}` (coefficients raised to the power `m`), a Drinfeld module for `A'`;
  its towers are the `m`-th powers of the towers of `ψ` and its Galois matrix is `ρ_ψ^{(m)}`
  read over `𝔽_q⟦t^m⟧`.
* `restrData φ a`: `φ` restricted to `𝔽_q[T^m]`, i.e. `τ ↦ φ_T^{∘m}` (rank `m · rank φ`); its towers
  are the subsequences `(y_{mb+m-1})_b` of the towers of `φ`, and its Galois matrix is the
  restriction of scalars of `ρ_φ` from `K_T` to `𝔽_q((t^m))`.

An isogeny `twistData ψ a → restrData φ a` (or backwards) would put `θ` (the differential of the
endomorphism `φ_T` of `restrData φ a`) into `End(ψ^{(m)}) ⊗ k = E_ψ^m`, i.e. `θ^{1/m} ∈ E_ψ`,
contradicting separability of `E_ψ` (`not_sep_of_pow_eq_theta`). This is `frob_isog_false`.
-/

namespace DenisAxSchanuel

namespace Columns

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### The Frobenius twist of the structure map -/

theorem twFrob_prime : (ringChar Fq).Prime := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  exact hp

omit [Fintype Fq] in
theorem twFrob_charP (K : Type*) [Field K] [Algebra (RatFunc Fq) K] : CharP K (ringChar Fq) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  exact charP_of_injective_ringHom
    ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))).injective _

/-- `x ↦ x^{p^a}` on a field of characteristic `p = char 𝔽_q`. -/
noncomputable def twFrob (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (a : ℕ) : K →+* K :=
  haveI := twFrob_charP (Fq := Fq) K
  haveI : ExpChar K (ringChar Fq) := ExpChar.prime (twFrob_prime (Fq := Fq))
  iterateFrobenius K (ringChar Fq) a

theorem twFrob_apply (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (a : ℕ) (x : K) :
    twFrob (Fq := Fq) K a x = x ^ (ringChar Fq ^ a) := by
  have := twFrob_charP (Fq := Fq) K
  have : ExpChar K (ringChar Fq) := ExpChar.prime (twFrob_prime (Fq := Fq))
  exact iterateFrobenius_def _ _ _

/-- `K` with the `k`-algebra structure `x ↦ (algebraMap x)^{p^a}` (type synonym). -/
def FrobField (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) (_a : ℕ) : Type _ := K

noncomputable instance (K : Type*) [Field K] (a : ℕ) : Field (FrobField Fq K a) :=
  inferInstanceAs (Field K)

noncomputable instance (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (a : ℕ) :
    Algebra (RatFunc Fq) (FrobField Fq K a) :=
  RingHom.toAlgebra ((twFrob (Fq := Fq) K a).comp (algebraMap (RatFunc Fq) K))

theorem frobField_algebraMap (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (a : ℕ)
    (x : RatFunc Fq) :
    (algebraMap (RatFunc Fq) (FrobField Fq K a) x : K) =
      twFrob (Fq := Fq) K a (algebraMap (RatFunc Fq) K x) := rfl

/-- `twFrob` turns a polynomial relation over `k` into one for the twisted structure. -/
theorem frobField_aeval (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (a : ℕ)
    (p : Polynomial (RatFunc Fq)) (x : K) :
    (Polynomial.aeval (show FrobField Fq K a from twFrob (Fq := Fq) K a x) p : K) =
      twFrob (Fq := Fq) K a (Polynomial.aeval x p) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  rfl

theorem frobField_isAlgebraic_twFrob (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (a : ℕ)
    {x : K} (hx : IsAlgebraic (RatFunc Fq) x) :
    IsAlgebraic (RatFunc Fq) (show FrobField Fq K a from twFrob (Fq := Fq) K a x) := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p, hp0, ?_⟩
  have := frobField_aeval (Fq := Fq) K a p x
  rw [hpx, map_zero] at this
  exact this

theorem frobField_isAlgebraic (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (a : ℕ)
    {x : K} (hx : IsAlgebraic (RatFunc Fq) x) :
    IsAlgebraic (RatFunc Fq) (show FrobField Fq K a from x) := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hm : 0 < ringChar Fq ^ a := pow_pos (twFrob_prime (Fq := Fq)).pos a
  refine ⟨Polynomial.expand (RatFunc Fq) (ringChar Fq ^ a) p,
    (Polynomial.expand_ne_zero hm).2 hp0, ?_⟩
  rw [Polynomial.expand_aeval]
  have h := frobField_aeval (Fq := Fq) K a p x
  rw [hpx, map_zero, twFrob_apply] at h
  exact h

/-! ### The two `A'`-modules -/

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]

/-- `ψ^{(m)}`, `m = p^a`, over the twisted structure: `ψ^{(m)}_T = θ^m Z + ∑ κ_j^m Z^{q^j}`. -/
noncomputable def twistData (ψ : DrinfeldData Fq K) (a : ℕ) : DrinfeldData Fq (FrobField Fq K a) where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ j := twFrob (Fq := Fq) K a (ψ.κ j)
  κ_alg j := frobField_isAlgebraic_twFrob K a (ψ.κ_alg j)
  κ_top := by
    show twFrob (Fq := Fq) K a (ψ.κ ψ.r) ≠ 0
    exact (map_ne_zero _).2 ψ.κ_top
  κ_supp j hj := by
    show twFrob (Fq := Fq) K a (ψ.κ j) = 0
    rw [ψ.κ_supp j hj, map_zero]

theorem twistData_phi (ψ : DrinfeldData Fq K) (a j : ℕ) :
    ((twistData ψ a).phiCoeffsG j : K) = twFrob (Fq := Fq) K a (ψ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · rfl
  · rfl

/-- The `k`-algebraic elements of `K` contain the coefficients of composites. -/
theorem addCompPowG_isAlgebraic (D : ℕ → K) (hD : ∀ j, IsAlgebraic (RatFunc Fq) (D j))
    (n j : ℕ) : IsAlgebraic (RatFunc Fq) (addCompPowG (Fintype.card Fq) D n j) := by
  have hD' : ∀ j, D j ∈ algebraicClosure (RatFunc Fq) K := fun j =>
    (mem_algebraicClosure_iff (F := RatFunc Fq)).2 (hD j)
  refine (mem_algebraicClosure_iff (F := RatFunc Fq)).1 ?_
  induction n generalizing j with
  | zero =>
    simp only [addCompPowG, addIdG]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ n ih =>
    simp only [addCompPowG, addCompG]
    exact sum_mem fun i _ => mul_mem (hD' i) (pow_mem (ih _) _)

/-- `φ` restricted to `𝔽_q[T^m]`: `τ ↦ φ_T^{∘m}`, over the twisted structure (`s = 1`). -/
noncomputable def restrData (φ : DrinfeldData Fq K) (a : ℕ) :
    DrinfeldData Fq (FrobField Fq K a) where
  s := 1
  s_pos := Nat.one_pos
  r := φ.r * ringChar Fq ^ a
  r_pos := Nat.mul_pos φ.r_pos (pow_pos (twFrob_prime (Fq := Fq)).pos a)
  κ j := if j = 0 then 0 else addCompPowG (Fintype.card Fq) φ.phiCoeffsG (ringChar Fq ^ a) j
  κ_alg j := by
    split_ifs
    · exact isAlgebraic_zero
    · refine frobField_isAlgebraic (Fq := Fq) K a (addCompPowG_isAlgebraic _ (fun i => ?_) _ _)
      unfold DrinfeldData.phiCoeffsG
      split_ifs
      · exact isAlgebraic_algebraMap _
      · exact φ.κ_alg i
  κ_top := by
    show (if φ.r * ringChar Fq ^ a = 0 then 0 else _) ≠ 0
    rw [if_neg (Nat.mul_pos φ.r_pos (pow_pos (twFrob_prime (Fq := Fq)).pos a)).ne']
    exact (addCompPowG_support_top (Fq := Fq) φ.phiCoeffsG (phiCoeffsG_support φ)
      (phiCoeffsG_top φ) _).2
  κ_supp j hj := by
    show (if j = 0 then 0 else _) = 0
    split_ifs with h0
    · rfl
    · rcases hj with hj | hj
      · exact absurd hj h0
      · exact (addCompPowG_support_top (Fq := Fq) φ.phiCoeffsG (phiCoeffsG_support φ)
          (phiCoeffsG_top φ) _).1 j hj

theorem restrData_phi (φ : DrinfeldData Fq K) (a j : ℕ) :
    ((restrData φ a).phiCoeffsG j : K) =
      addCompPowG (Fintype.card Fq) φ.phiCoeffsG (ringChar Fq ^ a) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · show twFrob (Fq := Fq) K a (algebraMap (RatFunc Fq) K RatFunc.X) = _
    rw [twFrob_apply, addCompPowG_zero (Fq := Fq)]
    rfl
  · show (if j = 0 then _ else (if j = 0 then 0 else _)) = _
    rw [if_neg hj.ne', if_neg hj.ne']
    rfl

/-! ### Base change and the endomorphism-field obstruction -/

/-- Base change of a module to the algebraic closure. -/
noncomputable def bcData {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (ψ : DrinfeldData Fq K₀) : DrinfeldData Fq (AlgebraicClosure K₀) where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ j := algebraMap K₀ (AlgebraicClosure K₀) (ψ.κ j)
  κ_alg j := (ψ.κ_alg j).algebraMap
  κ_top := (map_ne_zero _).2 ψ.κ_top
  κ_supp j hj := by
    show algebraMap K₀ (AlgebraicClosure K₀) (ψ.κ j) = 0
    rw [ψ.κ_supp j hj, map_zero]

omit [Fintype Fq] in
theorem bcData_phi {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀] (ψ : DrinfeldData Fq K₀)
    (j : ℕ) : (bcData ψ).phiCoeffsG j = algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · exact IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ (AlgebraicClosure K₀) RatFunc.X
  · rfl

/-- A ring endomorphism commutes with composition of additive series. -/
theorem addCompG_ringHom {R : Type*} [Field R] [Algebra (RatFunc Fq) R] (f : R →+* R)
    (x y : ℕ → R) (n : ℕ) :
    f (addCompG (Fintype.card Fq) x y n) =
      addCompG (Fintype.card Fq) (fun i => f (x i)) (fun i => f (y i)) n := by
  simp only [addCompG, map_sum, map_mul, map_pow]

noncomputable instance (K : Type*) [Field K] [IsAlgClosed K] (a : ℕ) :
    IsAlgClosed (FrobField Fq K a) :=
  inferInstanceAs (IsAlgClosed K)

/-- **Core of the obstruction.** The endomorphism field (for the twisted structure) of
`ψ^{(m)}` over `L̄` is contained in `{z^m : z ∈ E_ψ}` (all geometric endomorphisms of `ψ` being
defined over `K₀`, `hHom`): the `m`-th roots of the coefficients of an endomorphism of `ψ^{(m)}`
form an endomorphism of `ψ`. -/
theorem endField_twistData_le {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (ψ : DrinfeldData Fq K₀) (hψ : ψ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀, IsInterSeq (Fintype.card Fq)
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (a : ℕ) (d : FrobField Fq (AlgebraicClosure K₀) a)
    (hd : d ∈ endField (twistData (bcData ψ) a)) :
    ∃ z ∈ endField ψ, (d : AlgebraicClosure K₀) =
      twFrob (Fq := Fq) (AlgebraicClosure K₀) a (algebraMap K₀ (AlgebraicClosure K₀) z) := by
  set f : endField ψ →+* FrobField Fq (AlgebraicClosure K₀) a :=
    (twFrob (Fq := Fq) (AlgebraicClosure K₀) a).comp
      ((algebraMap K₀ (AlgebraicClosure K₀)).comp (endField ψ).val.toRingHom) with hf
  let S : IntermediateField (RatFunc Fq) (FrobField Fq (AlgebraicClosure K₀) a) :=
    Subfield.toIntermediateField f.fieldRange (fun x => by
      refine ⟨⟨algebraMap (RatFunc Fq) K₀ x, IntermediateField.algebraMap_mem _ x⟩, ?_⟩
      show twFrob (Fq := Fq) (AlgebraicClosure K₀) a
        (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap (RatFunc Fq) K₀ x)) = _
      rw [← IsScalarTower.algebraMap_apply]
      rfl)
  have hle : endField (twistData (bcData ψ) a) ≤ S := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨-, -, ⟨N, hN⟩, hbc⟩ := hb
    have hroot : ∀ i, ∃ c : AlgebraicClosure K₀,
        twFrob (Fq := Fq) (AlgebraicClosure K₀) a c = b i := fun i => by
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (k := AlgebraicClosure K₀) (b i)
        (pow_pos (twFrob_prime (Fq := Fq)).pos a)
      exact ⟨c, (twFrob_apply (Fq := Fq) _ _ c).trans hc⟩
    choose c hc using hroot
    have hinj := (twFrob (Fq := Fq) (AlgebraicClosure K₀) a).injective
    have hphi : ∀ j, ((twistData (bcData ψ) a).phiCoeffsG j : AlgebraicClosure K₀) =
        twFrob (Fq := Fq) (AlgebraicClosure K₀) a
          (algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) := fun j => by
      rw [twistData_phi, bcData_phi]
    have hcI : IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) c := by
      refine ⟨⟨N, fun i hi => hinj ?_⟩, funext fun n => hinj ?_⟩
      · rw [hc, map_zero]; exact hN i hi
      · rw [addCompG_ringHom, addCompG_ringHom]
        have := congrFun hbc n
        simp only [hc, ← hphi]
        exact this
    have hK := hHom c hcI
    choose c' hc' using hK
    have hmor : IsMorphG ψ ψ c' := by
      refine ⟨hψ, hψ, ⟨N, fun i hi => (algebraMap K₀ (AlgebraicClosure K₀)).injective ?_⟩, ?_⟩
      · rw [hc' i, map_zero]
        apply hinj
        rw [hc, map_zero]; exact hN i hi
      · funext n
        apply (algebraMap K₀ (AlgebraicClosure K₀)).injective
        have := congrFun hcI.2 n
        simp only [addCompG, map_sum, map_mul, map_pow, hc']
        simpa only [addCompG, ← hc'] using this
    refine ⟨⟨c' 0, IntermediateField.subset_adjoin _ _ ⟨c', hmor, rfl⟩⟩, ?_⟩
    show twFrob (Fq := Fq) (AlgebraicClosure K₀) a (algebraMap K₀ (AlgebraicClosure K₀) (c' 0)) = _
    rw [hc' 0, hc]
  obtain ⟨⟨z, hz⟩, hzd⟩ := hle hd
  exact ⟨z, hz, hzd.symm⟩

/-- `θ` is the differential of the endomorphism `φ_T` of the restricted module. -/
theorem theta_mem_endField_restrData {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (φ : DrinfeldData Fq K₀) (a : ℕ) :
    (algebraMap K₀ (AlgebraicClosure K₀) (theta Fq K₀) : FrobField Fq (AlgebraicClosure K₀) a) ∈
      endField (restrData (bcData φ) a) := by
  refine IntermediateField.subset_adjoin _ _ ⟨fun j => (bcData φ).phiCoeffsG j, ?_, ?_⟩
  · have hphi : (restrData (bcData φ) a).phiCoeffsG =
        addCompPowG (Fintype.card Fq) (bcData φ).phiCoeffsG (ringChar Fq ^ a) :=
      funext fun j => restrData_phi _ _ _
    refine ⟨rfl, rfl, ⟨(bcData φ).r, phiCoeffsG_support (bcData φ)⟩, ?_⟩
    rw [hphi]
    exact (addCompPowG_comm (Fq := Fq) _ _).symm
  · show (bcData φ).phiCoeffsG 0 = _
    rw [bcData_phi]
    rfl

/-- **The obstruction of Lemma `twistsep`, `m = p^a > 1`** (§`sec:norm`, converse construction;
§`sec:galois`, proof of Lemma `twistsep`). There is no nonzero morphism of `A'`-modules (for the
twisted structure `τ ↦ θ^m`) between `ψ^{(m)}` and `φ|_{𝔽_q[T^m]}` over `L̄`, in either
direction, if `E_ψ` is separable and all geometric endomorphisms of `ψ` are defined over `K₀`:
isogenous modules have the same endomorphism field (`endField_eq_of_isog`), `θ` lies in that of
`φ|_{𝔽_q[T^m]}` (`theta_mem_endField_restrData`) and that of `ψ^{(m)}` consists of `m`-th powers of
elements of `E_ψ` (`endField_twistData_le`), contradicting `not_sep_of_pow_eq_theta`. -/
theorem frob_isog_false {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
    (ψ φ : DrinfeldData Fq K₀) (hψ : ψ.s = 1)
    (hHom : ∀ e : ℕ → AlgebraicClosure K₀, IsInterSeq (Fintype.card Fq)
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
      (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀)))
    (hsep : Algebra.IsSeparable (RatFunc Fq) (endField ψ)) {a : ℕ} (ha : 0 < a)
    (e : ℕ → FrobField Fq (AlgebraicClosure K₀) a) (he0 : e ≠ 0)
    (he : IsMorphG (twistData (bcData ψ) a) (restrData (bcData φ) a) e ∨
      IsMorphG (restrData (bcData φ) a) (twistData (bcData ψ) a) e) : False := by
  have hEq : endField (twistData (bcData ψ) a) = endField (restrData (bcData φ) a) := by
    rcases he with he | he
    · exact endField_eq_of_isog he he0
    · exact (endField_eq_of_isog he he0).symm
  have hθ := theta_mem_endField_restrData φ a
  rw [← hEq] at hθ
  obtain ⟨z, hz, hzθ⟩ := endField_twistData_le ψ hψ hHom a _ hθ
  rw [twFrob_apply, ← map_pow] at hzθ
  exact not_sep_of_pow_eq_theta (endField ψ) ⟨a, ha, rfl⟩ z hz
    ((algebraMap K₀ (AlgebraicClosure K₀)).injective hzθ).symm

/-! ### Tower-level helpers -/

/-- Ring homomorphisms commute with composition powers of additive series. -/
theorem addCompPowG_ringHom {R S : Type*} [Field R] [Algebra (RatFunc Fq) R] [Field S]
    [Algebra (RatFunc Fq) S] (f : R →+* S) (D : ℕ → R) (n j : ℕ) :
    f (addCompPowG (Fintype.card Fq) D n j) =
      addCompPowG (Fintype.card Fq) (fun i => f (D i)) n j := by
  induction n generalizing j with
  | zero =>
    simp only [addCompPowG, addIdG]
    split_ifs <;> simp
  | succ n ih =>
    simp only [addCompPowG, addCompG, map_sum, map_mul, map_pow, ih]

/-- Evaluation of a composition power is iteration. -/
theorem evalAdd_addCompPowG {K₀ Ω : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀] [Field Ω]
    [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω] (φ : DrinfeldData Fq K₀) (n : ℕ) (z : Ω) :
    evalAdd (Fintype.card Fq) (addCompPowG (Fintype.card Fq) φ.phiCoeffsG n) z =
      (fun w => evalAdd (Fintype.card Fq) φ.phiCoeffsG w)^[n] z := by
  induction n generalizing z with
  | zero =>
    rw [Function.iterate_zero_apply]
    unfold evalAdd
    rw [finsum_eq_single _ 0]
    · simp [addCompPowG, addIdG]
    · intro i hi
      simp [addCompPowG, addIdG, hi]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [addCompPowG]
    exact evalAdd_addCompG_K (phiCoeffsG_support φ)
      (addCompPowG_support_top (Fq := Fq) φ.phiCoeffsG (phiCoeffsG_support φ)
        (phiCoeffsG_top φ) n).1 z

/-- The `p^a`-th root on `L̄`. -/
noncomputable def frobRoot (K₀ : Type*) [Field K₀] [Algebra (RatFunc Fq) K₀] (a : ℕ)
    (y : AlgebraicClosure K₀) : AlgebraicClosure K₀ :=
  (IsAlgClosed.exists_pow_nat_eq y (pow_pos (twFrob_prime (Fq := Fq)).pos a)).choose

section Root

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]

theorem twFrob_frobRoot (a : ℕ) (y : AlgebraicClosure K₀) :
    twFrob (Fq := Fq) _ a (frobRoot (Fq := Fq) K₀ a y) = y := by
  rw [twFrob_apply]
  exact (IsAlgClosed.exists_pow_nat_eq y (pow_pos (twFrob_prime (Fq := Fq)).pos a)).choose_spec

theorem frobRoot_twFrob (a : ℕ) (x : AlgebraicClosure K₀) :
    frobRoot (Fq := Fq) K₀ a (twFrob (Fq := Fq) _ a x) = x :=
  (twFrob (Fq := Fq) _ a).injective (twFrob_frobRoot a _)

theorem frobRoot_eq_iff (a : ℕ) (x y : AlgebraicClosure K₀) :
    frobRoot (Fq := Fq) K₀ a y = x ↔ y = twFrob (Fq := Fq) _ a x := by
  constructor
  · rintro rfl; rw [twFrob_frobRoot]
  · rintro rfl; rw [frobRoot_twFrob]

theorem frobRoot_add (a : ℕ) (x y : AlgebraicClosure K₀) :
    frobRoot (Fq := Fq) K₀ a (x + y) = frobRoot (Fq := Fq) K₀ a x + frobRoot (Fq := Fq) K₀ a y := by
  rw [frobRoot_eq_iff, map_add, twFrob_frobRoot, twFrob_frobRoot]

theorem frobRoot_mul (a : ℕ) (x y : AlgebraicClosure K₀) :
    frobRoot (Fq := Fq) K₀ a (x * y) = frobRoot (Fq := Fq) K₀ a x * frobRoot (Fq := Fq) K₀ a y := by
  rw [frobRoot_eq_iff, map_mul, twFrob_frobRoot, twFrob_frobRoot]

theorem frobRoot_galois (a : ℕ) (σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀)
    (x : AlgebraicClosure K₀) :
    frobRoot (Fq := Fq) K₀ a (σ x) = σ (frobRoot (Fq := Fq) K₀ a x) := by
  rw [frobRoot_eq_iff, twFrob_apply, ← map_pow, ← twFrob_apply, twFrob_frobRoot]

theorem algebraMap_frobClosure (a : ℕ) (x : RatFunc Fq) :
    (algebraMap (RatFunc Fq) (AlgebraicClosure (FrobField Fq K₀ a)) x : AlgebraicClosure K₀) =
      twFrob (Fq := Fq) (AlgebraicClosure K₀) a (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) x) := by
  show algebraMap K₀ (AlgebraicClosure K₀) (twFrob (Fq := Fq) K₀ a (algebraMap (RatFunc Fq) K₀ x)) = _
  rw [twFrob_apply, twFrob_apply, map_pow, ← IsScalarTower.algebraMap_apply]

theorem twFrob_algebraMap (a : ℕ) (x : K₀) :
    twFrob (Fq := Fq) _ a (algebraMap K₀ (AlgebraicClosure K₀) x) =
      algebraMap K₀ (AlgebraicClosure K₀) (twFrob (Fq := Fq) K₀ a x) := by
  rw [twFrob_apply, twFrob_apply, map_pow]

/-- `ψ^{(m)}_T(x^m) = ψ_T(x)^m`. -/
theorem evalAdd_twistData (ψ : DrinfeldData Fq K₀) (a : ℕ) (x : AlgebraicClosure K₀) :
    (evalAdd (K₀ := FrobField Fq K₀ a) (Ω := AlgebraicClosure (FrobField Fq K₀ a))
      (Fintype.card Fq) (twistData ψ a).phiCoeffsG
        (twFrob (Fq := Fq) (AlgebraicClosure K₀) a x : AlgebraicClosure (FrobField Fq K₀ a)) :
        AlgebraicClosure K₀) =
      twFrob (Fq := Fq) (AlgebraicClosure K₀) a (evalAdd (Fintype.card Fq) ψ.phiCoeffsG x) := by
  refine (evalAdd_ringHom (K₁ := K₀) (K₂ := FrobField Fq K₀ a) (E₁ := AlgebraicClosure K₀)
    (E₂ := AlgebraicClosure (FrobField Fq K₀ a))
    (twFrob (Fq := Fq) (AlgebraicClosure K₀) a :
      AlgebraicClosure K₀ →+* AlgebraicClosure (FrobField Fq K₀ a)) _ _ _ (fun i => ?_) x).symm
  show twFrob (Fq := Fq) (AlgebraicClosure K₀) a (algebraMap K₀ (AlgebraicClosure K₀)
    (ψ.phiCoeffsG i)) = algebraMap K₀ (AlgebraicClosure K₀) ((twistData ψ a).phiCoeffsG i : K₀)
  rw [twFrob_algebraMap, twistData_phi]

theorem evalAdd_restrData (φ : DrinfeldData Fq K₀) (a : ℕ) (x : AlgebraicClosure K₀) :
    (evalAdd (K₀ := FrobField Fq K₀ a) (Ω := AlgebraicClosure (FrobField Fq K₀ a))
      (Fintype.card Fq) (restrData φ a).phiCoeffsG x : AlgebraicClosure K₀) =
      (fun w => evalAdd (Fintype.card Fq) φ.phiCoeffsG w)^[ringChar Fq ^ a] x := by
  rw [← evalAdd_addCompPowG]
  show evalAdd (K₀ := K₀) (Ω := AlgebraicClosure K₀) _ (fun j => ((restrData φ a).phiCoeffsG j : K₀)) x = _
  simp only [restrData_phi]

theorem mem_tower_twist (ψ : DrinfeldData Fq K₀) (a : ℕ) (Y : ℕ → AlgebraicClosure K₀) :
    (show ℕ → AlgebraicClosure (FrobField Fq K₀ a) from Y) ∈
        TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (twistData ψ a) ↔
      (fun c => frobRoot (Fq := Fq) K₀ a (Y c)) ∈ TateTower (AlgebraicClosure K₀) ψ := by
  have h : ∀ c, (evalAdd (K₀ := FrobField Fq K₀ a) (Ω := AlgebraicClosure (FrobField Fq K₀ a))
      (Fintype.card Fq) (twistData ψ a).phiCoeffsG (Y c) : AlgebraicClosure K₀) =
      twFrob (Fq := Fq) (AlgebraicClosure K₀) a (evalAdd (Fintype.card Fq) ψ.phiCoeffsG
        (frobRoot (Fq := Fq) K₀ a (Y c))) := fun c => by
    rw [← evalAdd_twistData, twFrob_frobRoot]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(twFrob (Fq := Fq) (AlgebraicClosure K₀) a).injective ?_, fun b => ?_⟩
    · rw [map_zero, ← h 0]
      exact h0
    · have h2 : twFrob (Fq := Fq) (AlgebraicClosure K₀) a (evalAdd (Fintype.card Fq)
          ψ.phiCoeffsG (frobRoot (Fq := Fq) K₀ a (Y (b + 1)))) = Y b := (h (b + 1)).symm.trans (h1 b)
      exact ((frobRoot_eq_iff _ _ _).2 h2.symm).symm
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun b => ?_⟩
    · show (evalAdd (K₀ := FrobField Fq K₀ a) (Ω := AlgebraicClosure (FrobField Fq K₀ a))
        (Fintype.card Fq) (twistData ψ a).phiCoeffsG (Y 0) : AlgebraicClosure K₀) = 0
      rw [h 0, h0, map_zero]
      rfl
    · show (evalAdd (K₀ := FrobField Fq K₀ a) (Ω := AlgebraicClosure (FrobField Fq K₀ a))
        (Fintype.card Fq) (twistData ψ a).phiCoeffsG (Y (b + 1)) : AlgebraicClosure K₀) = Y b
      rw [h (b + 1)]
      have := h1 b
      simp only at this
      rw [this, twFrob_frobRoot]

theorem mem_tower_restr (φ : DrinfeldData Fq K₀) (a : ℕ) (X : ℕ → AlgebraicClosure K₀) :
    (show ℕ → AlgebraicClosure (FrobField Fq K₀ a) from X) ∈
        TateTower (AlgebraicClosure (FrobField Fq K₀ a)) (restrData φ a) ↔
      ((fun w => evalAdd (Fintype.card Fq) φ.phiCoeffsG w)^[ringChar Fq ^ a] (X 0) = 0 ∧
        ∀ b, (fun w => evalAdd (Fintype.card Fq) φ.phiCoeffsG w)^[ringChar Fq ^ a] (X (b + 1)) =
          X b) := by
  show (_ ∧ _) ↔ _
  simp only [evalAdd_restrData]
  exact Iff.rfl

end Root

/-! ### Refining a tower of `F^{∘m}` to a tower of `F` -/

section Unsub

variable {Ω : Type*}

/-- `X̃_c = F^{m-1-(c mod m)}(X_{⌊c/m⌋})`, so that `X̃_{mb+m-1} = X_b`. -/
def unsubT (F : Ω → Ω) (m : ℕ) (X : ℕ → Ω) : ℕ → Ω := fun c => F^[m - 1 - c % m] (X (c / m))

theorem unsubT_zero [Zero Ω] (F : Ω → Ω) {m : ℕ} (hm : 0 < m) (X : ℕ → Ω)
    (h0 : F^[m] (X 0) = 0) : F (unsubT F m X 0) = 0 := by
  simp only [unsubT, Nat.zero_mod, Nat.zero_div]
  rw [← Function.iterate_succ_apply' F, show (m - 1 - 0).succ = m by omega, h0]

theorem unsubT_succ (F : Ω → Ω) {m : ℕ} (hm : 0 < m) (X : ℕ → Ω)
    (h : ∀ b, F^[m] (X (b + 1)) = X b) (c : ℕ) : F (unsubT F m X (c + 1)) = unsubT F m X c := by
  simp only [unsubT]
  have hr := Nat.mod_lt c hm
  have hc := Nat.mod_add_div c m
  rcases Nat.lt_or_ge (c % m + 1) m with h1 | h1
  · have hq : (c + 1) / m = c / m ∧ (c + 1) % m = c % m + 1 :=
      (Nat.div_mod_unique hm).2 ⟨by omega, h1⟩
    rw [hq.1, hq.2, ← Function.iterate_succ_apply' F]
    congr 1
    omega
  · have hq : (c + 1) / m = c / m + 1 ∧ (c + 1) % m = 0 :=
      (Nat.div_mod_unique hm).2 ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hm⟩
    rw [hq.1, hq.2, ← Function.iterate_succ_apply' F, show (m - 1 - 0).succ = m by omega, h,
      show m - 1 - c % m = 0 by omega, Function.iterate_zero_apply]

theorem unsubT_sub (F : Ω → Ω) {m : ℕ} (hm : 0 < m) (X : ℕ → Ω) (b : ℕ) :
    unsubT F m X (m * b + (m - 1)) = X b := by
  have hq : (m * b + (m - 1)) / m = b ∧ (m * b + (m - 1)) % m = m - 1 :=
    (Nat.div_mod_unique hm).2 ⟨by ring, by omega⟩
  simp only [unsubT, hq.1, hq.2, Nat.sub_self, Function.iterate_zero_apply]

theorem unsubT_of_tower (F : Ω → Ω) {m : ℕ} (hm : 0 < m) (z : ℕ → Ω)
    (hz : ∀ c, F (z (c + 1)) = z c) : unsubT F m (fun b => z (m * b + (m - 1))) = z := by
  have hit : ∀ j c, F^[j] (z (c + j)) = z c := by
    intro j
    induction j with
    | zero => intro c; rfl
    | succ j ih =>
      intro c
      rw [Function.iterate_succ_apply', show c + (j + 1) = (c + 1) + j by omega, ih, hz]
  funext c
  simp only [unsubT]
  have hr := Nat.mod_lt c hm
  have hc := Nat.mod_add_div c m
  rw [show m * (c / m) + (m - 1) = c + (m - 1 - c % m) by omega, hit]

theorem unsubT_map (F G : Ω → Ω) (m : ℕ) (X : ℕ → Ω) (hG : ∀ x, G (F x) = F (G x)) :
    unsubT F m (fun b => G (X b)) = fun c => G (unsubT F m X c) := by
  funext c
  simp only [unsubT]
  exact ((Function.Commute.iterate_right (f := G) (g := F) (fun x => hG x) _) _).symm

theorem unsubT_add [Add Ω] (F : Ω → Ω) (m : ℕ) (hF : ∀ x y, F (x + y) = F x + F y)
    (X X' : ℕ → Ω) : unsubT F m (X + X') = unsubT F m X + unsubT F m X' := by
  have hit : ∀ j x y, F^[j] (x + y) = F^[j] x + F^[j] y := by
    intro j
    induction j with
    | zero => intro x y; rfl
    | succ j ih => intro x y; rw [Function.iterate_succ_apply', ih, hF,
        ← Function.iterate_succ_apply' F, ← Function.iterate_succ_apply' F]
  funext c
  simp only [unsubT, Pi.add_apply, hit]

end Unsub

end Columns

end DenisAxSchanuel
