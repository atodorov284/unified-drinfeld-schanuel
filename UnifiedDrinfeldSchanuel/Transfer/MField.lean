module

public import UnifiedDrinfeldSchanuel.Exponential.Basic
public import UnifiedDrinfeldSchanuel.Approx.GaussField
public import UnifiedDrinfeldSchanuel.Foundations.Setup

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Transport of the Drinfeld data to the ambient fields `L`, `M` (X4a-m1, X6a)

Setting: `K` is a `Fq`-algebra field (a `CinfField`), `Lc` a Gauss field with an isometric
`𝔽`-embedding `ιK : Lc → K` taking `θ` to `theta Fq K`, where `card 𝔽` is a power of `card Fq`.
Then `Fq` embeds in `𝔽` compatibly with `K`, `RatFunc Fq → K` factors through `Lc`, and any field
`E` with an injective ring map `ψ : Lc → E` becomes a `RatFunc Fq`-algebra with `θ ↦ ψ θ`. If `ψ`
is isometric and `E` complete ultrametric, `E` is a `KinfAlg`, and the Drinfeld data of `K` whose
coefficients lie in `ιK(Lc)` transport to `E`, so that `comp_series` and `exists_approximants`
apply over `E`.
-/

namespace DenisAxSchanuel

open Polynomial

section MFieldEmb

variable {Fq : Type*} [Field Fq] [Fintype Fq] {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
  {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra 𝔽 K]

/-- `Fq` embeds in `𝔽` compatibly with `K` when `card 𝔽` is a power of `card Fq`. -/
theorem exists_constEmb (hk : ∃ k : ℕ, Fintype.card 𝔽 = Fintype.card Fq ^ k) :
    ∃ ε : Fq →+* 𝔽, ∀ c : Fq, algebraMap 𝔽 K (ε c) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) := by
  classical
  obtain ⟨k, hk⟩ := hk
  have hroot : ∀ c : Fq, (algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) ^
      Fintype.card 𝔽 = algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) := by
    intro c
    rw [hk, ← map_pow, ← map_pow, FiniteField.pow_card_pow]
  have hmem : ∀ x : K, x ^ Fintype.card 𝔽 = x → ∃ y : 𝔽, algebraMap 𝔽 K y = x := by
    intro x hx
    let pol : K[X] := X ^ Fintype.card 𝔽 - X
    have hdeg : pol.natDegree = Fintype.card 𝔽 := by
      have h1 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
      exact Polynomial.natDegree_X_pow_sub_X h1
    have hne : pol ≠ 0 := by
      intro h
      have h1 : 1 < Fintype.card 𝔽 := Fintype.one_lt_card
      rw [h, Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : (Finset.univ.image (algebraMap 𝔽 K)) ⊆ pol.roots.toFinset := by
      intro z hz
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      simp [pol, IsRoot, ← map_pow, FiniteField.pow_card]
    have hcard : (Finset.univ.image (algebraMap 𝔽 K)).card = pol.roots.toFinset.card := by
      apply le_antisymm (Finset.card_le_card hsub)
      calc pol.roots.toFinset.card ≤ Multiset.card pol.roots := Multiset.toFinset_card_le _
        _ ≤ pol.natDegree := Polynomial.card_roots' pol
        _ = Fintype.card 𝔽 := hdeg
        _ = (Finset.univ.image (algebraMap 𝔽 K)).card := by
          rw [Finset.card_image_of_injective _ (algebraMap 𝔽 K).injective]
          simp
    have hx' : x ∈ pol.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      simp [pol, IsRoot, hx]
    rw [← Finset.eq_of_subset_of_card_le hsub hcard.ge] at hx'
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx'
    exact ⟨y, hy⟩
  choose f hf using fun c : Fq => hmem _ (hroot c)
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · apply (algebraMap 𝔽 K).injective
    simp [hf]
  · intro x y
    apply (algebraMap 𝔽 K).injective
    simp [hf]
  · apply (algebraMap 𝔽 K).injective
    simp [hf]
  · intro x y
    apply (algebraMap 𝔽 K).injective
    simp [hf]

end MFieldEmb

section MFieldHom

variable {Fq : Type*} [Field Fq] [Fintype Fq] {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
  {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [Algebra 𝔽 K]
  {Lc : Type*} [Field Lc] [Algebra 𝔽 Lc]

/-- The ring map `Fq[X] → Lc` sending `X` to `θ` and `Fq` through `ε`. -/
noncomputable def constPolyHom (ε : Fq →+* 𝔽) (θ : Lc) : Fq[X] →+* Lc :=
  Polynomial.eval₂RingHom ((algebraMap 𝔽 Lc).comp ε) θ

theorem comp_constPolyHom (ε : Fq →+* 𝔽) (ιK : Lc →ₐ[𝔽] K) (θ : Lc) (hθ : ιK θ = theta Fq K)
    (hε : ∀ c : Fq, algebraMap 𝔽 K (ε c) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) :
    (ιK : Lc →+* K).comp (constPolyHom ε θ) =
      (algebraMap (RatFunc Fq) K).comp (algebraMap Fq[X] (RatFunc Fq)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [constPolyHom, hε, RatFunc.algebraMap_C]
  · simp [constPolyHom, hθ, theta, RatFunc.algebraMap_X]

theorem constPolyHom_ne_zero (ε : Fq →+* 𝔽) (ιK : Lc →ₐ[𝔽] K) (θ : Lc)
    (hθ : ιK θ = theta Fq K)
    (hε : ∀ c : Fq, algebraMap 𝔽 K (ε c) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) {p : Fq[X]} (hp : p ≠ 0) :
    constPolyHom ε θ p ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => f p) (comp_constPolyHom ε ιK θ hθ hε)
  simp only [RingHom.comp_apply, h, map_zero] at h1
  have h2 : algebraMap Fq[X] (RatFunc Fq) p = 0 :=
    (algebraMap (RatFunc Fq) K).injective (by simpa using h1.symm)
  exact hp (IsFractionRing.injective Fq[X] (RatFunc Fq) (h2.trans (map_zero _).symm))

/-- The ring map `RatFunc Fq → Lc` with `X ↦ θ`, `c ↦ ε c`. -/
noncomputable def ratHom (ε : Fq →+* 𝔽) (ιK : Lc →ₐ[𝔽] K) (θ : Lc) (hθ : ιK θ = theta Fq K)
    (hε : ∀ c : Fq, algebraMap 𝔽 K (ε c) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) : RatFunc Fq →+* Lc :=
  RatFunc.liftRingHom (constPolyHom ε θ) (fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact constPolyHom_ne_zero ε ιK θ hθ hε (nonZeroDivisors.ne_zero hp))

theorem ιK_comp_ratHom (ε : Fq →+* 𝔽) (ιK : Lc →ₐ[𝔽] K) (θ : Lc) (hθ : ιK θ = theta Fq K)
    (hε : ∀ c : Fq, algebraMap 𝔽 K (ε c) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) :
    (ιK : Lc →+* K).comp (ratHom ε ιK θ hθ hε) = algebraMap (RatFunc Fq) K := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors Fq[X])
  rw [RingHom.comp_assoc]
  unfold ratHom
  rw [RatFunc.liftRingHom_comp_algebraMap]
  exact comp_constPolyHom ε ιK θ hθ hε

theorem ratHom_X (ε : Fq →+* 𝔽) (ιK : Lc →ₐ[𝔽] K) (θ : Lc) (hθ : ιK θ = theta Fq K)
    (hε : ∀ c : Fq, algebraMap 𝔽 K (ε c) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)) :
    ratHom ε ιK θ hθ hε RatFunc.X = θ := by
  unfold ratHom
  rw [← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]
  simp [constPolyHom]

end MFieldHom

section MFieldTransport

variable {Fq : Type*} [Field Fq] [Fintype Fq]
  {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
  {Lc : Type*} [Field Lc]
  {E : Type*} [Field E] [Algebra (RatFunc Fq) E]

/-- Data of a transport `K ⊇ ιK(Lc) → E`: `ρ : RatFunc Fq → Lc` with `ιK ∘ ρ` the structure map
of `K`, and `ψ : Lc → E` with `ψ ∘ ρ` the structure map of `E`. -/
structure MTransport (Fq K Lc E : Type*) [Field Fq] [Fintype Fq] [Field K]
    [Algebra (RatFunc Fq) K] [Field Lc] [Field E] [Algebra (RatFunc Fq) E] where
  ρ : RatFunc Fq →+* Lc
  ιK : Lc →+* K
  ψ : Lc →+* E
  hK : ιK.comp ρ = algebraMap (RatFunc Fq) K
  hE : ψ.comp ρ = algebraMap (RatFunc Fq) E

namespace MTransport

variable (T : MTransport Fq K Lc E)

theorem theta_E (θ : Lc) (hθ : T.ρ RatFunc.X = θ) : theta Fq E = T.ψ θ := by
  rw [← hθ]
  unfold theta
  rw [← T.hE]
  rfl

theorem theta_K (θ : Lc) (hθ : T.ρ RatFunc.X = θ) : theta Fq K = T.ιK θ := by
  rw [← hθ]
  unfold theta
  rw [← T.hK]
  rfl

/-- Transport of a Drinfeld datum with coefficients lifted to `Lc`. -/
noncomputable def data (φ : DrinfeldData Fq K) (κt : ℕ → Lc) (hκt : ∀ j, T.ιK (κt j) = φ.κ j) :
    DrinfeldData Fq E where
  s := φ.s
  s_pos := φ.s_pos
  r := φ.r
  r_pos := φ.r_pos
  κ := fun j => T.ψ (κt j)
  κ_alg := by
    intro j
    obtain ⟨p, hp0, hp⟩ := φ.κ_alg j
    refine ⟨p, hp0, ?_⟩
    have h1 : Polynomial.eval₂ T.ρ (κt j) p = 0 := by
      apply T.ιK.injective
      rw [Polynomial.hom_eval₂, T.hK, hκt, map_zero]
      simpa [Polynomial.aeval_def] using hp
    rw [Polynomial.aeval_def, ← T.hE, ← Polynomial.hom_eval₂ p T.ρ T.ψ (κt j), h1, map_zero]
  κ_top := by
    intro h
    have : κt φ.r = 0 := T.ψ.injective (by simpa using h)
    apply φ.κ_top
    rw [← hκt, this, map_zero]
  κ_supp := by
    intro j hj
    have : κt j = 0 := T.ιK.injective (by rw [hκt, φ.κ_supp j hj, map_zero])
    simp [this]

theorem data_Q0 (φ : DrinfeldData Fq K) (κt : ℕ → Lc) (hκt : ∀ j, T.ιK (κt j) = φ.κ j) :
    (T.data φ κt hκt).Q0 = φ.Q0 := rfl

theorem data_expCoeff (φ : DrinfeldData Fq K) (κt : ℕ → Lc) (hκt : ∀ j, T.ιK (κt j) = φ.κ j)
    (θ : Lc) (hθ : T.ρ RatFunc.X = θ) (cexp : ℕ → Lc)
    (hcexp : ∀ m, T.ιK (cexp m) = φ.expCoeff m) (m : ℕ) :
    (T.data φ κt hκt).expCoeff m = T.ψ (cexp m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | n
    · have h0 : cexp 0 = 1 := T.ιK.injective (by rw [hcexp, map_one]; simp [DrinfeldData.expCoeff])
      rw [h0, map_one]
      simp [DrinfeldData.expCoeff]
    · have hθE := T.theta_E θ hθ
      have hθK := T.theta_K θ hθ
      have hK : T.ιK (cexp (n + 1)) = T.ιK ((θ ^ (φ.Q0 ^ (n + 1)) - θ)⁻¹ *
          ∑ j ∈ Finset.range (min (n + 1) φ.r), κt (j + 1) * cexp (n - j) ^ (φ.Q0 ^ (j + 1))) := by
        rw [hcexp, DrinfeldData.expCoeff]
        simp only [map_mul, map_inv₀, map_sub, map_pow, map_sum, hκt, hcexp, ← hθK]
      have hc := T.ιK.injective hK
      rw [hc, DrinfeldData.expCoeff]
      simp only [map_mul, map_inv₀, map_sub, map_pow, map_sum]
      rw [hθE]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j hj => ?_)
      have := ih (n - j) (by omega)
      show T.ψ (κt (j + 1)) * (T.data φ κt hκt).expCoeff (n - j) ^ _ = _
      rw [this]
      rfl

theorem data_funCoeff (φ : DrinfeldData Fq K) (κt : ℕ → Lc) (hκt : ∀ j, T.ιK (κt j) = φ.κ j)
    (θ : Lc) (hθ : T.ρ RatFunc.X = θ) (cexp : ℕ → Lc)
    (hcexp : ∀ m, T.ιK (cexp m) = φ.expCoeff m) (cf : ℕ → ℕ → Lc)
    (hcf : ∀ b m, T.ιK (cf b m) = φ.funCoeff b m) (b m : ℕ) :
    (T.data φ κt hκt).funCoeff b m = T.ψ (cf b m) := by
  have hθE := T.theta_E θ hθ
  have hθK := T.theta_K θ hθ
  have hK : T.ιK (cf b m) = T.ιK (cexp m * θ⁻¹ ^ ((b + 1) * φ.Q0 ^ m)) := by
    rw [hcf]
    simp only [DrinfeldData.funCoeff, map_mul, map_pow, map_inv₀, hcexp, ← hθK]
  have hc := T.ιK.injective hK
  rw [hc]
  unfold DrinfeldData.funCoeff
  rw [T.data_expCoeff φ κt hκt θ hθ cexp hcexp m, hθE]
  simp only [map_mul, map_pow, map_inv₀]
  rfl

end MTransport

end MFieldTransport

section MFieldKinf

variable {Fq : Type*} [Field Fq] [Fintype Fq]
  {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]
  {Lc : Type*} [NormedField Lc]
  {E : Type*} [NormedField E] [Algebra (RatFunc Fq) E]

/-- A complete ultrametric field `E` receiving an isometric copy of `Lc ⊆ K` is a `KinfAlg`. -/
theorem MTransport.kinfAlg (T : MTransport Fq K Lc E) (hιK : ∀ x, ‖T.ιK x‖ = ‖x‖)
    (hψ : ∀ x, ‖T.ψ x‖ = ‖x‖) (hU : IsUltrametricDist E) (hC : CompleteSpace E) :
    KinfAlg Fq E where
  ultrametric := hU
  complete := hC
  norm_theta := by
    have h1 : theta Fq E = T.ψ (T.ρ RatFunc.X) := T.theta_E _ rfl
    have h2 : theta Fq K = T.ιK (T.ρ RatFunc.X) := T.theta_K _ rfl
    rw [h1, hψ, ← hιK, ← h2]
    exact CinfField.norm_theta
  norm_const := by
    intro c hc
    have h1 : algebraMap (RatFunc Fq) E (algebraMap Fq (RatFunc Fq) c) =
        T.ψ (T.ρ (algebraMap Fq (RatFunc Fq) c)) := by
      rw [← T.hE]; rfl
    have h2 : algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) =
        T.ιK (T.ρ (algebraMap Fq (RatFunc Fq) c)) := by
      rw [← T.hK]; rfl
    rw [h1, hψ, ← hιK, ← h2]
    exact CinfField.norm_const c hc

end MFieldKinf

section MFieldCore


variable {Fq : Type*} [Field Fq] [Fintype Fq] {𝔽 : Type} [Field 𝔽] {m : ℕ}

/-- The polynomial matrix `P` of (comp) in the coordinates of `special`: `θI` the coordinate of
`θ`, `lI` that of `κ_r^{-1}` and `lk k` that of `κ_k`. -/
noncomputable def mfP (r Q0 : ℕ) (θI lI : Fin m) (lk : ℕ → Fin m) :
    Matrix (Fin r) (Fin r) (Polynomial (MvPolynomial (Fin m) 𝔽)) :=
  Matrix.of fun j k => if j.1 + 1 < r then (if k.1 = j.1 + 1 then 1 else 0)
    else Polynomial.C (MvPolynomial.X lI ^ Q0 : MvPolynomial (Fin m) 𝔽) *
      (if k.1 = 0 then Polynomial.X - Polynomial.C (MvPolynomial.X θI ^ Q0 : MvPolynomial (Fin m) 𝔽)
       else -Polynomial.C (MvPolynomial.X (lk k.1) ^ Q0 : MvPolynomial (Fin m) 𝔽))

/-- The column `B` of (comp). -/
noncomputable def mfB (r Q0 : ℕ) (lI kobs : Fin m) :
    Fin r → Polynomial (MvPolynomial (Fin m) 𝔽) := fun j =>
  if j.1 + 1 = r then Polynomial.C (MvPolynomial.X lI ^ Q0 * MvPolynomial.X kobs ^ Q0 : MvPolynomial (Fin m) 𝔽) else 0

/-- Determinant of a shift matrix with arbitrary last row (copy of the private `det_shift_last`). -/
theorem mf_det_shift_last {R : Type*} [CommRing R] (N : ℕ) (hN : 0 < N)
    (a : Fin N → R) :
    (Matrix.of fun i j : Fin N =>
      if i.1 + 1 < N then (if j.1 = i.1 + 1 then (1 : R) else 0) else a j).det =
      (-1) ^ (N - 1) * a ⟨0, hN⟩ := by
  rcases N with _ | n
  · omega
  · let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j =>
      if i.1 + 1 < n + 1 then (if j.1 = i.1 + 1 then (1 : R) else 0) else a j
    change M.det = (-1) ^ (n + 1 - 1) * a ⟨0, Nat.succ_pos n⟩
    let Nmat : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M.submatrix id (finRotate (n + 1))
    have hperm := Matrix.det_permute' (finRotate (n + 1)) M
    have hsign : (Equiv.Perm.sign (finRotate (n + 1)) : R) = (-1 : R) ^ (n + 1 - 1) := by
      have h := sign_finRotate (n + 1)
      have h' := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) h
      simpa using h'
    have hsq : (Equiv.Perm.sign (finRotate (n + 1)) : R) *
        (Equiv.Perm.sign (finRotate (n + 1)) : R) = 1 := by
      rw [hsign, ← pow_add]
      rw [show (n + 1 - 1) + (n + 1 - 1) = 2 * (n + 1 - 1) by ring, pow_mul]
      norm_num
    have hdiag : ∀ i : Fin (n + 1), Nmat i i =
        if i = Fin.last n then a ⟨0, Nat.succ_pos n⟩ else 1 := by
      intro i
      by_cases hi : i = Fin.last n
      · subst hi
        simp [Nmat, M, finRotate_last]
      · have hilt : i.1 < n := Fin.val_lt_last hi
        have hadd : (i + 1 : Fin (n + 1)).1 = i.1 + 1 := Fin.val_add_one_of_lt hilt
        simp [Nmat, M, hi, hilt, hadd]
    have hlow : Nmat.IsLowerTriangular := by
      intro i j hij
      have hilt : i.1 < j.1 := hij
      have hilast : i ≠ Fin.last n := by
        intro h; subst h; exact not_lt_of_ge (Fin.le_last j) hij
      have hi_lt : i.1 + 1 < n + 1 := by
        have := Fin.val_lt_last hilast; omega
      simp only [Nmat, Matrix.submatrix_apply, id, M, Matrix.of_apply]
      rw [if_pos hi_lt]
      have hrot_ne : (finRotate (n + 1) j).1 ≠ i.1 + 1 := by
        by_cases hj : j = Fin.last n
        · subst hj
          rw [finRotate_last]
          simp only [Fin.val_zero]
          omega
        · rw [coe_finRotate_of_ne_last hj]
          omega
      rw [if_neg hrot_ne]
    have hdetN : Nmat.det = a ⟨0, Nat.succ_pos n⟩ := by
      rw [Matrix.det_of_lowerTriangular Nmat hlow]
      rw [Finset.prod_eq_single (Fin.last n)]
      · rw [hdiag (Fin.last n)]
        simp
      · intro b hb hbne
        rw [hdiag b]
        simp [hbne]
      · intro hbad
        exact absurd (Finset.mem_univ _) hbad
    calc M.det = 1 * M.det := (one_mul _).symm
      _ = ((Equiv.Perm.sign (finRotate (n + 1)) : R) *
            (Equiv.Perm.sign (finRotate (n + 1)) : R)) * M.det := by rw [hsq]
      _ = (Equiv.Perm.sign (finRotate (n + 1)) : R) * Nmat.det := by
          dsimp only [Nmat]
          rw [hperm]
          ring
      _ = (-1 : R) ^ (n + 1 - 1) * a ⟨0, Nat.succ_pos n⟩ := by
          rw [hdetN, hsign]

theorem mfP_det (r Q0 : ℕ) (hr : 0 < r) (θI lI : Fin m) (lk : ℕ → Fin m) :
    (mfP (𝔽 := 𝔽) r Q0 θI lI lk).det =
      Polynomial.C (MvPolynomial.C ((-1 : 𝔽) ^ (r - 1)) * MvPolynomial.X lI ^ Q0) *
        (Polynomial.X - Polynomial.C (MvPolynomial.X θI ^ Q0 : MvPolynomial (Fin m) 𝔽)) := by
  have h := mf_det_shift_last r hr (fun j : Fin r => Polynomial.C (MvPolynomial.X lI ^ Q0 : MvPolynomial (Fin m) 𝔽) *
      (if j.1 = 0 then Polynomial.X - Polynomial.C (MvPolynomial.X θI ^ Q0 : MvPolynomial (Fin m) 𝔽)
       else -Polynomial.C (MvPolynomial.X (lk j.1) ^ Q0 : MvPolynomial (Fin m) 𝔽)) : Fin r → Polynomial (MvPolynomial (Fin m) 𝔽))
  have h2 : mfP (𝔽 := 𝔽) r Q0 θI lI lk = Matrix.of fun i j : Fin r =>
      if i.1 + 1 < r then (if j.1 = i.1 + 1 then (1 : Polynomial (MvPolynomial (Fin m) 𝔽)) else 0)
      else (fun j : Fin r => Polynomial.C (MvPolynomial.X lI ^ Q0 : MvPolynomial (Fin m) 𝔽) *
      (if j.1 = 0 then Polynomial.X - Polynomial.C (MvPolynomial.X θI ^ Q0 : MvPolynomial (Fin m) 𝔽)
       else -Polynomial.C (MvPolynomial.X (lk j.1) ^ Q0 : MvPolynomial (Fin m) 𝔽))) j := rfl
  rw [h2, h]
  simp only [Nat.zero_eq, if_true]
  have : ((-1 : Polynomial (MvPolynomial (Fin m) 𝔽)) ^ (r - 1)) =
      Polynomial.C (MvPolynomial.C ((-1 : 𝔽) ^ (r - 1))) := by
    simp
  rw [this, map_mul, map_pow]
  ring


theorem mfP_eval {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [Algebra 𝔽 M]
    (φ : DrinfeldData Fq M) (θI lI : Fin m) (lk : ℕ → Fin m) (x : Fin m → M)
    (hθ : x θI = theta Fq M) (hI : x lI = (φ.κ φ.r)⁻¹) (hk : ∀ k, x (lk k) = φ.κ k)
    (j k : Fin φ.r) :
    Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom (mfP (𝔽 := 𝔽) φ.r φ.Q0 θI lI lk j k) =
      φ.Amat j k := by
  unfold mfP DrinfeldData.Amat
  by_cases hj : j.1 + 1 < φ.r
  · simp only [Matrix.of_apply, if_pos hj]
    split_ifs <;> simp
  · simp only [Matrix.of_apply, if_neg hj]
    by_cases hk0 : k.1 = 0
    · simp [hk0, hI, hθ]
      left; rw [← map_pow, inv_pow]
    · simp [hk0, hI, hk]
      left; rw [← map_pow, inv_pow]

theorem mfB_eval {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [Algebra 𝔽 M]
    (φ : DrinfeldData Fq M) (lI kobs : Fin m) (x : Fin m → M)
    (hI : x lI = (φ.κ φ.r)⁻¹) (u : M) (hobs : x kobs = φ.expVal u) (j : Fin φ.r) :
    Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom (mfB (𝔽 := 𝔽) φ.r φ.Q0 lI kobs j) =
      Polynomial.C (φ.bvec (φ.expVal u) j) := by
  unfold mfB DrinfeldData.bvec
  by_cases hj : j.1 + 1 = φ.r
  · simp [hj, hI, hobs]
    left; rw [← map_pow, inv_pow]
  · simp [hj]

end MFieldCore

section MFieldFrob

variable {M : Type*} [CommRing M] {p : ℕ} [Fact p.Prime] [CharP M p]

theorem mf_cp_mul {k B : ℕ} (hk : B = p ^ k) (f g : PowerSeries M) :
    coeffPow B (f * g) = coeffPow B f * coeffPow B g := by
  ext n
  simp only [coeffPow, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  subst hk
  have : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → M), (∑ i ∈ s, F i) ^ (p ^ k) = ∑ i ∈ s, F i ^ (p ^ k) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (pow_pos (Fact.out : Nat.Prime p).pos k).ne']
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]
  rw [this]
  simp only [mul_pow]

theorem mf_cp_sub {k B : ℕ} (hk : B = p ^ k) (f g : PowerSeries M) :
    coeffPow B (f - g) = coeffPow B f - coeffPow B g := by
  ext n
  simp only [coeffPow, PowerSeries.coeff_mk, map_sub]
  subst hk
  rw [sub_pow_char_pow]

theorem mf_cp_C {B : ℕ} (hB : B ≠ 0) (a : M) :
    coeffPow B (PowerSeries.C a) = PowerSeries.C (a ^ B) := by
  ext n
  rw [coeffPow, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs
  · rfl
  · exact zero_pow hB

theorem mf_cp_X {B : ℕ} (hB : B ≠ 0) : coeffPow B (PowerSeries.X : PowerSeries M) = PowerSeries.X := by
  ext n
  simp only [coeffPow, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  split_ifs <;> simp [zero_pow hB]

theorem mf_cp_one {B : ℕ} (hB : B ≠ 0) : coeffPow B (1 : PowerSeries M) = 1 := by
  have := mf_cp_C (M := M) hB 1
  simpa using this

theorem mf_cp_zero {B : ℕ} (hB : B ≠ 0) : coeffPow B (0 : PowerSeries M) = 0 := by
  have := mf_cp_C (M := M) hB 0
  simpa [zero_pow hB] using this

variable {Fq : Type*} {𝔽 : Type} [Field 𝔽] [Algebra 𝔽 M] {m : ℕ}

theorem mfP_frob {k : ℕ} (r Q0 : ℕ) (hk : Q0 = p ^ k) (θI lI : Fin m) (lk : ℕ → Fin m)
    (x : Fin m → M) (j k' : Fin r) :
    coeffPow Q0 ((Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom
      (mfP (𝔽 := 𝔽) r Q0 θI lI lk j k') : Polynomial M) : PowerSeries M) =
      ((Polynomial.mapRingHom (MvPolynomial.aeval (fun t => x t ^ Q0)).toRingHom
        (mfP (𝔽 := 𝔽) r Q0 θI lI lk j k') : Polynomial M) : PowerSeries M) := by
  have hB : Q0 ≠ 0 := by
    rw [hk]; exact pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  have hent1 : ∀ a b : M, coeffPow Q0 ((Polynomial.C a * (Polynomial.X - Polynomial.C b) :
      Polynomial M) : PowerSeries M) =
      ((Polynomial.C (a ^ Q0) * (Polynomial.X - Polynomial.C (b ^ Q0)) : Polynomial M) :
        PowerSeries M) := by
    intro a b
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X]
    rw [mf_cp_mul hk, mf_cp_sub hk, mf_cp_C hB, mf_cp_C hB, mf_cp_X hB]
  have hent2 : ∀ a b : M, coeffPow Q0 ((Polynomial.C a * (-Polynomial.C b) :
      Polynomial M) : PowerSeries M) =
      ((Polynomial.C (a ^ Q0) * (-Polynomial.C (b ^ Q0)) : Polynomial M) : PowerSeries M) := by
    intro a b
    simp only [Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_C]
    rw [mf_cp_mul hk, show -(PowerSeries.C b) = 0 - PowerSeries.C b by ring, mf_cp_sub hk,
      mf_cp_zero hB, mf_cp_C hB, mf_cp_C hB]
    ring
  have e1 : ∀ (y : Fin m → M) (c : MvPolynomial (Fin m) 𝔽),
      Polynomial.mapRingHom (MvPolynomial.aeval y).toRingHom (Polynomial.C c) =
        Polynomial.C (MvPolynomial.aeval y c) := fun y c => Polynomial.map_C _
  have e2 : ∀ (y : Fin m → M), Polynomial.mapRingHom (MvPolynomial.aeval y).toRingHom
      (Polynomial.X : Polynomial (MvPolynomial (Fin m) 𝔽)) = Polynomial.X :=
    fun y => Polynomial.map_X _
  have e3 : ∀ (y : Fin m → M) (l : Fin m), MvPolynomial.aeval y
      (MvPolynomial.X l ^ Q0 : MvPolynomial (Fin m) 𝔽) = y l ^ Q0 := fun y l => by simp
  unfold mfP
  simp only [Matrix.of_apply]
  by_cases hj : j.1 + 1 < r
  · simp only [if_pos hj]
    split_ifs
    · simpa using (mf_cp_one (M := M) hB)
    · simpa using (mf_cp_zero (M := M) hB)
  · simp only [if_neg hj]
    split_ifs
    · simp only [map_mul, map_sub, e1, e2, e3]
      rw [hent1, ← pow_mul, ← pow_mul]
    · simp only [map_mul, map_neg, e1, e3]
      rw [hent2, ← pow_mul, ← pow_mul]

theorem mfB_frob {k : ℕ} (r Q0 : ℕ) (hk : Q0 = p ^ k) (lI kobs : Fin m)
    (x : Fin m → M) (j : Fin r) :
    coeffPow Q0 ((Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom
      (mfB (𝔽 := 𝔽) r Q0 lI kobs j) : Polynomial M) : PowerSeries M) =
      ((Polynomial.mapRingHom (MvPolynomial.aeval (fun t => x t ^ Q0)).toRingHom
        (mfB (𝔽 := 𝔽) r Q0 lI kobs j) : Polynomial M) : PowerSeries M) := by
  have hB : Q0 ≠ 0 := by
    rw [hk]; exact pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  unfold mfB
  by_cases hj : j.1 + 1 = r
  · simp only [if_pos hj]
    have e1 : ∀ (y : Fin m → M) (c : MvPolynomial (Fin m) 𝔽),
        Polynomial.mapRingHom (MvPolynomial.aeval y).toRingHom (Polynomial.C c) =
          Polynomial.C (MvPolynomial.aeval y c) := fun y c => Polynomial.map_C _
    have e3 : ∀ (y : Fin m → M), MvPolynomial.aeval y
        (MvPolynomial.X lI ^ Q0 * MvPolynomial.X kobs ^ Q0 : MvPolynomial (Fin m) 𝔽) =
          y lI ^ Q0 * y kobs ^ Q0 := fun y => by simp
    rw [e1, e1, e3, e3, Polynomial.coe_C, Polynomial.coe_C, mf_cp_C hB]
    simp only [mul_pow, ← pow_mul]
  · simp only [if_neg hj, map_zero, Polynomial.coe_zero]
    exact mf_cp_zero hB

end MFieldFrob

section MFieldComp

variable {Fq : Type*} [Field Fq] [Fintype Fq] {𝔽 : Type} [Field 𝔽] {m : ℕ}
  {M : Type*} [NormedField M] [Algebra (RatFunc Fq) M] [KinfAlg Fq M] [Algebra 𝔽 M]

/-- The base (comp) of `comp_series` in the coordinates `x`. -/
theorem mf_comp_core (φ : DrinfeldData Fq M) (θI lI kobs : Fin m) (lk : ℕ → Fin m)
    (x : Fin m → M) (hθ : x θI = theta Fq M) (hI : x lI = (φ.κ φ.r)⁻¹)
    (hk : ∀ k, x (lk k) = φ.κ k) (u : M) (hobs : x kobs = φ.expVal u) (j : Fin φ.r) :
    coeffPow φ.Q0 (φ.Gcol u j) =
      ∑ k, ((Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom
          (mfP (𝔽 := 𝔽) φ.r φ.Q0 θI lI lk j k) : Polynomial M) : PowerSeries M) * φ.Gcol u k +
        ((Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom
          (mfB (𝔽 := 𝔽) φ.r φ.Q0 lI kobs j) : Polynomial M) : PowerSeries M) := by
  rw [φ.comp_series u j, mfB_eval φ lI kobs x hI u hobs j, Polynomial.coe_C]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mfP_eval φ θI lI lk x hθ hI hk j k]

end MFieldComp

section MFieldAnalysis

variable {L : Type*} [NormedField L] {M : Type*} [NormedField M]

/-- An isometric ring map between complete ultrametric fields commutes with `tsum`. -/
theorem tsum_map_isometry [IsUltrametricDist L] [IsUltrametricDist M] [CompleteSpace L]
    [CompleteSpace M] (ι : L →+* M) (hι : ∀ x, ‖ι x‖ = ‖x‖) (f : ℕ → L) :
    ι (∑' n, f n) = ∑' n, ι (f n) := by
  have hcont : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hι).continuous
  by_cases hs : Summable f
  · exact (hs.hasSum.map ι hcont).tsum_eq.symm
  · have hs' : ¬ Summable (fun n => ι (f n)) := by
      intro h
      apply hs
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero] at h ⊢
      rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
      simpa [hι] using h
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

/-- `discNorm` is invariant under an isometric coefficient map. -/
theorem discNorm_map_isometry (ι : L →+* M) (hι : ∀ x, ‖ι x‖ = ‖x‖) (ρ : ℝ)
    (f : PowerSeries L) : discNorm ρ (PowerSeries.map ι f) = discNorm ρ f := by
  unfold discNorm
  rw [PowerSeries.gaussNorm_eq, PowerSeries.gaussNorm_eq]
  congr 1
  funext i
  simp [hι]

theorem discNorm_neg' (ρ : ℝ) (f : PowerSeries L) : discNorm ρ (-f) = discNorm ρ f := by
  unfold discNorm
  rw [PowerSeries.gaussNorm_eq, PowerSeries.gaussNorm_eq]
  congr 1
  funext i
  simp

end MFieldAnalysis

end DenisAxSchanuel
