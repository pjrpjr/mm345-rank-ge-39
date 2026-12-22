module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.T425Transfer
public import YangBounds.C425Koszul

@[expose] public section

/-!
# `⟨4,2,5⟩`: Satz C for the profile 5-6b

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: Satz C for the profile 5-6b, used by `C425End.lean`. Needed for the end
theorems `yang_plus_one_all`, `plus_one_bundle`, `rank_four_two_five_eq_32`
(`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/C425Satz.lean` (stage E2 there). Declarations that no end
theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below refer
to that origin.

Source: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §7.3 (C1–C6), restricted to
the case that Q1 leaves open (`erkundung/n2n/chatgpt-gegenlesung-q1-425.md` §5). The
polynomial algebra (C4–C6) is `C425Koszul.lean`; the change of base point is stage E3
(`T425Transfer.lean`).

## Setting

`alg : BilinearAlgorithm K 4 2 5 r` is a normal form with base point `e₀`, `u = a(e₀)`,
`𝓑 = b(Y)`, `J = u ⊙ 𝓑`. A full multiplier is `μ ∈ 𝔐(X)` (`transp alg ⊤`), `μ ≠ 0`; the
return map `E = retE` is defined by `b(E x) = μ ⊙ a(x)` (prose §4.1). `y′` is a vector with
`b(y′) ∉ μ ⊙ a(X)`, i.e. `y′ ∉ E X`. The quadric space is
`𝔔(μ) = ⟨μ ⊙ a(x) ⊙ a(x′)⟩` (`quadSp`), and `X′ = {x : a(x) ⊙ b(y′) ∈ 𝔔}` (`xPrime`).

## Main results

* `ten_le_finrank_Hq` (C1–C6 at a good base point): with (SN1), (SN2), (QuadPolar),
  `dim D ≤ 1`, `l ≤ 6` and `e₀ ∉ X′`, the rank of Yang's `H` is at least 10.
* `xPrime_ne_top` (C2): at `l = 6`, `X′ ≠ X`.
* `satzC425NF_holds`, `satzC425_holds`: the hypotheses `SatzC425NF` and `SatzC425` of
  stage E1 hold. The new base point outside `X′` comes from stage E3
  (`satzC425NF_of_rebase_not_mem`); there `h = 9` (`satzC425_premises_rebase`), which
  contradicts `h ≥ 10`. `C425End.lean` combines `satzC425_holds` with Satz A.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace C425

open Module YangN4Haupt Rect Square N4 N425 T425 Matrix MvPolynomial

universe u

/-! ## The return map of a full multiplier and the quadric space -/

section Objects

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)

/-- The quadric space `𝔔(μ) = ⟨μ ⊙ a(x) ⊙ a(x′)⟩` (prose C1). -/
def quadSp (μ : Fin r → K) : Submodule K (Fin r → K) :=
  Submodule.span K {v | ∃ x x', v = μ * aLin alg x * aLin alg x'}

theorem mul_mem_quadSp (μ : Fin r → K) (x x' : Fin 4 → K) :
    μ * aLin alg x * aLin alg x' ∈ quadSp alg μ :=
  Submodule.subset_span ⟨x, x', rfl⟩

/-- **The return map of a full multiplier** (prose §4.1): `b(E x) = μ ⊙ a(x)`. -/
noncomputable def retE {μ : Fin r → K} (hμ : μ ∈ transp alg ⊤) :
    (Fin 4 → K) →ₗ[K] (Fin 5 → K) :=
  (LinearEquiv.ofInjective (bmap alg) (bmap_injective alg)).symm.toLinearMap ∘ₗ
    (mulL μ ∘ₗ aLin alg).codRestrict (LinearMap.range (bmap alg))
      (fun x => hμ x Submodule.mem_top)

variable {μ : Fin r → K} (hμ : μ ∈ transp alg ⊤)

theorem bmap_retE (x : Fin 4 → K) : bmap alg (retE alg hμ x) = μ * aLin alg x := by
  rw [retE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← LinearEquiv.ofInjective_apply (h := bmap_injective alg), LinearEquiv.apply_symm_apply]
  rfl

theorem beta_retE (t : Fin r) (x : Fin 4 → K) :
    alg.beta t (emb (retE alg hμ x)) = μ t * aform alg t x := by
  have h := congrFun (bmap_retE alg hμ x) t
  rw [bmap_apply] at h
  exact h

/-- **`E` is injective** (prose §4.1, from (SN)): a nonzero `x` with `μ ⊙ a(x) = 0` would give
`a(x) ⊙ b(E x′) = 0` for all `x′`, so `E = 0` by (SN), and then `μ ⊙ u = 0`. -/
theorem retE_injective (h1 : SN1 alg) (h2 : SN2 alg) (hμ0 : μ ≠ 0) :
    Function.Injective (retE alg hμ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hx0
  apply hμ0
  have h0 : ∀ t, μ t * aform alg t x = 0 := by
    intro t
    have := congrFun (bmap_retE alg hμ x) t
    rw [hx, map_zero, Pi.zero_apply] at this
    rw [this]
    rfl
  have hE : ∀ x', retE alg hμ x' = 0 := by
    intro x'
    by_contra hne
    apply hx0
    apply psi_nonsing_R alg h2 x _ hne
    intro t
    rw [beta_retE alg hμ]
    linear_combination aform alg t x' * h0 t
  funext t
  have h := beta_retE alg hμ t (Pi.single 0 1)
  rw [hE, map_zero, map_zero, ← avecsR_eq_aform] at h
  exact ((mul_eq_zero.mp h.symm).resolve_right (h1 t))

/-- `E e₀ ∈ D`. -/
theorem retE_single_zero_mem : retE alg hμ (Pi.single 0 1) ∈ commonKer alg := by
  rw [mem_commonKer]
  intro i
  rw [Fq, LinearMap.comp_apply, π_eq_zero_iff, mem_J_iff, φ_eq, bmap_retE]
  refine ⟨retE alg hμ (Pi.single i.succ 1), ?_⟩
  rw [bmap_retE, uvec]
  ring

/-- **`Y = E X ⊕ F y′`** (prose C2: `P = 𝔔 + a(X) ⊙ β`). -/
theorem exists_decomp (h1 : SN1 alg) (h2 : SN2 alg) (hμ0 : μ ≠ 0) {y' : Fin 5 → K}
    (hy' : ∀ x, bmap alg y' ≠ μ * aLin alg x) (z : Fin 5 → K) :
    ∃ x, ∃ a : K, z = retE alg hμ x + a • y' := by
  have hinj := retE_injective alg hμ h1 h2 hμ0
  have hr : finrank K (LinearMap.range (retE alg hμ)) = 4 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have hnot : y' ∉ LinearMap.range (retE alg hμ) := by
    rintro ⟨x, hx⟩
    exact hy' x (by rw [← hx, bmap_retE])
  have hy0 : y' ≠ 0 := fun h => hnot (h ▸ zero_mem _)
  have hdisj := (Submodule.disjoint_span_singleton' hy0).mpr hnot
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (retE alg hμ)) (K ∙ y')
  rw [hdisj.eq_bot, finrank_bot, finrank_span_singleton hy0, hr] at hsum
  have htop : LinearMap.range (retE alg hμ) ⊔ (K ∙ y') = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  have hz : z ∈ LinearMap.range (retE alg hμ) ⊔ (K ∙ y') := htop ▸ Submodule.mem_top
  obtain ⟨v, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨x, a, rfl⟩

end Objects

/-! ## Evaluation of quadrics in `x̄₁, x̄₂, x̄₃` -/

section Eval

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)

/-- Evaluation at `(a_t(e₁), a_t(e₂), a_t(e₃))`. -/
noncomputable def evA (t : Fin r) : MvPolynomial (Fin 3) K →ₐ[K] K :=
  aeval fun i => avecsR alg t i.succ

/-- `p ↦ μ ⊙ p(a)` (prose C1, restricted to `x̄₁, x̄₂, x̄₃`). -/
noncomputable def psi0 (μ : Fin r → K) : MvPolynomial (Fin 3) K →ₗ[K] (Fin r → K) :=
  LinearMap.pi fun t => μ t • (evA alg t).toLinearMap

theorem psi0_apply (μ : Fin r → K) (p : MvPolynomial (Fin 3) K) (t : Fin r) :
    psi0 alg μ p t = μ t * evA alg t p := rfl

/-- `p ↦ [μ ⊙ p(a)] ∈ F^r / J` (prose C3: `Q ≅ Sym² X̄`). -/
noncomputable def psi (μ : Fin r → K) : MvPolynomial (Fin 3) K →ₗ[K] (Fin r → K) ⧸ J alg :=
  π alg ∘ₗ psi0 alg μ

/-- `w ↦ (0, w)`. -/
def liftL : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun w := Fin.cons 0 w
  map_add' w w' := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  map_smul' c w := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem evA_X (t : Fin r) (i : Fin 3) : evA alg t (X i) = aLin alg (Pi.single i.succ 1) t := by
  rw [evA, aeval_X, aLin_apply, avecsR_eq_aform]

theorem evA_lin (t : Fin r) (w : Fin 3 → K) : evA alg t (lin w) = aLin alg (liftL w) t := by
  simp [lin_apply, aLin_apply, aform_apply, Fin.sum_univ_succ, liftL, evA]

theorem psi0_X_mul_X (μ : Fin r → K) (i j : Fin 3) :
    psi0 alg μ (X i * X j) =
      μ * aLin alg (Pi.single i.succ 1) * aLin alg (Pi.single j.succ 1) := by
  funext t
  rw [psi0_apply, map_mul, evA_X, evA_X]
  simp only [Pi.mul_apply]
  ring

variable {μ : Fin r → K} (hμ : μ ∈ transp alg ⊤)

/-- **`F_i(E x) = x̄_i x̄`** (prose C3) for `x = (0, w)`. -/
theorem Fq_retE (i : Fin 3) (w : Fin 3 → K) :
    Fq alg i (retE alg hμ (liftL w)) = psi alg μ (X i * lin w) := by
  rw [Fq, LinearMap.comp_apply, psi, LinearMap.comp_apply, φ_eq, bmap_retE]
  congr 1
  funext t
  rw [psi0_apply, map_mul, evA_X, evA_lin]
  simp only [Pi.mul_apply]
  ring

end Eval

/-! ## The quadrics in `x̄₁, x̄₂, x̄₃` and their image in `Q` -/

section Quadrics

variable {K : Type u} [Field K]

/-- The six quadrics `x̄_i x̄_j` (`i ≤ j`) with coefficients `c`. -/
noncomputable def utPoly : (Fin 6 → K) →ₗ[K] MvPolynomial (Fin 3) K where
  toFun c := c 0 • (X 0 * X 0) + c 1 • (X 0 * X 1) + c 2 • (X 0 * X 2) + c 3 • (X 1 * X 1) +
    c 4 • (X 1 * X 2) + c 5 • (X 2 * X 2)
  map_add' c c' := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

theorem utPoly_apply (c : Fin 6 → K) : utPoly c = c 0 • (X 0 * X 0) + c 1 • (X 0 * X 1) +
    c 2 • (X 0 * X 2) + c 3 • (X 1 * X 1) + c 4 • (X 1 * X 2) + c 5 • (X 2 * X 2) := rfl

/-- `R₂ = Sym² X̄`, the quadrics in `x̄₁, x̄₂, x̄₃`. -/
noncomputable abbrev quadR : Submodule K (MvPolynomial (Fin 3) K) := LinearMap.range utPoly

theorem utPoly_eq (c : Fin 6 → K) : utPoly c = X 0 * lin ![c 0, c 1, c 2] +
    X 1 * lin ![0, c 3, c 4] + X 2 * lin ![0, 0, c 5] := by
  simp only [utPoly_apply, lin_apply, Fin.sum_univ_three, smul_eq_C_mul]
  simp
  ring

theorem X_mul_lin_mem (j : Fin 3) (w : Fin 3 → K) : X j * lin w ∈ (quadR : Submodule K _) := by
  fin_cases j
  · refine ⟨![w 0, w 1, w 2, 0, 0, 0], ?_⟩
    simp [utPoly_apply, lin_apply, Fin.sum_univ_three, smul_eq_C_mul]
    ring
  · refine ⟨![0, w 0, 0, w 1, w 2, 0], ?_⟩
    simp [utPoly_apply, lin_apply, Fin.sum_univ_three, smul_eq_C_mul]
    ring
  · refine ⟨![0, 0, w 0, 0, w 1, w 2], ?_⟩
    simp [utPoly_apply, lin_apply, Fin.sum_univ_three, smul_eq_C_mul]
    ring

theorem utPoly_isHomogeneous (c : Fin 6 → K) : (utPoly c).IsHomogeneous 2 := by
  have hX : ∀ i j : Fin 3, ((X i * X j : MvPolynomial (Fin 3) K)).IsHomogeneous 2 :=
    fun i j => (isHomogeneous_X K i).mul (isHomogeneous_X K j)
  have hs : ∀ (a : K) (i j : Fin 3), (a • (X i * X j : MvPolynomial (Fin 3) K)).IsHomogeneous 2 :=
    fun a i j => by rw [smul_eq_C_mul]; exact (hX i j).C_mul a
  rw [utPoly_apply]
  exact (((((hs _ _ _).add (hs _ _ _)).add (hs _ _ _)).add (hs _ _ _)).add (hs _ _ _)).add
    (hs _ _ _)

end Quadrics

section Injective

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)
  {μ : Fin r → K} (hμ : μ ∈ transp alg ⊤)

theorem psi0_utPoly_mem (c : Fin 6 → K) : psi0 alg μ (utPoly c) ∈ quadSp alg μ := by
  rw [utPoly_apply]
  simp only [map_add, map_smul, psi0_X_mul_X]
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (mul_mem_quadSp alg μ _ _)

include hμ in
/-- **`ψ` is injective on `Sym² X̄`** (prose C1 and C3: `Sym² X → 𝔔` is an isomorphism by
(QS), and `J ∩ 𝔔 = μ ⊙ u ⊙ a(X)` because `u ⊙ b(y′) ∉ 𝔔`, i.e. `x₀ ∉ X′`). -/
theorem psi_utPoly_injective (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg) (hμ0 : μ ≠ 0)
    {y' : Fin 5 → K} (hy' : ∀ x, bmap alg y' ≠ μ * aLin alg x)
    (hx₀ : uvec alg * bmap alg y' ∉ quadSp alg μ) :
    Function.Injective (psi alg μ ∘ₗ utPoly) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  rw [LinearMap.comp_apply, psi, LinearMap.comp_apply, π_eq_zero_iff, mem_J_iff] at hc
  obtain ⟨z, hz⟩ := hc
  obtain ⟨x, a, rfl⟩ := exists_decomp alg hμ h1 h2 hμ0 hy' z
  rw [map_add, map_smul, bmap_retE] at hz
  by_cases ha : a = 0
  · rw [ha, zero_smul, add_zero] at hz
    -- the quadric `−x₀ x − ∑ c_k x̄ x̄` vanishes on the active forms
    let Cm : Fin 4 → Fin 4 → K := ![![-x 0, -x 1, -x 2, -x 3], ![0, c 0, c 1, c 2],
      ![0, 0, c 3, c 4], ![0, 0, 0, c 5]]
    have hC := quadric_injective alg hQ (retE alg hμ) μ (retE_injective alg hμ h1 h2 hμ0)
      (beta_retE alg hμ) Cm ?_ ?_
    · funext k
      fin_cases k
      · exact congrFun (congrFun hC 1) 1
      · exact congrFun (congrFun hC 1) 2
      · exact congrFun (congrFun hC 1) 3
      · exact congrFun (congrFun hC 2) 2
      · exact congrFun (congrFun hC 2) 3
      · exact congrFun (congrFun hC 3) 3
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Cm] at hij ⊢
    · intro t
      have h := congrFun hz t
      simp only [Pi.mul_apply, psi0_apply, uvec, aLin_apply, aform_apply, utPoly_apply,
        map_add, map_smul, map_mul, evA, aeval_X, smul_eq_mul, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero] at h
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      simp [Cm, -mul_eq_zero] at h ⊢
      linear_combination -h
  · exfalso
    apply hx₀
    have e : uvec alg * bmap alg y' =
        a⁻¹ • (psi0 alg μ (utPoly c) - μ * aLin alg (Pi.single 0 1) * aLin alg x) := by
      rw [← hz, uvec]
      funext t
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (sub_mem (psi0_utPoly_mem alg c) (mul_mem_quadSp alg μ _ _))

end Injective

/-! ## The model of `H` -/

section Model

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)
  {μ : Fin r → K} (hμ : μ ∈ transp alg ⊤)

/-- `(w, a) ↦ E(0, w) + a y′`: the part `X̄ ⊕ F y′` of `Y`. -/
noncomputable def iotaL (y' : Fin 5 → K) : (Fin 3 → K) × K →ₗ[K] (Fin 5 → K) :=
  retE alg hμ ∘ₗ liftL ∘ₗ LinearMap.fst K _ _ +
    LinearMap.smulRight (LinearMap.snd K (Fin 3 → K) K) y'

theorem iotaL_apply (y' : Fin 5 → K) (z : (Fin 3 → K) × K) :
    iotaL alg hμ y' z = retE alg hμ (liftL z.1) + z.2 • y' := rfl

/-- The skew matrix with free entries `c₀₁ = z₀`, `c₀₂ = z₁`, `c₁₂ = z₂`, without the
membership proof. -/
def skewRaw {Y : Type*} [AddCommGroup Y] [Module K Y] : (Fin 3 → Y) →ₗ[K] (Fin 3 → Fin 3 → Y) :=
  LinearMap.pi ![LinearMap.pi ![0, LinearMap.proj 0, LinearMap.proj 1],
    LinearMap.pi ![-LinearMap.proj 0, 0, LinearMap.proj 2],
    LinearMap.pi ![-LinearMap.proj 1, -LinearMap.proj 2, 0]]

/-- The skew matrix with free entries `c₀₁ = z₀`, `c₀₂ = z₁`, `c₁₂ = z₂`. -/
def skewL {Y : Type*} [AddCommGroup Y] [Module K Y] : (Fin 3 → Y) →ₗ[K] skewSpace K Y 3 :=
  (skewRaw (K := K)).codRestrict (skewSpace K Y 3) fun z => by
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> simp [skewRaw]
    · fin_cases i <;> fin_cases j <;> simp [skewRaw]

/-- The composite `(X̄ ⊕ F y′)³ → Y^{∧3}`. -/
noncomputable def modelIn (y' : Fin 5 → K) :
    (Fin 3 → (Fin 3 → K) × K) →ₗ[K] skewSpace K (Fin 5 → K) 3 :=
  skewL ∘ₗ LinearMap.pi fun i => iotaL alg hμ y' ∘ₗ LinearMap.proj i

/-- `ψ` in each of the three components. -/
noncomputable def psi3 (μ : Fin r → K) :
    (Fin 3 → MvPolynomial (Fin 3) K) →ₗ[K] (Fin 3 → (Fin r → K) ⧸ J alg) :=
  LinearMap.pi fun i => psi alg μ ∘ₗ LinearMap.proj i

/-- **`H` on `(X̄ ⊕ F y′)³` is `ψ ∘ kosz q`** (prose C3–C4), as soon as `F_j(y′) = ψ(q_j)`. -/
theorem Hq_modelIn {y' : Fin 5 → K} {q : Fin 3 → MvPolynomial (Fin 3) K}
    (hq : ∀ j, Fq alg j y' = psi alg μ (q j)) :
    Hq alg ∘ₗ modelIn alg hμ y' = psi3 alg μ ∘ₗ kosz q := by
  have hF : ∀ j z, Fq alg j (iotaL alg hμ y' z) = psi alg μ (term q j z) := by
    intro j z
    rw [iotaL_apply, map_add, map_smul, Fq_retE, hq, term_apply, map_add, map_smul]
  refine LinearMap.ext fun z => ?_
  funext i
  simp only [LinearMap.comp_apply, psi3, modelIn, Hq, skewExt_apply, skewL,
    LinearMap.codRestrict_apply, Lq_eq_sumMap, sumMap_apply, Fin.sum_univ_three,
    LinearMap.pi_apply, LinearMap.proj_apply]
  fin_cases i <;> simp [skewRaw, hF, kosz_zero, kosz_one, kosz_two, map_add, map_neg,
    sub_eq_add_neg]

end Model

/-! ## C1–C6 at a base point outside `X′`: `h ≥ 10` -/

section Core

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)
  {μ : Fin r → K} (hμ : μ ∈ transp alg ⊤)

include hμ in
/-- **`im (ψ on Sym² X̄) = im L`** (prose C3: `Q ≅ Sym² X̄`; here only on `im L`, which is
all of `Q` when `l = 6`). -/
theorem range_psi_utPoly_le : LinearMap.range (psi alg μ ∘ₗ utPoly) ≤ LinearMap.range (Lq alg) := by
  rintro _ ⟨c, rfl⟩
  refine ⟨![retE alg hμ (liftL ![c 0, c 1, c 2]), retE alg hμ (liftL ![0, c 3, c 4]),
    retE alg hμ (liftL ![0, 0, c 5])], ?_⟩
  rw [Lq_eq_sumMap, sumMap_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [Fq_retE, Fq_retE, Fq_retE, ← map_add, ← map_add, LinearMap.comp_apply, utPoly_eq]

include hμ in
/-- **C1–C6 at a good base point**: with (SN1), (SN2), (QuadPolar), `dim D ≤ 1`, `l ≤ 6`, a full
multiplier `μ ≠ 0`, `y′ ∉ E X` and `x₀ ∉ X′` (i.e. `u ⊙ b(y′) ∉ 𝔔(μ)`), Yang's `h` is at
least 10. Otherwise `kosz q` would have rank `≤ 9`, so `q_i = x̄_i v̄`
(`exists_lin_of_finrank_kosz_le`), and `y′ − E v` would be a second vector of `D`,
independent of `E x₀` (prose C6). -/
theorem ten_le_finrank_Hq (h1 : SN1 alg) (h2 : SN2 alg) (hQ : QuadPolar alg)
    (hs : finrank K (commonKer alg) ≤ 1) (hl : finrank K (LinearMap.range (Lq alg)) ≤ 6)
    (hμ0 : μ ≠ 0) {y' : Fin 5 → K} (hy' : ∀ x, bmap alg y' ≠ μ * aLin alg x)
    (hx₀ : uvec alg * bmap alg y' ∉ quadSp alg μ) :
    10 ≤ finrank K (LinearMap.range (Hq alg)) := by
  by_contra hlt
  push Not at hlt
  have hinj := psi_utPoly_injective alg hμ h1 h2 hQ hμ0 hy' hx₀
  have h6 : finrank K (LinearMap.range (psi alg μ ∘ₗ utPoly)) = 6 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have heq : LinearMap.range (psi alg μ ∘ₗ utPoly) = LinearMap.range (Lq alg) :=
    Submodule.eq_of_le_of_finrank_le (range_psi_utPoly_le alg hμ) (by omega)
  -- `F_j(y′) = ψ(q_j)` with `q_j ∈ Sym² X̄`
  have hmem : ∀ j, Fq alg j y' ∈ LinearMap.range (psi alg μ ∘ₗ utPoly) := by
    intro j
    rw [heq]
    refine ⟨Pi.single j y', ?_⟩
    rw [Lq_eq_sumMap, sumMap_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  choose cq hcq using hmem
  set q : Fin 3 → MvPolynomial (Fin 3) K := fun j => utPoly (cq j) with hqdef
  have hq : ∀ j, Fq alg j y' = psi alg μ (q j) := fun j => (hcq j).symm
  -- the rank of the model is at most `h ≤ 9`
  have hqR : ∀ j z, term q j z ∈ (quadR : Submodule K (MvPolynomial (Fin 3) K)) := by
    intro j z
    rw [term_apply]
    exact add_mem (X_mul_lin_mem j z.1) (Submodule.smul_mem _ _ ⟨cq j, rfl⟩)
  have hkR : ∀ z i, kosz q z i ∈ (quadR : Submodule K (MvPolynomial (Fin 3) K)) := by
    intro z i
    fin_cases i
    · exact add_mem (hqR _ _) (hqR _ _)
    · exact add_mem (neg_mem (hqR _ _)) (hqR _ _)
    · exact sub_mem (neg_mem (hqR _ _)) (hqR _ _)
  have hpsi3 : Function.Injective ((psi3 alg μ).domRestrict (LinearMap.range (kosz q))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, z, rfl⟩ hv
    ext i
    have hvi := congrFun hv i
    simp only [LinearMap.domRestrict_apply, psi3, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Pi.zero_apply] at hvi
    obtain ⟨c, hc⟩ := hkR z i
    have hc0 : c = 0 := hinj (by rw [LinearMap.comp_apply, hc, hvi, map_zero])
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [← hc, hc0, map_zero]
  have hk : finrank K (LinearMap.range (kosz q)) ≤ 9 := by
    have e1 := LinearMap.finrank_range_of_inj hpsi3
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, ← Hq_modelIn alg hμ hq] at e1
    have e2 := Submodule.finrank_mono (LinearMap.range_comp_le_range (modelIn alg hμ y') (Hq alg))
    omega
  -- C6: `q_j = x̄_j v̄`, and a second vector of `D`
  obtain ⟨w, hw⟩ := exists_lin_of_finrank_kosz_le q (utPoly_isHomogeneous _) hk
  set y0 := retE alg hμ (Pi.single 0 1) with hy0
  set y2 := y' - retE alg hμ (liftL w) with hy2
  have hy2D : y2 ∈ commonKer alg := by
    rw [mem_commonKer]
    intro i
    rw [hy2, map_sub, Fq_retE, hq, hw i, sub_self]
  have hy0D : y0 ∈ commonKer alg := retE_single_zero_mem alg hμ
  have hy0ne : y0 ≠ 0 := by
    intro h
    have := retE_injective alg hμ h1 h2 hμ0 (h.trans (map_zero _).symm)
    have h0 := congrFun this 0
    simp at h0
  have hli : LinearIndependent K ![y0, y2] := by
    refine (LinearIndependent.pair_iff' hy0ne).mpr fun a ha => ?_
    apply hy' (liftL w + a • Pi.single 0 1)
    have e : y' = retE alg hμ (liftL w + a • Pi.single 0 1) := by
      rw [map_add, map_smul, ← hy0, ha, hy2]
      abel
    rw [e, bmap_retE]
  have hspan : Submodule.span K (Set.range ![y0, y2]) ≤ commonKer alg := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hy0D
    · exact hy2D
  have e2 := finrank_span_eq_card hli
  have e3 := Submodule.finrank_mono hspan
  simp only [Fintype.card_fin] at e2
  omega

end Core

/-! ## The subspace `X′` is proper -/

section XPrime

variable {K : Type u} [Field K] {r : ℕ} (alg : BilinearAlgorithm K 4 2 5 r)

/-- The image `a(e_i)` of the `i`-th unit vector. -/
noncomputable def avec (i : Fin 4) : Fin r → K := aLin alg (Pi.single i 1)

theorem aLin_eq_sum (x : Fin 4 → K) : aLin alg x = ∑ i, x i • avec alg i := by
  simp only [avec, ← map_smul, ← map_sum]
  congr 1
  funext j
  fin_cases j <;> simp [Fin.sum_univ_four]

/-- First index of the ten upper-triangular pairs in `Fin 4`. -/
def pa : Fin 10 → Fin 4 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]

/-- Second index of the ten upper-triangular pairs in `Fin 4`. -/
def pb : Fin 10 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 2, 3, 3]

theorem exists_pair (i j : Fin 4) : ∃ k, (pa k = i ∧ pb k = j) ∨ (pa k = j ∧ pb k = i) := by
  revert i j
  decide

/-- **`dim 𝔔(μ) ≤ 10`**: `𝔔(μ)` is spanned by the ten products `μ ⊙ a(e_i) ⊙ a(e_j)`, `i ≤ j`. -/
theorem finrank_quadSp_le (μ : Fin r → K) : finrank K (quadSp alg μ) ≤ 10 := by
  let g : Fin 10 → (Fin r → K) := fun k => μ * avec alg (pa k) * avec alg (pb k)
  have hg : ∀ i j, μ * avec alg i * avec alg j ∈ Submodule.span K (Set.range g) := by
    intro i j
    obtain ⟨k, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ := exists_pair i j
    · exact Submodule.subset_span ⟨k, by simp only [g, hi, hj]⟩
    · exact Submodule.subset_span ⟨k, by simp only [g, hi, hj]; ring⟩
  have hle : quadSp alg μ ≤ Submodule.span K (Set.range g) := by
    rw [quadSp, Submodule.span_le]
    rintro _ ⟨x, x', rfl⟩
    have e : μ * aLin alg x * aLin alg x' =
        ∑ i, ∑ j, (x i * x' j) • (μ * avec alg i * avec alg j) := by
      simp only [aLin_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        mul_assoc, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (x' j)]
    rw [SetLike.mem_coe, e]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (hg i j)
  calc finrank K (quadSp alg μ) ≤ finrank K (Submodule.span K (Set.range g)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin 10) := finrank_range_le_card g
    _ = 10 := Fintype.card_fin 10

/-- **The subspace `X′`** (prose C2): the `x` with `a(x) ⊙ b(y′) ∈ 𝔔(μ)`. -/
def xPrime (μ : Fin r → K) (y' : Fin 5 → K) : Submodule K (Fin 4 → K) :=
  (quadSp alg μ).comap (mulL (bmap alg y') ∘ₗ aLin alg)

theorem mem_xPrime {μ : Fin r → K} {y' : Fin 5 → K} {x : Fin 4 → K} :
    x ∈ xPrime alg μ y' ↔ bmap alg y' * aLin alg x ∈ quadSp alg μ := Iff.rfl

/-- **`X′ ≠ X`** (prose C2): otherwise all products `a(x) ⊙ b(y)` lie in `𝔔(μ)`, whose
dimension is at most 10, while they span a space of dimension `l + 5 = 11`. -/
theorem xPrime_ne_top (h1 : SN1 alg) (h2 : SN2 alg) {μ : Fin r → K} (hμ : μ ∈ transp alg ⊤)
    (hμ0 : μ ≠ 0) {y' : Fin 5 → K} (hy' : ∀ x, bmap alg y' ≠ μ * aLin alg x)
    (hl : finrank K (LinearMap.range (Lq alg)) = 6) : xPrime alg μ y' ≠ ⊤ := by
  intro htop
  have hP : prodAll alg ≤ quadSp alg μ := by
    rw [prodAll, Submodule.span_le]
    rintro _ ⟨x, z, rfl⟩
    obtain ⟨x', a, rfl⟩ := exists_decomp alg hμ h1 h2 hμ0 hy' z
    have hx : x ∈ xPrime alg μ y' := htop ▸ Submodule.mem_top
    rw [mem_xPrime] at hx
    rw [SetLike.mem_coe, map_add, map_smul, bmap_retE, mul_add, mul_smul_comm]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have := mul_mem_quadSp alg μ x x'
      convert this using 1
      ring
    · rw [mul_comm]
      exact hx
  have e1 := finrank_Lq_add alg h1
  have e2 := Submodule.finrank_mono hP
  have e3 := finrank_quadSp_le alg μ
  omega

end XPrime

/-! ## Satz C for 5-6b and the end theorem with Satz A as the only hypothesis -/

section Final

/-- **Satz C for 5-6b, normal-form form.** -/
theorem satzC425NF_holds : SatzC425NF.{u} := by
  apply satzC425NF_of_rebase_not_mem
  intro K _ _ alg h1 h2 hQ hs hl
  -- a full multiplier `μ ≠ 0` (`dim 𝔐(X) = dim D = 1`)
  have hM : finrank K (transp alg ⊤) = 1 := by rw [← finrank_commonKer_eq alg h1, hs]
  have hne : transp alg ⊤ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hM
    exact zero_ne_one hM
  obtain ⟨μ, hμ, hμ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- `y′ ∉ E X`
  have hinj := retE_injective alg hμ h1 h2 hμ0
  have hlt : LinearMap.range (retE alg hμ) ≠ ⊤ := by
    intro h
    have e := LinearMap.finrank_range_of_inj hinj
    rw [h, finrank_top] at e
    simp at e
  obtain ⟨y', hy'⟩ : ∃ y', y' ∉ LinearMap.range (retE alg hμ) := by
    by_contra hc
    push Not at hc
    exact hlt (Submodule.eq_top_iff'.mpr hc)
  have hy'' : ∀ x, bmap alg y' ≠ μ * aLin alg x := by
    intro x hx
    apply hy'
    exact ⟨x, bmap_injective alg (by rw [bmap_retE, hx])⟩
  refine ⟨xPrime alg μ y', xPrime_ne_top alg h1 h2 hμ hμ0 hy'' hl, ?_⟩
  intro S hS hSV h1'
  obtain ⟨hs', -, hl', hh'⟩ := satzC425_premises_rebase alg h1 h2 hS h1' hQ hs hl
  have hμ' : μ ∈ transp (rebase alg S hS) ⊤ := by rw [transp_top_rebase]; exact hμ
  have hy3 : ∀ x, bmap (rebase alg S hS) y' ≠ μ * aLin (rebase alg S hS) x := by
    intro x
    rw [bmap_rebase, aLin_rebase]
    exact hy'' _
  have hq : quadSp (rebase alg S hS) μ ≤ quadSp alg μ := by
    rw [quadSp, Submodule.span_le]
    rintro _ ⟨x, x', rfl⟩
    rw [aLin_rebase, aLin_rebase]
    exact mul_mem_quadSp alg μ _ _
  have hx₀ : uvec (rebase alg S hS) * bmap (rebase alg S hS) y' ∉ quadSp (rebase alg S hS) μ := by
    intro h
    apply hSV
    rw [mem_xPrime]
    have := hq h
    rwa [uvec, aLin_rebase, bmap_rebase, mul_comm] at this
  have h10 := ten_le_finrank_Hq (rebase alg S hS) hμ' h1' (sn2_rebase alg hS h2)
    (quadPolar_rebase alg hS hQ) hs'.le hl'.le hμ0 hy3 hx₀
  omega

/-- **Satz C for 5-6b, generic form** (the hypothesis `SatzC425` of stage E1). -/
theorem satzC425_holds : SatzC425.{u} := satzC425_of_NF satzC425NF_holds

end Final

end C425
end YangBounds

#print axioms YangBounds.C425.psi_utPoly_injective
#print axioms YangBounds.C425.ten_le_finrank_Hq
#print axioms YangBounds.C425.xPrime_ne_top
#print axioms YangBounds.C425.satzC425NF_holds
#print axioms YangBounds.C425.satzC425_holds
