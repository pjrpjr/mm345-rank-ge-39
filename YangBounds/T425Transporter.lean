module
-- Außerhalb der Stufen, ungeprüft, kein Status.

public import YangBounds.T425Rebase

@[expose] public section

/-!
# `⟨4,2,5⟩`: transporter spaces `𝔐(V)`, the transporter (T) and the base-point-free
quantities `s` and `l`

Package `paket-plus-eins` (`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`), outside the
project stages, not checked, no status.

Role in this package: transporter spaces and the base-point-free quantities `s` and `l` for
`⟨4,2,5⟩`. Needed for the end theorems `yang_plus_one_all`, `plus_one_bundle`,
`rank_four_two_five_eq_32` (`PlusOneFamilySolution.lean`).

Origin: `erkundung/n2n/lean/paket-425/T425Transporter.lean` (stage E3 there). Declarations that no
end theorem needs were removed in the clean-up round; sources, plans, tasks and stage names below
refer to that origin.

Source: `erkundung/chatgpt-425-geschlossene-beweisfassung.md` §2 („Transporterräume …“ and
(T)), §3 (`dim P = 5 + l`).

## Notation

For a normal form `alg` (any `d`, `m`, `r`): `a(x) = (a_t(x))_t` (`aLin alg x`),
`𝓑 = b(Y)` (`Bsp alg`), `⊙` the coordinatewise product (`*` on `Fin r → K`).

* `transp alg V = 𝔐(V) = {μ : μ ⊙ a(V) ⊆ 𝓑}` (prose §2). It is defined without a base point.
* `kerV alg V = ⋂_{x ∈ V} ker F_x`, with the star maps `F_x` at the base point `e₀`.
* `prodAll alg = P = ⟨Ψ(X, Y)⟩` and `prodSpan alg V = ⟨μ ⊙ a(x) : μ ∈ 𝔐(V), x ∈ X⟩`.

## Main results

* `transp_eq_map` (**(T)**, prose §2): under (SN1) and for `e₀ ∈ V`,
  `𝔐(V) = {b(y) ⊘ u : y ∈ ⋂_{x∈V} ker F_x}` with `u = a(e₀)`; in particular
  `finrank_transp_eq`: `dim 𝔐(V) = dim ⋂_{x∈V} ker F_x`.
* `finrank_commonKer_eq`: `s = dim D = dim 𝔐(X)`; `finrank_transp_pair`:
  `dim 𝔐(⟨e₀, x⟩) + rk F_x = m`.
* `transp_rebase`, `prodSpan_rebase`, `prodAll_rebase`: under a change of basis `S` the
  transporters are transported by `S` (`𝔐'(V) = 𝔐(S V)`), `P` does not change.
* `finrank_commonKer_rebase` (**transfer of `s`**) and `finrank_Lq_rebase` (**transfer of
  `l`**, via `l + m = dim P`, `finrank_Lq_add`): `s` and `l` are the same at every admissible
  base point.
* `finrank_transp_line`: for an admissible `x`, `dim 𝔐(K x) = m`.
* `ker_mulQ`, `starMap_eq_mulQ`: `v ↦ [u ⊙ v]` identifies `F^r / 𝓑` with `Q = F^r / J`, and
  `F_x(y)` is the class of `(b(y) ⊘ u) ⊙ a(x)`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace YangBounds
namespace T425

open Module YangN4Haupt Rect Square N4 Matrix
open Lemma13Prime (sCore)

universe u

section Transporter

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- `a(x) = (a_t(x))_t` as a linear map `X → F^r`. -/
def aLin : (Fin (d + 1) → K) →ₗ[K] (Fin r → K) := LinearMap.pi (aform alg)

theorem aLin_apply (x : Fin (d + 1) → K) (t : Fin r) : aLin alg x t = aform alg t x := rfl

/-- `𝓑 = b(Y)`. -/
def Bsp : Submodule K (Fin r → K) := LinearMap.range (bmap alg)

/-- **The transporter** `𝔐(V) = {μ : μ ⊙ a(V) ⊆ 𝓑}` (prose §2), without a base point. -/
def transp (V : Submodule K (Fin (d + 1) → K)) : Submodule K (Fin r → K) where
  carrier := {μ | ∀ x ∈ V, μ * aLin alg x ∈ Bsp alg}
  add_mem' {μ ν} hμ hν x hx := by
    rw [add_mul]
    exact add_mem (hμ x hx) (hν x hx)
  zero_mem' x _ := by
    rw [zero_mul]
    exact zero_mem _
  smul_mem' c μ hμ x hx := by
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c (hμ x hx)

theorem mem_transp {V : Submodule K (Fin (d + 1) → K)} {μ : Fin r → K} :
    μ ∈ transp alg V ↔ ∀ x ∈ V, μ * aLin alg x ∈ Bsp alg := Iff.rfl

/-- `𝔐` is antitone. -/
theorem transp_anti {V V' : Submodule K (Fin (d + 1) → K)} (h : V ≤ V') :
    transp alg V' ≤ transp alg V := fun _ hμ x hx => hμ x (h hx)

/-- Membership in `𝔐(span s)` is tested on `s`. -/
theorem mem_transp_span {s : Set (Fin (d + 1) → K)} {μ : Fin r → K} :
    μ ∈ transp alg (Submodule.span K s) ↔ ∀ x ∈ s, μ * aLin alg x ∈ Bsp alg := by
  constructor
  · intro h x hx
    exact h x (Submodule.subset_span hx)
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c hy

/-- `𝔐(V + V') = 𝔐(V) ∩ 𝔐(V')` (prose §2). -/
theorem transp_sup (V V' : Submodule K (Fin (d + 1) → K)) :
    transp alg (V ⊔ V') = transp alg V ⊓ transp alg V' := by
  refine le_antisymm (le_inf (transp_anti alg le_sup_left) (transp_anti alg le_sup_right)) ?_
  rintro μ ⟨hμ, hμ'⟩ x hx
  obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, mul_add]
  exact add_mem (hμ v hv) (hμ' v' hv')

/-- The product span `⟨μ ⊙ a(x) : μ ∈ 𝔐(V), x ∈ X⟩`. -/
def prodSpan (V : Submodule K (Fin (d + 1) → K)) : Submodule K (Fin r → K) :=
  Submodule.span K {v | ∃ μ ∈ transp alg V, ∃ x, v = μ * aLin alg x}

/-- The product space `P = ⟨Ψ(X, Y)⟩ = ⟨a(x) ⊙ b(y)⟩` (prose §3). -/
def prodAll : Submodule K (Fin r → K) :=
  Submodule.span K {v | ∃ x y, v = aLin alg x * bmap alg y}

/-! ### Change of basis -/

variable {S : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hS : IsUnit S.det)

theorem aLin_rebase (x : Fin (d + 1) → K) : aLin (rebase alg S hS) x = aLin alg (S *ᵥ x) := by
  funext t
  exact aform_rebase alg hS t x

theorem Bsp_rebase : Bsp (rebase alg S hS) = Bsp alg := rfl

/-- **Transporters under a change of basis**: `𝔐'(V) = 𝔐(S V)`. -/
theorem transp_rebase (V : Submodule K (Fin (d + 1) → K)) :
    transp (rebase alg S hS) V = transp alg (V.map (Matrix.mulVecLin S)) := by
  ext μ
  simp only [mem_transp, aLin_rebase, Bsp_rebase, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩

omit hS in
theorem mulVecLin_surjective (hS : IsUnit S.det) : Function.Surjective (Matrix.mulVecLin S) :=
  Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr hS)

omit hS in
theorem map_mulVecLin_top (hS : IsUnit S.det) : (⊤ : Submodule K (Fin (d + 1) → K)).map (Matrix.mulVecLin S) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact mulVecLin_surjective hS

/-- `𝔐(X)` does not depend on the base point. -/
theorem transp_top_rebase : transp (rebase alg S hS) ⊤ = transp alg ⊤ := by
  rw [transp_rebase, map_mulVecLin_top hS]

/-- **The product span under a change of basis**. -/
theorem prodSpan_rebase (V : Submodule K (Fin (d + 1) → K)) :
    prodSpan (rebase alg S hS) V = prodSpan alg (V.map (Matrix.mulVecLin S)) := by
  unfold prodSpan
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, transp_rebase, aLin_rebase]
  constructor
  · rintro ⟨μ, hμ, x, rfl⟩
    exact ⟨μ, hμ, _, rfl⟩
  · rintro ⟨μ, hμ, x, rfl⟩
    obtain ⟨x', rfl⟩ := mulVecLin_surjective hS x
    exact ⟨μ, hμ, x', rfl⟩

/-- **`P` does not depend on the base point.** -/
theorem prodAll_rebase : prodAll (rebase alg S hS) = prodAll alg := by
  unfold prodAll
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, aLin_rebase, bmap_rebase]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, y, rfl⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨x', rfl⟩ := mulVecLin_surjective hS x
    exact ⟨x', y, rfl⟩

end Transporter

/-! ## The transporter (T) at the base point `e₀` -/

section T

variable {K : Type u} [Field K] {d m r : ℕ} (alg : BilinearAlgorithm K (d + 1) 2 m r)

/-- Coordinatewise multiplication by a fixed vector, as a linear map. -/
def mulL (w : Fin r → K) : (Fin r → K) →ₗ[K] (Fin r → K) where
  toFun v := w * v
  map_add' := mul_add w
  map_smul' c v := mul_smul_comm c w v

theorem mulL_apply (w v : Fin r → K) : mulL w v = w * v := rfl

/-- `u = a(e₀)`. -/
def uvec : Fin r → K := aLin alg (Pi.single 0 1)

/-- `u⁻¹` coordinatewise. -/
noncomputable def uinv : Fin r → K := fun t => (uvec alg t)⁻¹

theorem uvec_ne_zero (h1 : SN1 alg) (t : Fin r) : uvec alg t ≠ 0 :=
  (sn1_iff alg).mp h1 t

theorem uvec_mul_uinv (h1 : SN1 alg) : uvec alg * uinv alg = 1 := by
  funext t
  exact mul_inv_cancel₀ (uvec_ne_zero alg h1 t)

theorem uinv_mul_uvec (h1 : SN1 alg) : uinv alg * uvec alg = 1 := by
  rw [mul_comm, uvec_mul_uinv alg h1]

/-- `f_i(y) = a(e_i) ⊙ b(y)`. -/
theorem φ_eq (i : Fin (d + 1)) (y : Fin m → K) :
    φ alg i y = aLin alg (Pi.single i 1) * bmap alg y := by
  funext t
  rw [φ_apply_apply_R, avecsR_eq_aform]
  rfl

/-- `a(x) ⊙ b(y) = ∑_i x_i f_i(y)`. -/
theorem aLin_mul_bmap (x : Fin (d + 1) → K) (y : Fin m → K) :
    aLin alg x * bmap alg y = ∑ i, x i • φ alg i y := by
  funext t
  simp only [Pi.mul_apply, aLin_apply, aform_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    φ_apply_apply_R, Finset.sum_mul, bmap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `F_x(y) = [a(x) ⊙ b(y)]`. -/
theorem starMap_apply' (x : Fin (d + 1) → K) (y : Fin m → K) :
    starMap alg x y = π alg (aLin alg x * bmap alg y) := by
  rw [starMap_apply]
  rfl

theorem mem_J_iff {v : Fin r → K} : v ∈ J alg ↔ ∃ z, uvec alg * bmap alg z = v := by
  simp only [J, LinearMap.mem_range, φ_eq]
  rfl

/-- `⋂_{x ∈ V} ker F_x` (star maps at the base point `e₀`). -/
noncomputable def kerV (V : Submodule K (Fin (d + 1) → K)) : Submodule K (Fin m → K) :=
  ⨅ x : V, LinearMap.ker (starMap alg x)

theorem mem_kerV {V : Submodule K (Fin (d + 1) → K)} {y : Fin m → K} :
    y ∈ kerV alg V ↔ ∀ x ∈ V, starMap alg x y = 0 := by
  simp only [kerV, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

/-- `y ↦ b(y) ⊘ u`. -/
noncomputable def divU : (Fin m → K) →ₗ[K] (Fin r → K) := mulL (uinv alg) ∘ₗ bmap alg

theorem divU_apply (y : Fin m → K) : divU alg y = uinv alg * bmap alg y := rfl

theorem divU_injective (h1 : SN1 alg) : Function.Injective (divU alg) := by
  intro y y' h
  apply bmap_injective alg
  have h' := congrArg (fun v => uvec alg * v) h
  simp only [divU_apply, ← mul_assoc, uvec_mul_uinv alg h1, one_mul] at h'
  exact h'

/-- **The transporter (T)** (prose §2): under (SN1) and for `e₀ ∈ V`,
`𝔐(V) = {b(y) ⊘ u : y ∈ ⋂_{x ∈ V} ker F_x}`. -/
theorem transp_eq_map (h1 : SN1 alg) {V : Submodule K (Fin (d + 1) → K)}
    (hV : (Pi.single 0 1 : Fin (d + 1) → K) ∈ V) :
    transp alg V = (kerV alg V).map (divU alg) := by
  have hu := uvec_mul_uinv alg h1
  have hu' := uinv_mul_uvec alg h1
  ext μ
  constructor
  · intro hμ
    obtain ⟨y, hy⟩ := hμ _ hV
    -- `μ ⊙ u = b(y)`
    have hy' : bmap alg y = μ * uvec alg := hy
    refine ⟨y, ?_, ?_⟩
    · show y ∈ kerV alg V
      rw [mem_kerV]
      intro x hx
      obtain ⟨z, hz⟩ := hμ x hx
      have hz' : bmap alg z = μ * aLin alg x := hz
      rw [starMap_apply', π_eq_zero_iff, mem_J_iff]
      refine ⟨z, ?_⟩
      rw [hz', hy']
      ring
    · rw [divU_apply, hy', mul_comm μ, ← mul_assoc, hu', one_mul]
  · rintro ⟨y, hy, rfl⟩ x hx
    have h0 := (mem_kerV alg).mp hy x hx
    rw [starMap_apply', π_eq_zero_iff, mem_J_iff] at h0
    obtain ⟨z, hz⟩ := h0
    refine ⟨z, ?_⟩
    show bmap alg z = divU alg y * aLin alg x
    have e : bmap alg z = uinv alg * (uvec alg * bmap alg z) := by
      rw [← mul_assoc, hu', one_mul]
    rw [e, hz, divU_apply]
    ring

/-- **(T) for dimensions**: `dim 𝔐(V) = dim ⋂_{x ∈ V} ker F_x` for `e₀ ∈ V`. -/
theorem finrank_transp_eq (h1 : SN1 alg) {V : Submodule K (Fin (d + 1) → K)}
    (hV : (Pi.single 0 1 : Fin (d + 1) → K) ∈ V) :
    finrank K (transp alg V) = finrank K (kerV alg V) := by
  rw [transp_eq_map alg h1 hV]
  exact (Submodule.equivMapOfInjective _ (divU_injective alg h1) _).finrank_eq.symm

/-- `D = ⋂_{x ∈ X} ker F_x`. -/
theorem commonKer_eq_kerV_top : commonKer alg = kerV alg ⊤ := by
  ext y
  rw [mem_kerV, commonKer_eq_iInf_starMap]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_top, forall_const]

/-- **`s = dim D = dim 𝔐(X)`** (prose §2: „`D` … isomorph zu `𝔐(X)`“). -/
theorem finrank_commonKer_eq (h1 : SN1 alg) :
    finrank K (commonKer alg) = finrank K (transp alg ⊤) := by
  rw [finrank_transp_eq alg h1 Submodule.mem_top, commonKer_eq_kerV_top]

/-- `ker F_x = ⋂_{z ∈ ⟨e₀, x⟩} ker F_z`. -/
theorem ker_starMap_eq_kerV (x : Fin (d + 1) → K) :
    LinearMap.ker (starMap alg x) =
      kerV alg (Submodule.span K {(Pi.single 0 1 : Fin (d + 1) → K), x}) := by
  ext y
  rw [mem_kerV, LinearMap.mem_ker]
  constructor
  · intro hy z hz
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    rw [starMap_add, starMap_smul, starMap_smul, starMap_single_zero]
    simp [hy]
  · intro h
    exact h x (Submodule.subset_span (by simp))

/-- **`dim 𝔐(⟨e₀, x⟩) + rk F_x = m`** (prose §2: „`ker F_x` entspricht `𝔐(⟨x₀, x⟩)`“). -/
theorem finrank_transp_pair (h1 : SN1 alg) (x : Fin (d + 1) → K) :
    finrank K (transp alg (Submodule.span K {(Pi.single 0 1 : Fin (d + 1) → K), x})) +
      finrank K (LinearMap.range (starMap alg x)) = m := by
  rw [finrank_transp_eq alg h1 (Submodule.subset_span (by simp)), ← ker_starMap_eq_kerV,
    add_comm, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

/-- **Transfer of `s`**: `dim D` is the same at every admissible base point. -/
theorem finrank_commonKer_rebase (h1 : SN1 alg) {S : Matrix (Fin (d + 1)) (Fin (d + 1)) K}
    (hS : IsUnit S.det) (h1' : SN1 (rebase alg S hS)) :
    finrank K (commonKer (rebase alg S hS)) = finrank K (commonKer alg) := by
  rw [finrank_commonKer_eq _ h1', finrank_commonKer_eq alg h1, transp_top_rebase]

/-! ### `l + m = dim P` -/

/-- For `J ≤ P`: `dim (P / J) + dim J = dim P`, with `P / J` realized as the image of `P` in
`F^r / J`. -/
theorem finrank_map_mkQ_add {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {J P : Submodule K V} (h : J ≤ P) :
    finrank K (P.map J.mkQ) + finrank K J = finrank K P := by
  have hr := LinearMap.finrank_range_add_finrank_ker (J.mkQ ∘ₗ P.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ] at hr
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact hr

theorem J_le_prodAll : J alg ≤ prodAll alg := by
  rintro v ⟨y, rfl⟩
  rw [φ_eq]
  exact Submodule.subset_span ⟨_, y, rfl⟩

theorem range_ell_le_prodAll : LinearMap.range (ell alg) ≤ prodAll alg := by
  rintro v ⟨u, rfl⟩
  rw [ell_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [φ_eq]
  exact Submodule.subset_span ⟨_, _, rfl⟩

theorem prodAll_le : prodAll alg ≤ J alg ⊔ LinearMap.range (ell alg) := by
  rw [prodAll, Submodule.span_le]
  rintro v ⟨x, y, rfl⟩
  rw [aLin_mul_bmap, Fin.sum_univ_succ]
  refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨y, rfl⟩) ⟨fun i => x i.succ • y, ?_⟩
  rw [ell_apply]
  simp only [map_smul]

/-- `im L = P / J` inside `F^r / J`. -/
theorem range_Lq_eq_map : LinearMap.range (Lq alg) = (prodAll alg).map (π alg) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    rw [Lq_apply]
    exact ⟨_, range_ell_le_prodAll alg ⟨u, rfl⟩, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj, e, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (prodAll_le alg hv)
    refine ⟨u, ?_⟩
    rw [Lq_apply, map_add, (π_eq_zero_iff alg j).mpr hj, zero_add]

/-- **`l + m = dim P`** (prose §3: `dim P = 5 + l`). -/
theorem finrank_Lq_add (h1 : SN1 alg) :
    finrank K (LinearMap.range (Lq alg)) + m = finrank K (prodAll alg) := by
  have hJ := finrank_J alg h1
  have h : finrank K ((prodAll alg).map (π alg)) + finrank K (J alg) =
      finrank K (prodAll alg) := finrank_map_mkQ_add (J_le_prodAll alg)
  rw [range_Lq_eq_map]
  omega

/-- **Transfer of `l`**: `l = dim P − m` is the same at every admissible base point. -/
theorem finrank_Lq_rebase (h1 : SN1 alg) {S : Matrix (Fin (d + 1)) (Fin (d + 1)) K}
    (hS : IsUnit S.det) (h1' : SN1 (rebase alg S hS)) :
    finrank K (LinearMap.range (Lq (rebase alg S hS))) = finrank K (LinearMap.range (Lq alg)) := by
  have e1 := finrank_Lq_add _ h1'
  have e2 := finrank_Lq_add alg h1
  rw [prodAll_rebase] at e1
  omega

/-! ### Admissible points and the product span modulo `𝓑` -/

/-- **`dim 𝔐(K x) = m` for an admissible `x`**: `𝔐(K x) = 𝓑 ⊘ a(x)`. -/
theorem finrank_transp_line (x : Fin (d + 1) → K) (hx : ∀ t, aform alg t x ≠ 0) :
    finrank K (transp alg (K ∙ x)) = m := by
  set ai : Fin r → K := fun t => (aform alg t x)⁻¹
  have hai : ai * aLin alg x = 1 := funext fun t => inv_mul_cancel₀ (hx t)
  have hia : aLin alg x * ai = 1 := by rw [mul_comm, hai]
  have heq : transp alg (K ∙ x) = (Bsp alg).map (mulL ai) := by
    ext μ
    rw [mem_transp_span]
    simp only [Set.mem_singleton_iff, forall_eq, Submodule.mem_map, mulL_apply]
    constructor
    · intro h
      exact ⟨_, h, by rw [mul_comm, mul_assoc, hia, mul_one]⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mul_comm, ← mul_assoc, hia, one_mul]
      exact hv
  have hinj : Function.Injective (mulL ai) := by
    intro v v' h
    have h' := congrArg (fun w => aLin alg x * w) h
    simp only [mulL_apply, ← mul_assoc, hia, one_mul] at h'
    exact h'
  rw [heq, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, Bsp, LinearMap.finrank_range_of_inj
    (bmap_injective alg), Module.finrank_fin_fun]

/-- `v ↦ [u ⊙ v] ∈ F^r / J`; its kernel is `𝓑` (under (SN1)). -/
def mulQ : (Fin r → K) →ₗ[K] (Fin r → K) ⧸ J alg := π alg ∘ₗ mulL (uvec alg)

theorem ker_mulQ (h1 : SN1 alg) : LinearMap.ker (mulQ alg) = Bsp alg := by
  ext v
  simp only [mulQ, LinearMap.mem_ker, LinearMap.comp_apply, mulL_apply, π_eq_zero_iff,
    mem_J_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have := congrArg (fun w => uinv alg * w) hz
    simp only [← mul_assoc, uinv_mul_uvec alg h1, one_mul] at this
    exact this
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

/-- `F_x(y) = [u ⊙ (b(y) ⊘ u) ⊙ a(x)]`: the star maps on `ker` are products with transporters. -/
theorem starMap_eq_mulQ (h1 : SN1 alg) (x : Fin (d + 1) → K) (y : Fin m → K) :
    starMap alg x y = mulQ alg (divU alg y * aLin alg x) := by
  rw [starMap_apply', mulQ, LinearMap.comp_apply, mulL_apply, divU_apply]
  congr 1
  rw [mul_comm (aLin alg x), ← mul_assoc, ← mul_assoc, uvec_mul_uinv alg h1, one_mul]

end T

end T425
end YangBounds

#print axioms YangBounds.T425.transp_sup
#print axioms YangBounds.T425.transp_rebase
#print axioms YangBounds.T425.transp_top_rebase
#print axioms YangBounds.T425.prodSpan_rebase
#print axioms YangBounds.T425.prodAll_rebase
#print axioms YangBounds.T425.transp_eq_map
#print axioms YangBounds.T425.finrank_transp_eq
#print axioms YangBounds.T425.finrank_commonKer_eq
#print axioms YangBounds.T425.finrank_transp_pair
#print axioms YangBounds.T425.finrank_commonKer_rebase
#print axioms YangBounds.T425.finrank_Lq_add
#print axioms YangBounds.T425.finrank_Lq_rebase
#print axioms YangBounds.T425.finrank_transp_line
#print axioms YangBounds.T425.ker_mulQ
#print axioms YangBounds.T425.starMap_eq_mulQ
