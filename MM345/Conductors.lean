module

public import MM345.Generic

@[expose] public section

/-!
# The two conductors `D`, `Z`, reciprocity, and the physical bounds (`lem:two`, `lem:physical`)

For a normalized algorithm `nd : NormAlgData K p f s r` (with `q = f + 1`, `H = P`, `h = p`):
- `mVec u i = etaVec t ⬝ᵥ (alg.U i *ᵥ u)`, `mVec u₀ = 1`
- `M = range mVec` (`finrank = p`)
- `N = range γ` (`finrank = p * s`)
- `BF = range β_F` (`finrank = f * s`)
- `D = (N : M)` (`d = finrank D`), `E = prodSub M D` (`e = finrank E`)
- `Z = (BF : M)` (`z = finrank Z`)
- `T = span {v ↦ C_y(v)ᵀ *ᵥ w | w ∈ P*, y ∈ D}` (`a = finrank T = e` since `H = P`)
- `L = span {v ↦ B_t(v)ᵀ *ᵥ θ | θ ∈ Q*, t ∈ Z}` (`ℓ = finrank L`)

Proves:
- `ortho_M_BF_N`: `prodSub M BF ⊥ N`
- `mul_injective_on_beta`: `∀ u ≠ 0, ∀ b' ∈ im β, mVec u * b' = 0 → b' = 0` (`eq:inject`)
- `growth_M_Z`: `Z ≠ ⊥ → z + p ≤ f * s + 1`
- `two_conductor_bound` (`lem:two`): for `p ≥ 3`, `p * (p * s + f * s) ≤ d + z + (p - 1) * r`
- `phys_bound` (`eq:phys`): for `u ≠ 0`, `f * (e + s - finrank (T u)) ≤ r - p * s`
- `phys2_bound` (`eq:phys2`): `∃ j, p * j ≤ ℓ ∧ (f + 1) * s + p * ℓ ≤ r + j`
-/

namespace MM345

open scoped BigOperators Matrix
open Matrix Module YangBounds

universe u

variable {K : Type u} [Field K] {p f s r : ℕ}

namespace NormAlgData

variable (nd : NormAlgData K p f s r)

/-- The vector `m(u) ∈ K^r` with `m(u)_i = η ⬝ᵥ (U_i *ᵥ u)`. -/
def mVec : (Fin p → K) →ₗ[K] (Fin r → K) where
  toFun u i := etaVec nd.t ⬝ᵥ (nd.alg.U i *ᵥ u)
  map_add' u₁ u₂ := by ext i; rw [Matrix.mulVec_add, dotProduct_add]; rfl
  map_smul' c u := by ext i; rw [Matrix.mulVec_smul, dotProduct_smul]; rfl

theorem mVec_eq_trace (u : Fin p → K) (i : Fin r) :
    nd.mVec u i = (nd.alg.U i * Matrix.of fun k j => u k * etaVec nd.t j).trace := by
  simp only [mVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

theorem mVec_u0 : nd.mVec nd.u₀ = 1 := by ext i; exact nd.one_eq i

/-- Full evaluation map `β : Mat_{(f+1)×s}(K) →ₗ[K] K^r`. -/
def betaMap : Matrix (Fin (f + 1)) (Fin s) K →ₗ[K] (Fin r → K) where
  toFun B i := (nd.alg.V i * B).trace
  map_add' B₁ B₂ := by ext i; rw [Matrix.mul_add, Matrix.trace_add]; rfl
  map_smul' c B := by ext i; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl

/-- Restricted map `β_F : Mat_{f×s}(K) →ₗ[K] K^r`, sending `B' ↦ β(Fmat t * B')`. -/
def betaFMap : Matrix (Fin f) (Fin s) K →ₗ[K] (Fin r → K) where
  toFun B' := nd.betaMap (Fmat nd.t * B')
  map_add' B₁ B₂ := by rw [Matrix.mul_add, map_add]
  map_smul' c B' := by rw [Matrix.mul_smul, map_smul]; rfl

/-- Full evaluation map `γ : Mat_{s×p}(K) →ₗ[K] K^r`. -/
def gammaMap : Matrix (Fin s) (Fin p) K →ₗ[K] (Fin r → K) where
  toFun C i := (nd.alg.W i * C).trace
  map_add' C₁ C₂ := by ext i; rw [Matrix.mul_add, Matrix.trace_add]; rfl
  map_smul' c C := by ext i; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl

theorem betaFMap_apply (B' : Matrix (Fin f) (Fin s) K) (i : Fin r) :
    nd.betaFMap B' i = ((nd.alg.V i * Fmat nd.t) * B').trace := by
  simp [betaFMap, betaMap, Matrix.mul_assoc]

theorem betaMap_injective (hp : 0 < p) : Function.Injective nd.betaMap := by
  intro B₁ B₂ h
  refine sub_eq_zero.mp (nd.alg.beta_injective hp (B₁ - B₂) fun i => ?_)
  have hi := congrFun h i
  simp only [betaMap, LinearMap.coe_mk, AddHom.coe_mk] at hi
  rw [Matrix.mul_sub, Matrix.trace_sub, hi, sub_self]

theorem betaFMap_injective (hp : 0 < p) : Function.Injective nd.betaFMap := by
  intro B₁ B₂ h
  have heq : Fmat nd.t * B₁ = Fmat nd.t * B₂ := nd.betaMap_injective hp h
  ext j k
  have hcol : (Fmat nd.t) *ᵥ (fun r => B₁ r k) = (Fmat nd.t) *ᵥ (fun r => B₂ r k) := by
    ext r; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun heq r) k
  exact congrFun (Fmat_injective nd.t hcol) j

theorem gammaMap_injective : Function.Injective nd.gammaMap := by
  intro C₁ C₂ h
  refine sub_eq_zero.mp (nd.alg.gamma_injective (Nat.succ_pos f) (C₁ - C₂) fun i => ?_)
  have hi := congrFun h i
  simp only [gammaMap, LinearMap.coe_mk, AddHom.coe_mk] at hi
  rw [Matrix.mul_sub, Matrix.trace_sub, hi, sub_self]

theorem mVec_injective (hs : 0 < s) : Function.Injective nd.mVec := by
  intro u₁ u₂ h
  have hA : (Matrix.of fun k j => (u₁ - u₂) k * etaVec nd.t j) = 0 :=
    nd.alg.alpha_injective hs _ fun i => by
      rw [← nd.mVec_eq_trace, map_sub, h, sub_self]; rfl
  ext k
  have hk := congrFun (congrFun hA k) 0
  have he0 : etaVec nd.t 0 = 1 := rfl
  simp only [Matrix.of_apply, he0, mul_one, Matrix.zero_apply, Pi.sub_apply] at hk
  exact sub_eq_zero.mp hk

def Msub : Submodule K (Fin r → K) := LinearMap.range nd.mVec
def Nsub : Submodule K (Fin r → K) := LinearMap.range nd.gammaMap
def BFsub : Submodule K (Fin r → K) := LinearMap.range nd.betaFMap
def Dsub : Submodule K (Fin r → K) := condSub nd.Nsub nd.Msub
def Zsub : Submodule K (Fin r → K) := condSub nd.BFsub nd.Msub
def Esub : Submodule K (Fin r → K) := prodSub nd.Msub nd.Dsub

theorem one_mem_Msub : (1 : Fin r → K) ∈ nd.Msub := ⟨nd.u₀, nd.mVec_u0⟩

theorem finrank_Msub (hs : 0 < s) : finrank K nd.Msub = p := by
  rw [Msub, LinearMap.finrank_range_of_inj (nd.mVec_injective hs), Module.finrank_pi, Fintype.card_fin]

theorem finrank_Nsub : finrank K nd.Nsub = p * s := by
  rw [Nsub, LinearMap.finrank_range_of_inj nd.gammaMap_injective, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one, mul_comm]

theorem finrank_BFsub (hp : 0 < p) : finrank K nd.BFsub = f * s := by
  rw [BFsub, LinearMap.finrank_range_of_inj (nd.betaFMap_injective hp), Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

theorem Dsub_le_Esub : nd.Dsub ≤ nd.Esub := le_prodSub_of_one_mem nd.one_mem_Msub
theorem Esub_le_Nsub : nd.Esub ≤ nd.Nsub := prodSub_condSub_le nd.Nsub nd.Msub
theorem Zsub_le_BFsub : nd.Zsub ≤ nd.BFsub := fun z hz => by
  simpa using hz 1 nd.one_mem_Msub

/-- Fundamental orthogonality: `m(u) * β_F(B') ⬝ᵥ γ(C) = 0`. -/
theorem dot_mVec_betaF_gamma (u : Fin p → K) (B' : Matrix (Fin f) (Fin s) K)
    (C : Matrix (Fin s) (Fin p) K) :
    (nd.mVec u * nd.betaFMap B') ⬝ᵥ nd.gammaMap C = 0 := by
  let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k j => u k * etaVec nd.t j
  have htr : ∑ i : Fin r, nd.mVec u i * nd.betaFMap B' i * nd.gammaMap C i =
      (C * (A * (Fmat nd.t * B'))).trace := by
    rw [nd.alg.correct A (Fmat nd.t * B') C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nd.mVec_eq_trace]; rfl
  have hzero : A * (Fmat nd.t * B') = 0 := by
    rw [← Matrix.mul_assoc]
    have hAF : A * Fmat nd.t = 0 := by
      ext k c
      have hc := congrFun (etaVec_vecMul_Fmat nd.t) c
      simp only [Matrix.mul_apply, A, Matrix.of_apply, Matrix.vecMul, dotProduct,
        Pi.zero_apply] at hc ⊢
      calc ∑ j, u k * etaVec nd.t j * Fmat nd.t j c
          = u k * ∑ j, etaVec nd.t j * Fmat nd.t j c := by rw [Finset.mul_sum]; congr 1; ext j; ring
        _ = 0 := by rw [hc, mul_zero]
    rw [hAF, Matrix.zero_mul]
  show ∑ i : Fin r, nd.mVec u i * nd.betaFMap B' i * nd.gammaMap C i = 0
  rw [htr, hzero, Matrix.mul_zero, Matrix.trace_zero]

theorem ortho_prod_M_BF_N :
    ∀ x ∈ prodSub nd.Msub nd.BFsub, ∀ y ∈ nd.Nsub, x ⬝ᵥ y = 0 := by
  intro x hx y hy
  obtain ⟨C, rfl⟩ := hy
  refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ nd.gammaMap C = 0) ?_
    (by simp) (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
    (fun c a _ ha => by rw [smul_dotProduct, ha, smul_zero]) hx
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨B', rfl⟩, rfl⟩
  exact nd.dot_mVec_betaF_gamma u B' C

theorem ortho_BF_N : ∀ x ∈ nd.BFsub, ∀ y ∈ nd.Nsub, x ⬝ᵥ y = 0 := fun x hx y hy =>
  nd.ortho_prod_M_BF_N x (le_prodSub_of_one_mem nd.one_mem_Msub hx) y hy

/-- `eq:inject`: for every `u ≠ 0` and `B`, `m(u) * β(B) = 0 → B = 0`. -/
theorem mul_mVec_beta_eq_zero (u : Fin p → K) (hu : u ≠ 0)
    (B : Matrix (Fin (f + 1)) (Fin s) K) (h : nd.mVec u * nd.betaMap B = 0) : B = 0 := by
  have hzero : ∀ V ∈ Submodule.span K {V | ∃ i : Fin r, nd.mVec u i ≠ 0 ∧ V = nd.alg.V i},
      (V * B).trace = 0 := by
    intro V hV
    refine Submodule.span_induction (p := fun V _ => (V * B).trace = 0) ?_
      (by simp) (fun a b _ _ ha hb => by rw [Matrix.add_mul, Matrix.trace_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [Matrix.smul_mul, Matrix.trace_smul, ha, smul_zero]) hV
    rintro _ ⟨i, hi, rfl⟩
    have h0 := congrFun h i
    exact (mul_eq_zero.mp h0).resolve_left hi
  have htop : Submodule.span K {V | ∃ i : Fin r, nd.mVec u i ≠ 0 ∧ V = nd.alg.V i} = ⊤ :=
    nd.span_of_supp u hu
  ext j k
  have hunit := hzero (unitMatrix k j) (by rw [htop]; trivial)
  have ht : (unitMatrix k j * B).trace = B j k := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
    · simp
  rwa [ht] at hunit

theorem no_zp_M_Z (hp : 0 < p) :
    ∀ x ∈ nd.Msub, ∀ z ∈ nd.Zsub, x * z = 0 → x = 0 ∨ z = 0 := by
  rintro _ ⟨u, rfl⟩ z hz hxz
  by_cases hu : u = 0
  · exact Or.inl (by simp [hu])
  · right
    obtain ⟨B', hB'⟩ := nd.Zsub_le_BFsub hz
    rw [← hB'] at hxz ⊢
    have h0 : Fmat nd.t * B' = 0 := nd.mul_mVec_beta_eq_zero u hu (Fmat nd.t * B') hxz
    have hB0 : B' = 0 := nd.betaFMap_injective hp (by
      show nd.betaMap (Fmat nd.t * B') = nd.betaMap (Fmat nd.t * 0)
      rw [h0, Matrix.mul_zero])
    exact hB0.symm ▸ (map_zero nd.betaFMap)

/-- Growth on `M × Z`: if `Z ≠ ⊥`, then `z + p ≤ f * s + 1`. -/
theorem growth_M_Z (hp : 0 < p) (hs : 0 < s) (hZ : nd.Zsub ≠ ⊥) :
    finrank K nd.Zsub + p ≤ f * s + 1 := by
  have hM : nd.Msub ≠ ⊥ := by
    intro h0; have := nd.finrank_Msub hs; rw [h0, finrank_bot] at this; omega
  have hg := growth_lemma nd.Msub nd.Zsub hM hZ (nd.no_zp_M_Z hp)
  rw [nd.finrank_Msub hs, add_comm] at hg
  have hle : finrank K (prodSub nd.Msub nd.Zsub) ≤ f * s :=
    (Submodule.finrank_mono (prodSub_condSub_le nd.BFsub nd.Msub)).trans (nd.finrank_BFsub hp).le
  omega

/-! ## `lem:two`: `d + z ≥ p * (p * s + f * s) - (p - 1) * r` for `p ≥ 3` -/

/-- Orthogonal complement of a subspace of `K^r` under the standard dot product. -/
def perp {ι : Type*} [Fintype ι] (X : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {v | ∀ x ∈ X, v ⬝ᵥ x = 0}
  add_mem' {v₁ v₂} h₁ h₂ x hx := by rw [add_dotProduct, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := zero_dotProduct x
  smul_mem' c v h x hx := by rw [smul_dotProduct, h x hx, smul_zero]

theorem finrank_add_finrank_perp {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Submodule K (ι → K)) :
    finrank K X + finrank K (perp X) = Fintype.card ι := by
  let φ : (ι → K) →ₗ[K] (X →ₗ[K] K) := {
    toFun := fun v => {
      toFun := fun x => v ⬝ᵥ x.val
      map_add' := fun x₁ x₂ => dotProduct_add _ _ _
      map_smul' := fun c x => by
        show v ⬝ᵥ (c • x.val) = c • (v ⬝ᵥ x.val)
        exact dotProduct_smul c v x.val
    }
    map_add' := fun v₁ v₂ => by ext x; exact add_dotProduct _ _ _
    map_smul' := fun c v => by ext x; simp [smul_dotProduct]
  }
  have hker : LinearMap.ker φ = perp X := by
    ext v; simp [φ, perp, LinearMap.ext_iff]
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨X', hX'⟩ := Submodule.exists_isCompl X
    let e := Submodule.prodEquivOfIsCompl X X' hX'
    let g : (ι → K) →ₗ[K] K := f.comp ((LinearMap.fst K X X').comp e.symm.toLinearMap)
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext ⟨x, hx⟩
    show ∑ i : ι, g (Pi.single i 1) * x i = f ⟨x, hx⟩
    have hx_exp : x = ∑ i : ι, x i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hg : g x = ∑ i : ι, g (Pi.single i 1) * x i := by
      conv_lhs => rw [hx_exp]
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [← hg]
    have he : e.symm x = (⟨x, hx⟩, 0) := by
      apply e.injective; rw [e.apply_symm_apply]
      exact (add_zero x).symm
    simp [g, he]
  have hnull := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    Module.finrank_linearMap_self K K X, Module.finrank_pi] at hnull
  omega

/-- Auxiliary rank inequality for orthogonal subspaces of `J² × (J^*)²`. -/
theorem ortho_pair_dim_le {c : ℕ} (P Q : Submodule K (Fin 2 × Fin c → K))
    (hortho : ∀ v ∈ P, ∀ w ∈ Q,
      (∑ a : Fin c, (v (0, a) * w (1, a) - v (1, a) * w (0, a))) = 0) :
    finrank K P + finrank K Q ≤ 2 * c := by
  let flip : (Fin 2 × Fin c → K) →ₗ[K] (Fin 2 × Fin c → K) := {
    toFun := fun w ⟨b, a⟩ => if b = 0 then -w (1, a) else w (0, a)
    map_add' := fun w₁ w₂ => by ext ⟨b, a⟩; fin_cases b <;> simp <;> ring
    map_smul' := fun t w => by ext ⟨b, a⟩; fin_cases b <;> simp <;> ring
  }
  have hflip_inj : Function.Injective flip := by
    intro w₁ w₂ h; ext ⟨b, a⟩
    fin_cases b
    · have h1 := congrFun h (1, a); exact h1
    · have h1 := congrFun h (0, a); exact neg_injective h1
  have hsub : Q.map flip ≤ perp P := by
    rintro _ ⟨w, hw, rfl⟩ v hv
    have := hortho v hv w hw
    show (∑ p : Fin 2 × Fin c, flip w p * v p) = 0
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [flip, LinearMap.coe_mk, AddHom.coe_mk, ite_true, show (1 : Fin 2) ≠ 0 by decide,
      ite_false]
    rw [← Finset.sum_add_distrib]
    calc ∑ a : Fin c, (-w (1, a) * v (0, a) + w (0, a) * v (1, a))
        = ∑ a : Fin c, -(v (0, a) * w (1, a) - v (1, a) * w (0, a)) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = -(∑ a : Fin c, (v (0, a) * w (1, a) - v (1, a) * w (0, a))) := by
          rw [Finset.sum_neg_distrib]
      _ = 0 := by rw [this, neg_zero]
  have h1 := finrank_add_finrank_perp P
  have h2 : finrank K Q ≤ finrank K (perp P) := by
    rw [(Submodule.equivMapOfInjective flip hflip_inj Q).finrank_eq]
    exact Submodule.finrank_mono hsub
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  omega

/-- Coordinate-counting lower bound: for any subspace `V ⊆ (Fin k → Fin c → K)`,
`(k - 1) * finrank V ≤ ∑_{i < j} finrank (proj_{i, j} V)`. -/
theorem sum_pair_proj_ge {k c : ℕ} (V : Submodule K (Fin k × Fin c → K)) :
    (k - 1) * finrank K V ≤
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
        finrank K (V.map (LinearMap.funLeft K K (fun p : Fin 2 × Fin c =>
          (if p.1 = 0 then i else j, p.2)))) := by
  let t := finrank K V
  let b := Module.finBasis K V
  -- Pick `t` linearly independent coordinate projections on `V` via `exists_linearIndependent`
  let coord (idx : Fin k × Fin c) : V →ₗ[K] K := (LinearMap.proj idx).comp V.subtype
  have hsp : Submodule.span K (Set.range coord) = ⊤ := by
    rw [eq_top_iff]; intro f _
    by_contra hnot
    let eDual : (V →ₗ[K] K) →ₗ[K] (Fin (finrank K V) → K) :=
      { toFun := fun g i => g (b i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have heDual_inj : Function.Injective eDual := fun g₁ g₂ h =>
      b.ext fun i => congrFun h i
    obtain ⟨φ, hφ_ker, hφ_ne⟩ := exists_linearForm_sep
      ((Submodule.span K (Set.range coord)).map eDual)
      (eDual f) (fun ⟨g, hg, heq⟩ => hnot (heDual_inj heq ▸ hg))
    let v : V := ∑ i, φ (Pi.single i 1) • b i
    have hv_zero : ∀ idx, v.val idx = 0 := fun idx => by
      have h0 : φ (eDual (coord idx)) = 0 :=
        hφ_ker (eDual (coord idx)) ⟨coord idx, Submodule.subset_span ⟨idx, rfl⟩, rfl⟩
      have hval : φ (eDual (coord idx)) = ∑ i, φ (Pi.single i 1) * (b i).val idx := by
        rw [show eDual (coord idx) = ∑ i, coord idx (b i) • Pi.single i (1 : K) by
          ext j; simp [eDual, Finset.sum_apply, Pi.single_apply]]
        simp [map_sum, map_smul, smul_eq_mul, coord, mul_comm]
      rw [hval] at h0
      simpa [v, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply] using h0
    have hv0 : v = 0 := Subtype.ext (funext hv_zero)
    apply hφ_ne
    have hval : φ (eDual f) = f v := by
      rw [show eDual f = ∑ i, f (b i) • Pi.single i (1 : K) by
        ext j; simp [eDual, Finset.sum_apply, Pi.single_apply]]
      simp [v, map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hval, hv0, map_zero]
  obtain ⟨S, hS_sub, hS_sp, hS_li⟩ := exists_linearIndependent K (Set.range coord)
  have hS_fin : S.Finite := (Set.finite_range _).subset hS_sub
  let _ : Fintype S := hS_fin.fintype
  have hS_card : Fintype.card S = t := by
    have := finrank_span_eq_card hS_li
    rw [Subtype.range_coe, hS_sp, hsp, finrank_top, Module.finrank_linearMap_self K K V] at this
    exact this.symm
  choose g hg using fun x : S => hS_sub x.property
  have hginj : Function.Injective g := fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])
  let P : Finset (Fin k × Fin c) := Finset.univ.image g
  have hP_card : P.card = t := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, hS_card]
  have hP_li : LinearIndependent K (fun x : P => coord x.val) := by
    have : ∀ x : P, ∃ s : S, g s = x.val := fun x => by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp x.property
      exact ⟨s, hs⟩
    choose toS htoS using this
    have hinj : Function.Injective toS := fun a b hab => Subtype.ext (by rw [← htoS a, ← htoS b, hab])
    have hcomp : LinearIndependent K (Subtype.val ∘ toS) := hS_li.comp toS hinj
    have heq : (Subtype.val ∘ toS) = (fun x : P => coord x.val) :=
      funext fun x => (hg (toS x)).symm.trans (congrArg coord (htoS x))
    rwa [← heq]
  -- Count `P ∩ ({i, j} × Fin c)` for every `i < j`:
  let ti (i : Fin k) : ℕ := (P.filter fun x => x.1 = i).card
  have hsum_ti : ∑ i : Fin k, ti i = t := by
    rw [← hP_card]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)) fun i => P.filter fun x => x.1 = i := by
      intro i _ j _ hij; show Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hij ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext x; simp
  have hpair_ge : ∀ (i j : Fin k), i < j →
      ti i + ti j ≤ finrank K (V.map (LinearMap.funLeft K K (fun p : Fin 2 × Fin c =>
        (if p.1 = 0 then i else j, p.2)))) := by
    intro i j hij
    let π := LinearMap.funLeft K K (fun p : Fin 2 × Fin c => (if p.1 = 0 then i else j, p.2))
    let Pij := P.filter fun x => x.1 = i ∨ x.1 = j
    have hPij_card : Pij.card = ti i + ti j := by
      rw [show Pij = (P.filter fun x => x.1 = i) ∪ (P.filter fun x => x.1 = j) by
        ext x; simp [Pij, and_or_left]]
      exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (ne_of_lt hij) ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
    -- The `Pij` coordinates define linearly independent functionals on `V.map π`!
    let cproj (x : Pij) : (V.map π) →ₗ[K] K := {
      toFun := fun w => w.val (if x.val.1 = i then 0 else 1, x.val.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hcli : LinearIndependent K cproj := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      let β : P → K := fun y =>
        if h : y.val ∈ Pij then α ⟨y.val, h⟩ else 0
      have hβ : ∑ y : P, β y • coord y.val = 0 := by
        ext v
        have hv := congrArg (fun f => f ⟨π v.val, v.val, v.property, rfl⟩) hα
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at hv ⊢
        calc ∑ y : P, β y * coord y.val v
            = ∑ x : Pij, α x * coord x.val v := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : P => y.val ∈ Pij)]
              have hzero : ∑ y ∈ Finset.univ.filter (fun y : P => y.val ∉ Pij), β y * coord y.val v = 0 :=
                Finset.sum_eq_zero fun y hy => by simp [β, (Finset.mem_filter.mp hy).2]
              rw [hzero, add_zero]
              refine Finset.sum_bij (fun y hy => ⟨y.val, (Finset.mem_filter.mp hy).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => Subtype.ext (by
                  have hv : (⟨a.val, _⟩ : Pij).val = (⟨b.val, _⟩ : Pij).val := congrArg Subtype.val h
                  exact hv))
                (fun x _ => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩, Subtype.ext rfl⟩)
                (fun y hy => by simp [β, (Finset.mem_filter.mp hy).2])
          _ = ∑ x : Pij, α x * cproj x ⟨π v.val, v.val, v.property, rfl⟩ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              congr 1
              rcases (Finset.mem_filter.mp x.property).2 with hxi | hxj
              · simp only [cproj, coord, π, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
                  LinearMap.proj_apply, Submodule.subtype_apply, LinearMap.funLeft_apply, hxi, ite_true]
                exact congrArg v.val (Prod.ext hxi rfl)
              · have hne : x.val.1 ≠ i := by rw [hxj]; exact (ne_of_lt hij).symm
                simp only [cproj, coord, π, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
                  LinearMap.proj_apply, Submodule.subtype_apply, LinearMap.funLeft_apply, hne, ite_false]
                exact congrArg v.val (Prod.ext hxj rfl)
          _ = 0 := hv
      intro x
      have hx := Fintype.linearIndependent_iff.mp hP_li β hβ ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
      simpa [β, x.property] using hx
    calc ti i + ti j = Fintype.card Pij := by rw [Fintype.card_coe, hPij_card]
      _ ≤ finrank K ((V.map π) →ₗ[K] K) := hcli.fintype_card_le_finrank
      _ = finrank K (V.map π) := Module.finrank_linearMap_self K K _
  -- Sum `ti i + ti j` over all `i < j`: equals `(k - 1) * ∑ i, ti i = (k - 1) * t`!
  have hsum_pairs : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j) =
      (k - 1) * ∑ i : Fin k, ti i := by
    have hsym : 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j) =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), (ti i + ti j) := by
      have hsplit : ∀ i : Fin k, Finset.univ.filter (· ≠ i) =
          Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
        intro i; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          ne_iff_lt_or_gt, or_comm]
      symm
      calc ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), (ti i + ti j)
          = ∑ i : Fin k, (∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j) +
              ∑ j ∈ Finset.univ.filter (· < i), (ti i + ti j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsplit i, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 =>
              lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
        _ = (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j)) +
            (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i), (ti i + ti j)) := Finset.sum_add_distrib
        _ = 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j) := by
            have hswap : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i), (ti i + ti j) =
                ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j) := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> omega
            omega
    have hrhs : ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), (ti i + ti j) =
        2 * (k - 1) * ∑ i : Fin k, ti i := by
      have hcard_ne : ∀ i : Fin k, (Finset.univ.filter (· ≠ i)).card = k - 1 := by
        intro i
        have : Finset.univ.filter (· ≠ i) = Finset.univ.erase i := by ext j; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      calc ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), (ti i + ti j)
          = ∑ i : Fin k, (k - 1) * ti i +
            ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· ≠ i), ti j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_ne i, smul_eq_mul]
        _ = (k - 1) * ∑ i : Fin k, ti i + (k - 1) * ∑ j : Fin k, ti j := by
            rw [← Finset.mul_sum]; congr 1
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : ∑ i : Fin k, (if j ≠ i then ti j else 0) =
                ∑ i ∈ Finset.univ.filter (· ≠ j), ti j := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by simp [ne_comm]
            rw [this, Finset.sum_const, hcard_ne j, smul_eq_mul]
        _ = 2 * (k - 1) * ∑ i : Fin k, ti i := by ring
    have heq2 : 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j) =
        2 * ((k - 1) * ∑ i : Fin k, ti i) := by rw [hsym, hrhs]; ring
    omega
  calc (k - 1) * finrank K V
      = (k - 1) * ∑ i : Fin k, ti i := by rw [hsum_ti]
    _ = ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), (ti i + ti j) := hsum_pairs.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
        hpair_ge i j (Finset.mem_filter.mp hj).2

/-- **`lem:two` (Peng–Wu)**: for `p ≥ 3`, `d + z ≥ p * (p * s + f * s) - (p - 1) * r`. -/
theorem two_conductor_bound (hp3 : 3 ≤ p) (hs : 0 < s) :
    p * (p * s + f * s) ≤ finrank K nd.Dsub + finrank K nd.Zsub + (p - 1) * r := by
  have hp : 0 < p := by omega
  let k := p - 1
  have hk2 : 2 ≤ k := by omega
  -- Extend `u₀` to a basis `e : Fin (k + 1) → (Fin p → K)` with `e 0 = u₀`.
  obtain ⟨e₀, he₀⟩ : ∃ b : Module.Basis (Fin p) K (Fin p → K), b ⟨0, hp⟩ = nd.u₀ := by
    have hr_pos : 0 < r := by
      by_contra h0r; push Not at h0r
      have hpos : 0 < finrank K nd.Nsub := by rw [nd.finrank_Nsub]; positivity
      have hle : finrank K nd.Nsub ≤ r :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_fin])
      omega
    have hu0_ne : nd.u₀ ≠ 0 := by
      intro h0
      have h1 := nd.one_eq ⟨0, hr_pos⟩
      rw [h0, Matrix.mulVec_zero, dotProduct_zero] at h1
      exact zero_ne_one h1
    have hli : LinearIndependent K (fun _ : Fin 1 => nd.u₀) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have h0 : g 0 • nd.u₀ = 0 := by simpa using hg
      exact (smul_eq_zero.mp h0).resolve_right hu0_ne
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range fun _ : Fin 1 => nd.u₀))
    let bW := Module.finBasis K W
    have hdimW : finrank K W = k := by
      have := Submodule.finrank_add_eq_of_isCompl hW
      rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at this
      omega
    let fvec : Fin p → (Fin p → K) := fun i =>
      if h : i.val = 0 then nd.u₀ else (bW ⟨i.val - 1, by omega⟩).val
    let b1 : Module.Basis (Fin p) K (Fin p → K) := by
      refine Module.Basis.mk (v := fvec) ?_ ?_
      · rw [Fintype.linearIndependent_iff]; intro g hg
        have hsum : g ⟨0, hp⟩ • nd.u₀ + ∑ i : Fin k, g ⟨i.val + 1, by omega⟩ • (bW ⟨i.val, by omega⟩).val = 0 := by
          have hs : ∑ i : Fin p, g i • fvec i =
              g ⟨0, hp⟩ • nd.u₀ + ∑ i : Fin k, g ⟨i.val + 1, by omega⟩ • (bW ⟨i.val, by omega⟩).val := by
            have h1 := Fintype.sum_equiv (finCongr (by omega : k + 1 = p))
              (fun j : Fin (k + 1) => g ⟨j.val, by omega⟩ • fvec ⟨j.val, by omega⟩)
              (fun i : Fin p => g i • fvec i) (fun j => rfl)
            rw [← h1, Fin.sum_univ_succ]
            simp [fvec]
          rwa [← hs]
        have hmem1 : g ⟨0, hp⟩ • nd.u₀ ∈ Submodule.span K (Set.range fun _ : Fin 1 => nd.u₀) :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        have hmem2 : ∑ i : Fin k, g ⟨i.val + 1, by omega⟩ • (bW ⟨i.val, by omega⟩).val ∈ W :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bW ⟨i.val, by omega⟩).property
        have h0_eq : g ⟨0, hp⟩ • nd.u₀ = 0 := by
          have : g ⟨0, hp⟩ • nd.u₀ = -∑ i : Fin k, g ⟨i.val + 1, by omega⟩ • (bW ⟨i.val, by omega⟩).val :=
            eq_neg_of_add_eq_zero_left hsum
          have hmem : g ⟨0, hp⟩ • nd.u₀ ∈ _ ⊓ W := ⟨hmem1, this ▸ W.neg_mem hmem2⟩
          rw [hW.inf_eq_bot] at hmem; exact hmem
        have h1_eq : ∑ i : Fin k, g ⟨i.val + 1, by omega⟩ • (bW ⟨i.val, by omega⟩).val = 0 := by
          rwa [h0_eq, zero_add] at hsum
        intro i
        by_cases hi : i.val = 0
        · have := (smul_eq_zero.mp h0_eq).resolve_right hu0_ne
          convert this using 2; exact Fin.ext hi
        · have hliW := Fintype.linearIndependent_iff.mp bW.linearIndependent
            (fun j : Fin (finrank K W) => g ⟨j.val + 1, by omega⟩)
            (Subtype.ext (by
              have := h1_eq
              rw [Submodule.coe_sum]
              simp only [Submodule.coe_smul_of_tower]
              rw [show ∑ j : Fin (finrank K W), g ⟨j.val + 1, by omega⟩ • (bW j).val =
                  ∑ j : Fin k, g ⟨j.val + 1, by omega⟩ • (bW ⟨j.val, by omega⟩).val from
                Fintype.sum_equiv (finCongr hdimW) _ _ fun j => by simp]
              exact this))
          have := hliW ⟨i.val - 1, by omega⟩
          convert this using 2; exact Fin.ext (by dsimp; omega)
      · intro v _
        have hv : v ∈ Submodule.span K (Set.range fun _ : Fin 1 => nd.u₀) ⊔ W := by
          rw [hW.sup_eq_top]; trivial
        obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
        refine Submodule.add_mem _ ?_ ?_
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (by
            simpa [Set.range_const] using ha)
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, hp⟩, by simp [fvec]⟩)
        · have hw_eq : w = ∑ j, bW.repr ⟨w, hw⟩ j • (bW j).val := by
            have hsr := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)
            rw [Submodule.coe_sum] at hsr
            exact hsr.symm
          rw [hw_eq]
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨j.val + 1, by omega⟩, by simp [fvec]⟩)
    exact ⟨b1, by simp [b1, fvec]⟩
  let x (i : Fin k) : Fin r → K := nd.mVec (e₀ ⟨i.val + 1, by omega⟩)
  have hx_mem : ∀ i, x i ∈ nd.Msub := fun i => ⟨_, rfl⟩
  have hM_span : ∀ m ∈ nd.Msub, ∃ c₀ : K, ∃ c : Fin k → K, m = c₀ • (1 : Fin r → K) + ∑ i, c i • x i := by
    rintro _ ⟨u, rfl⟩
    refine ⟨e₀.repr u ⟨0, hp⟩, fun i => e₀.repr u ⟨i.val + 1, by omega⟩, ?_⟩
    conv_lhs => rw [← e₀.sum_repr u]
    rw [map_sum]
    have hsplit : ∑ j : Fin p, nd.mVec (e₀.repr u j • e₀ j) =
        nd.mVec (e₀.repr u ⟨0, hp⟩ • e₀ ⟨0, hp⟩) +
        ∑ i : Fin k, nd.mVec (e₀.repr u ⟨i.val + 1, by omega⟩ • e₀ ⟨i.val + 1, by omega⟩) := by
      have h1 := Fintype.sum_equiv (finCongr (by omega : k + 1 = p))
        (fun j : Fin (k + 1) => nd.mVec (e₀.repr u ⟨j.val, by omega⟩ • e₀ ⟨j.val, by omega⟩))
        (fun j : Fin p => nd.mVec (e₀.repr u j • e₀ j)) (fun _ => rfl)
      rw [← h1, Fin.sum_univ_succ]
      rfl
    rw [hsplit]; simp [map_smul, he₀, nd.mVec_u0, x]
  -- Define `J = perp N / BF` and `J* = perp BF / N` (both of dimension `c = r - n - b`)
  let c := r - p * s - f * s
  have hBF_le_perpN : nd.BFsub ≤ perp nd.Nsub := fun b hb y hy => nd.ortho_BF_N b hb y hy
  have hN_le_perpBF : nd.Nsub ≤ perp nd.BFsub := fun y hy b hb => by
    rw [dotProduct_comm]; exact nd.ortho_BF_N b hb y hy
  let J := perp nd.Nsub ⧸ nd.BFsub.comap (perp nd.Nsub).subtype
  let Js := perp nd.BFsub ⧸ nd.Nsub.comap (perp nd.BFsub).subtype
  have hdim_J : finrank K J = c := by
    have h1 := finrank_add_finrank_perp nd.Nsub
    rw [nd.finrank_Nsub] at h1
    have h2 := Submodule.finrank_quotient_add_finrank (nd.BFsub.comap (perp nd.Nsub).subtype)
    have h3 : finrank K (nd.BFsub.comap (perp nd.Nsub).subtype) = f * s := by
      have heq : (nd.BFsub.comap (perp nd.Nsub).subtype).map (perp nd.Nsub).subtype = nd.BFsub := by
        ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
        exact ⟨fun ⟨_, hv, he⟩ => he ▸ hv, fun hv => ⟨⟨v, hBF_le_perpN hv⟩, hv, rfl⟩⟩
      rw [(Submodule.equivMapOfInjective (perp nd.Nsub).subtype (perp nd.Nsub).subtype_injective _).finrank_eq,
        heq, nd.finrank_BFsub hp]
    rw [h3] at h2; rw [Fintype.card_fin] at h1
    change finrank K J + f * s = finrank K (perp nd.Nsub) at h2
    omega
  have hdim_Js : finrank K Js = c := by
    have h1 := finrank_add_finrank_perp nd.BFsub
    rw [nd.finrank_BFsub hp] at h1
    have h2 := Submodule.finrank_quotient_add_finrank (nd.Nsub.comap (perp nd.BFsub).subtype)
    have h3 : finrank K (nd.Nsub.comap (perp nd.BFsub).subtype) = p * s := by
      have heq : (nd.Nsub.comap (perp nd.BFsub).subtype).map (perp nd.BFsub).subtype = nd.Nsub := by
        ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
        exact ⟨fun ⟨_, hv, he⟩ => he ▸ hv, fun hv => ⟨⟨v, hN_le_perpBF hv⟩, hv, rfl⟩⟩
      rw [(Submodule.equivMapOfInjective (perp nd.BFsub).subtype (perp nd.BFsub).subtype_injective _).finrank_eq,
        heq, nd.finrank_Nsub]
    rw [h3] at h2; rw [Fintype.card_fin] at h1
    change finrank K Js + p * s = finrank K (perp nd.BFsub) at h2
    omega
  -- Perfect pairing `pair : J →ₗ[K] (Js →ₗ[K] K)` induces an equiv `J ≃ₗ[K] (Fin c → K)`
  -- and `Js ≃ₗ[K] (Fin c → K)` with `pair v w = evJ v ⬝ᵥ evJs w`!
  let bJ := Module.finBasis K J
  let eJ : J ≃ₗ[K] (Fin c → K) := bJ.equivFun.trans (LinearEquiv.funCongrLeft K K (finCongr hdim_J.symm))
  -- Build dual basis on `Js` via the nondegenerate pairing `J × Js → K`:
  let pair : Js →ₗ[K] (J →ₗ[K] K) := {
    toFun := fun w =>
      Submodule.liftQ _ {
        toFun := fun v => v.val ⬝ᵥ (Quotient.out w).val
        map_add' := fun _ _ => add_dotProduct _ _ _
        map_smul' := fun t _ => by simp [smul_dotProduct]
      } (by
        intro v hv
        show v.val ⬝ᵥ (Quotient.out w).val = 0
        rw [dotProduct_comm]
        exact (Quotient.out w).property v.val hv)
    map_add' := fun w₁ w₂ => by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
      have hsub : ((Quotient.out (w₁ + w₂)).val -
          ((Quotient.out w₁).val + (Quotient.out w₂).val)) ∈ nd.Nsub := by
        have hq : Submodule.Quotient.mk (p := nd.Nsub.comap (perp nd.BFsub).subtype)
            (Quotient.out (w₁ + w₂) -
              (Quotient.out w₁ + Quotient.out w₂)) = 0 := by
          rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add]
          exact sub_eq_zero.mpr (by
            have h12 : (Submodule.Quotient.mk (Quotient.out (w₁ + w₂)) : Js) = w₁ + w₂ := Quotient.out_eq _
            have h1 : (Submodule.Quotient.mk (Quotient.out w₁) : Js) = w₁ := Quotient.out_eq _
            have h2 : (Submodule.Quotient.mk (Quotient.out w₂) : Js) = w₂ := Quotient.out_eq _
            rw [h12, h1, h2])
        exact (Submodule.Quotient.mk_eq_zero (nd.Nsub.comap (perp nd.BFsub).subtype)).mp hq
      have h0 : v.val ⬝ᵥ ((Quotient.out (w₁ + w₂)).val -
          ((Quotient.out w₁).val + (Quotient.out w₂).val)) = 0 := v.property _ hsub
      change v.val ⬝ᵥ (Quotient.out (w₁ + w₂)).val =
        v.val ⬝ᵥ (Quotient.out w₁).val + v.val ⬝ᵥ (Quotient.out w₂).val
      rw [dotProduct_sub, dotProduct_add] at h0; linear_combination h0
    map_smul' := fun t w => by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
      have hsub : ((Quotient.out (t • w)).val -
          t • (Quotient.out w).val) ∈ nd.Nsub := by
        have hq : Submodule.Quotient.mk (p := nd.Nsub.comap (perp nd.BFsub).subtype)
            (Quotient.out (t • w) - t • Quotient.out w) = 0 := by
          rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
          exact sub_eq_zero.mpr (by
            have ht : (Submodule.Quotient.mk (Quotient.out (t • w)) : Js) = t • w := Quotient.out_eq _
            have h1 : (Submodule.Quotient.mk (Quotient.out w) : Js) = w := Quotient.out_eq _
            rw [ht, h1])
        exact (Submodule.Quotient.mk_eq_zero (nd.Nsub.comap (perp nd.BFsub).subtype)).mp hq
      have h0 : v.val ⬝ᵥ ((Quotient.out (t • w)).val -
          t • (Quotient.out w).val) = 0 := v.property _ hsub
      change v.val ⬝ᵥ (Quotient.out (t • w)).val = t * (v.val ⬝ᵥ (Quotient.out w).val)
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h0
      exact sub_eq_zero.mp h0
  }
  have hpair_mk : ∀ (v : perp nd.Nsub) (w : perp nd.BFsub),
      pair (Submodule.Quotient.mk w) (Submodule.Quotient.mk v) = v.val ⬝ᵥ w.val := by
    intro v w
    have hsub : (Quotient.out (Submodule.Quotient.mk w : Js)).val - w.val ∈ nd.Nsub :=
      (Submodule.Quotient.mk_eq_zero (nd.Nsub.comap (perp nd.BFsub).subtype)).mp
        (by
          rw [Submodule.Quotient.mk_sub]
          exact sub_eq_zero.mpr (Quotient.out_eq (Submodule.Quotient.mk w : Js)))
    have h0 : v.val ⬝ᵥ ((Quotient.out (Submodule.Quotient.mk w : Js)).val - w.val) = 0 :=
      v.property _ hsub
    rw [dotProduct_sub] at h0
    show v.val ⬝ᵥ (Quotient.out (Submodule.Quotient.mk w : Js)).val = v.val ⬝ᵥ w.val
    exact sub_eq_zero.mp h0
  have hpair_inj : Function.Injective pair := by
    intro w₁ w₂ hw
    refine sub_eq_zero.mp ?_
    obtain ⟨w, hw_eq⟩ := Submodule.Quotient.mk_surjective _ (w₁ - w₂)
    rw [← hw_eq, Submodule.Quotient.mk_eq_zero]
    have hperp : w.val ∈ perp (perp nd.Nsub) := fun v hv => by
      have h0 := LinearMap.congr_fun hw (Submodule.Quotient.mk ⟨v, hv⟩)
      have h1 := hpair_mk ⟨v, hv⟩ w
      have h2 : pair (Submodule.Quotient.mk w) (Submodule.Quotient.mk ⟨v, hv⟩) = 0 := by
        rw [hw_eq, map_sub, LinearMap.sub_apply, h0, sub_self]
      rw [h1, dotProduct_comm] at h2; exact h2
    -- `perp (perp N) = N` by dimension!
    have hN_eq : nd.Nsub = perp (perp nd.Nsub) :=
      Submodule.eq_of_le_of_finrank_eq (fun y hy v hv => by rw [dotProduct_comm]; exact hv y hy)
        (by
          have h1 := finrank_add_finrank_perp nd.Nsub
          have h2 := finrank_add_finrank_perp (perp nd.Nsub)
          omega)
    exact hN_eq ▸ hperp
  let eJs : Js →ₗ[K] (Fin c → K) := {
    toFun := fun w a => pair w (eJ.symm (Pi.single a 1))
    map_add' := fun w₁ w₂ => by ext a; simp
    map_smul' := fun t w => by ext a; simp
  }
  have heJs_inj : Function.Injective eJs := by
    intro w₁ w₂ h
    apply hpair_inj; refine LinearMap.ext fun v => ?_
    have hv : v = ∑ a : Fin c, eJ v a • eJ.symm (Pi.single a 1) := by
      apply eJ.injective; ext a; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [map_smul, map_smul]; congr 1; exact congrFun h a
  have hpair_dot : ∀ (v : perp nd.Nsub) (w : perp nd.BFsub),
      ∑ a : Fin c, eJ (Submodule.Quotient.mk v) a * eJs (Submodule.Quotient.mk w) a =
        v.val ⬝ᵥ w.val := by
    intro v w
    rw [← hpair_mk v w]
    have hv : (Submodule.Quotient.mk v : J) =
        ∑ a : Fin c, eJ (Submodule.Quotient.mk v) a • eJ.symm (Pi.single a 1) := by
      apply eJ.injective; ext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp [map_sum, map_smul, eJs, smul_eq_mul]
  -- Define `Φ : BF →ₗ[K] (Fin k × Fin c → K)` and `Ψ : N →ₗ[K] (Fin k × Fin c → K)`!
  have hmem_J : ∀ (i : Fin k) (b : Fin r → K), b ∈ nd.BFsub → x i * b ∈ perp nd.Nsub :=
    fun i b hb y hy => nd.ortho_prod_M_BF_N _ (mul_mem_prodSub (hx_mem i) hb) y hy
  have hmem_Js : ∀ (i : Fin k) (y : Fin r → K), y ∈ nd.Nsub → x i * y ∈ perp nd.BFsub :=
    fun i y hy b hb => by
      have hdot : (x i * y) ⬝ᵥ b = (x i * b) ⬝ᵥ y := by
        simp only [dotProduct, Pi.mul_apply]; congr 1; ext j; ring
      rw [hdot]; exact nd.ortho_prod_M_BF_N _ (mul_mem_prodSub (hx_mem i) hb) y hy
  let Φ : nd.BFsub →ₗ[K] (Fin k × Fin c → K) := {
    toFun := fun b p => eJ (Submodule.Quotient.mk ⟨x p.1 * b.val, hmem_J p.1 b.val b.property⟩) p.2
    map_add' := fun b₁ b₂ => funext fun p => by
      have heq : (⟨x p.1 * (b₁ + b₂).val, hmem_J p.1 (b₁ + b₂).val (b₁ + b₂).property⟩ : perp nd.Nsub) =
          ⟨x p.1 * b₁.val, hmem_J p.1 b₁.val b₁.property⟩ +
          ⟨x p.1 * b₂.val, hmem_J p.1 b₂.val b₂.property⟩ := Subtype.ext (mul_add _ _ _)
      show eJ (Submodule.Quotient.mk ⟨x p.1 * (b₁ + b₂).val, hmem_J p.1 (b₁ + b₂).val (b₁ + b₂).property⟩) p.2 =
        eJ (Submodule.Quotient.mk ⟨x p.1 * b₁.val, hmem_J p.1 b₁.val b₁.property⟩) p.2 +
        eJ (Submodule.Quotient.mk ⟨x p.1 * b₂.val, hmem_J p.1 b₂.val b₂.property⟩) p.2
      rw [heq, Submodule.Quotient.mk_add, map_add]; rfl
    map_smul' := fun t b => funext fun p => by
      have heq : (⟨x p.1 * (t • b).val, hmem_J p.1 (t • b).val (t • b).property⟩ : perp nd.Nsub) =
          t • ⟨x p.1 * b.val, hmem_J p.1 b.val b.property⟩ :=
        Subtype.ext (by ext j; simp [mul_left_comm])
      show eJ (Submodule.Quotient.mk ⟨x p.1 * (t • b).val, hmem_J p.1 (t • b).val (t • b).property⟩) p.2 =
        t * eJ (Submodule.Quotient.mk ⟨x p.1 * b.val, hmem_J p.1 b.val b.property⟩) p.2
      rw [heq, Submodule.Quotient.mk_smul, map_smul]; rfl
  }
  let Ψ : nd.Nsub →ₗ[K] (Fin k × Fin c → K) := {
    toFun := fun y p => eJs (Submodule.Quotient.mk ⟨x p.1 * y.val, hmem_Js p.1 y.val y.property⟩) p.2
    map_add' := fun y₁ y₂ => funext fun p => by
      have heq : (⟨x p.1 * (y₁ + y₂).val, hmem_Js p.1 (y₁ + y₂).val (y₁ + y₂).property⟩ : perp nd.BFsub) =
          ⟨x p.1 * y₁.val, hmem_Js p.1 y₁.val y₁.property⟩ +
          ⟨x p.1 * y₂.val, hmem_Js p.1 y₂.val y₂.property⟩ := Subtype.ext (mul_add _ _ _)
      show eJs (Submodule.Quotient.mk ⟨x p.1 * (y₁ + y₂).val, hmem_Js p.1 (y₁ + y₂).val (y₁ + y₂).property⟩) p.2 =
        eJs (Submodule.Quotient.mk ⟨x p.1 * y₁.val, hmem_Js p.1 y₁.val y₁.property⟩) p.2 +
        eJs (Submodule.Quotient.mk ⟨x p.1 * y₂.val, hmem_Js p.1 y₂.val y₂.property⟩) p.2
      rw [heq, Submodule.Quotient.mk_add, map_add]; rfl
    map_smul' := fun t y => funext fun p => by
      have heq : (⟨x p.1 * (t • y).val, hmem_Js p.1 (t • y).val (t • y).property⟩ : perp nd.BFsub) =
          t • ⟨x p.1 * y.val, hmem_Js p.1 y.val y.property⟩ :=
        Subtype.ext (by ext j; simp [mul_left_comm])
      show eJs (Submodule.Quotient.mk ⟨x p.1 * (t • y).val, hmem_Js p.1 (t • y).val (t • y).property⟩) p.2 =
        t * eJs (Submodule.Quotient.mk ⟨x p.1 * y.val, hmem_Js p.1 y.val y.property⟩) p.2
      rw [heq, Submodule.Quotient.mk_smul, map_smul]; rfl
  }
  have hker_Φ : finrank K (LinearMap.ker Φ) = finrank K nd.Zsub := by
    have heq : (LinearMap.ker Φ).map nd.BFsub.subtype = nd.Zsub := by
      ext b; constructor
      · rintro ⟨⟨b, hb⟩, hker, rfl⟩ m hm
        obtain ⟨c₀, cm, rfl⟩ := hM_span m hm
        rw [add_mul, smul_mul_assoc, one_mul, Finset.sum_mul]
        refine nd.BFsub.add_mem (nd.BFsub.smul_mem c₀ hb) (nd.BFsub.sum_mem fun i _ => ?_)
        rw [smul_mul_assoc]
        refine nd.BFsub.smul_mem (cm i) ?_
        have h0 : eJ (Submodule.Quotient.mk ⟨x i * b, hmem_J i b hb⟩) = 0 := funext fun a => by
          have := congrFun hker (i, a)
          exact this
        exact (Submodule.Quotient.mk_eq_zero (nd.BFsub.comap (perp nd.Nsub).subtype)).mp
          (eJ.injective (by rw [map_zero]; exact h0))
      · intro hb
        refine ⟨⟨b, nd.Zsub_le_BFsub hb⟩, funext fun ⟨i, a⟩ => ?_, rfl⟩
        have hmem : x i * b ∈ nd.BFsub := hb (x i) (hx_mem i)
        have : (Submodule.Quotient.mk ⟨x i * b, hmem_J i b (nd.Zsub_le_BFsub hb)⟩ : J) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        simp [Φ, this]
    rw [(Submodule.equivMapOfInjective nd.BFsub.subtype nd.BFsub.subtype_injective _).finrank_eq, heq]
  have hker_Ψ : finrank K (LinearMap.ker Ψ) = finrank K nd.Dsub := by
    have heq : (LinearMap.ker Ψ).map nd.Nsub.subtype = nd.Dsub := by
      ext y; constructor
      · rintro ⟨⟨y, hy⟩, hker, rfl⟩ m hm
        obtain ⟨c₀, cm, rfl⟩ := hM_span m hm
        rw [add_mul, smul_mul_assoc, one_mul, Finset.sum_mul]
        refine nd.Nsub.add_mem (nd.Nsub.smul_mem c₀ hy) (nd.Nsub.sum_mem fun i _ => ?_)
        rw [smul_mul_assoc]
        refine nd.Nsub.smul_mem (cm i) ?_
        have h0 : eJs (Submodule.Quotient.mk ⟨x i * y, hmem_Js i y hy⟩) = 0 := funext fun a => by
          have := congrFun hker (i, a)
          exact this
        exact (Submodule.Quotient.mk_eq_zero (nd.Nsub.comap (perp nd.BFsub).subtype)).mp
          (heJs_inj (by rw [map_zero]; exact h0))
      · intro hy
        refine ⟨⟨y, by simpa using hy 1 nd.one_mem_Msub⟩, funext fun ⟨i, a⟩ => ?_, rfl⟩
        have hmem : x i * y ∈ nd.Nsub := hy (x i) (hx_mem i)
        have : (Submodule.Quotient.mk ⟨x i * y, hmem_Js i y (by simpa using hy 1 nd.one_mem_Msub)⟩ : Js) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        simp [Ψ, this]
    rw [(Submodule.equivMapOfInjective nd.Nsub.subtype nd.Nsub.subtype_injective _).finrank_eq, heq]
  have hrng_Φ : finrank K (LinearMap.range Φ) = f * s - finrank K nd.Zsub := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Φ
    rw [nd.finrank_BFsub hp, hker_Φ] at hnull; omega
  have hrng_Ψ : finrank K (LinearMap.range Ψ) = p * s - finrank K nd.Dsub := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [nd.finrank_Nsub, hker_Ψ] at hnull; omega
  -- Apply `ortho_pair_dim_le` to every pair `i < j` and sum via `sum_pair_proj_ge`!
  let π (i j : Fin k) := LinearMap.funLeft K K (fun q : Fin 2 × Fin c =>
    (if q.1 = 0 then i else j, q.2))
  have hpair_le : ∀ (i j : Fin k), i < j →
      finrank K ((LinearMap.range Φ).map (π i j)) +
      finrank K ((LinearMap.range Ψ).map (π i j)) ≤ 2 * c := by
    intro i j _
    refine ortho_pair_dim_le _ _ ?_
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin c, (π i j (Φ b)) (0, a) * (π i j (Ψ y)) (1, a) =
        (x i * b.val) ⬝ᵥ (x j * y.val) :=
      hpair_dot
        ⟨x i * b.val, fun y' hy' => nd.ortho_prod_M_BF_N _ (mul_mem_prodSub (hx_mem i) b.property) y' hy'⟩
        ⟨x j * y.val, fun b' hb' => by
          have hdot : (x j * y.val) ⬝ᵥ b' = (x j * b') ⬝ᵥ y.val := by
            simp only [dotProduct, Pi.mul_apply]; congr 1; ext t; ring
          rw [hdot]; exact nd.ortho_prod_M_BF_N _ (mul_mem_prodSub (hx_mem j) hb') y.val y.property⟩
    have h2 : ∑ a : Fin c, (π i j (Φ b)) (1, a) * (π i j (Ψ y)) (0, a) =
        (x j * b.val) ⬝ᵥ (x i * y.val) :=
      hpair_dot
        ⟨x j * b.val, fun y' hy' => nd.ortho_prod_M_BF_N _ (mul_mem_prodSub (hx_mem j) b.property) y' hy'⟩
        ⟨x i * y.val, fun b' hb' => by
          have hdot : (x i * y.val) ⬝ᵥ b' = (x i * b') ⬝ᵥ y.val := by
            simp only [dotProduct, Pi.mul_apply]; congr 1; ext t; ring
          rw [hdot]; exact nd.ortho_prod_M_BF_N _ (mul_mem_prodSub (hx_mem i) hb') y.val y.property⟩
    rw [h1, h2]
    have hcomm : (x i * b.val) ⬝ᵥ (x j * y.val) = (x j * b.val) ⬝ᵥ (x i * y.val) := by
      simp only [dotProduct, Pi.mul_apply]; congr 1; ext t; ring
    rw [hcomm, sub_self]
  have hsum1 := sum_pair_proj_ge (LinearMap.range Φ)
  have hsum2 := sum_pair_proj_ge (LinearMap.range Ψ)
  have hsum_le :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
        finrank K ((LinearMap.range Φ).map (π i j))) +
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
        finrank K ((LinearMap.range Ψ).map (π i j))) ≤
      k * (k - 1) * c := by
    rw [← Finset.sum_add_distrib]
    have hstep : ∑ i : Fin k, (∑ j ∈ Finset.univ.filter (i < ·),
        finrank K ((LinearMap.range Φ).map (π i j)) +
        ∑ j ∈ Finset.univ.filter (i < ·),
        finrank K ((LinearMap.range Ψ).map (π i j))) ≤
      ∑ i : Fin k, ∑ _j ∈ Finset.univ.filter (i < ·), (2 * c) :=
      Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j hj => hpair_le i j (Finset.mem_filter.mp hj).2
    refine hstep.trans (le_of_eq ?_)
    have hcnt : 2 * ∑ i : Fin k, (Finset.univ.filter (i < ·)).card = k * (k - 1) := by
      have : ∀ i : Fin k, (Finset.univ.filter (i < ·)).card = k - 1 - i.val := by
        intro i
        have heq : (Finset.univ.filter (i < ·)).image Fin.val =
            Finset.Ioo i.val k := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ioo]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ioo]
        omega
      simp_rw [this]
      clear this hstep hsum1 hsum2 hpair_le
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
        have : ∑ i : Fin m, (m - (i.val + 1)) = ∑ i : Fin m, (m - 1 - i.val) :=
          Finset.sum_congr rfl fun i _ => by omega
        rw [this]
        cases m with
        | zero => simp
        | succ m' =>
          have hih : 2 * ∑ i : Fin (m' + 1), (m' - i.val) = (m' + 1) * m' := by
            simpa using ih
          have hsum_eq : 2 * ∑ i : Fin (m' + 1), (m' + 1 - 1 - i.val) = (m' + 1) * m' := by
            simpa using hih
          have hrhs_eq : (m' + 1 + 1) * (m' + 1 + 1 - 1) = 2 * (m' + 1) + (m' + 1) * m' := by
            change (m' + 2) * (m' + 1) = 2 * (m' + 1) + (m' + 1) * m'; ring
          rw [mul_add, hsum_eq, ← hrhs_eq]; rfl
    have hsimp : ∑ i : Fin k, ∑ _j ∈ Finset.univ.filter (i < ·), (2 * c) =
        (2 * ∑ i : Fin k, (Finset.univ.filter (i < ·)).card) * c := by
      simp_rw [Finset.sum_const, smul_eq_mul]
      rw [← Finset.sum_mul]; ring
    rw [hsimp, hcnt]
  have hcomb : (k - 1) * (f * s - finrank K nd.Zsub + (p * s - finrank K nd.Dsub)) ≤
      k * (k - 1) * c := by
    rw [mul_add, ← hrng_Φ, ← hrng_Ψ]
    exact (Nat.add_le_add hsum1 hsum2).trans hsum_le
  have hk1_pos : 0 < k - 1 := by omega
  have hcancel : (f * s - finrank K nd.Zsub) + (p * s - finrank K nd.Dsub) ≤ k * c :=
    Nat.le_of_mul_le_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using hcomb) hk1_pos
  have hz_le : finrank K nd.Zsub ≤ f * s :=
    (Submodule.finrank_mono nd.Zsub_le_BFsub).trans (nd.finrank_BFsub hp).le
  have hd_le : finrank K nd.Dsub ≤ p * s :=
    (Submodule.finrank_mono (nd.Dsub_le_Esub.trans nd.Esub_le_Nsub)).trans nd.finrank_Nsub.le
  have hnb_le_r : p * s + f * s ≤ r := by
    have h1 := finrank_add_finrank_perp nd.Nsub
    rw [nd.finrank_Nsub, Fintype.card_fin] at h1
    have h2 : f * s ≤ finrank K (perp nd.Nsub) := by
      rw [← nd.finrank_BFsub hp]; exact Submodule.finrank_mono hBF_le_perpN
    omega
  have hk_mul : k * c + k * (p * s + f * s) = k * r := by
    rw [← mul_add]; congr 1; omega
  have hp_mul : (p * s + f * s) + k * (p * s + f * s) = p * (p * s + f * s) := by
    have : p = k + 1 := by omega
    rw [this]; ring
  have hk_r : k * r = (p - 1) * r := rfl
  omega

/-! ## Reciprocity, `T`, `L`, `eq:phys`, `eq:phys2` -/

/-- `C_y(v) ∈ Mat_{s×p}(K)` uniquely defined by `γ(C_y(v)) = m(v) * y` for `y ∈ D`. -/
noncomputable def Cy (y : nd.Dsub) : (Fin p → K) →ₗ[K] Matrix (Fin s) (Fin p) K := {
  toFun := fun v => Classical.choose (y.property (nd.mVec v) ⟨v, rfl⟩)
  map_add' := fun v₁ v₂ => nd.gammaMap_injective (calc
    nd.gammaMap (Classical.choose (y.property (nd.mVec (v₁ + v₂)) ⟨v₁ + v₂, rfl⟩))
      = nd.mVec (v₁ + v₂) * y.val := Classical.choose_spec (y.property (nd.mVec (v₁ + v₂)) ⟨v₁ + v₂, rfl⟩)
    _ = nd.mVec v₁ * y.val + nd.mVec v₂ * y.val := by rw [map_add, add_mul]
    _ = nd.gammaMap (Classical.choose (y.property (nd.mVec v₁) ⟨v₁, rfl⟩)) +
        nd.gammaMap (Classical.choose (y.property (nd.mVec v₂) ⟨v₂, rfl⟩)) := by
          rw [Classical.choose_spec (y.property (nd.mVec v₁) ⟨v₁, rfl⟩),
              Classical.choose_spec (y.property (nd.mVec v₂) ⟨v₂, rfl⟩)]
    _ = nd.gammaMap (Classical.choose (y.property (nd.mVec v₁) ⟨v₁, rfl⟩) +
        Classical.choose (y.property (nd.mVec v₂) ⟨v₂, rfl⟩)) := (map_add _ _ _).symm)
  map_smul' := fun t v => nd.gammaMap_injective (calc
    nd.gammaMap (Classical.choose (y.property (nd.mVec (t • v)) ⟨t • v, rfl⟩))
      = nd.mVec (t • v) * y.val := Classical.choose_spec (y.property (nd.mVec (t • v)) ⟨t • v, rfl⟩)
    _ = t • (nd.mVec v * y.val) := by rw [map_smul, smul_mul_assoc]
    _ = t • nd.gammaMap (Classical.choose (y.property (nd.mVec v) ⟨v, rfl⟩)) := by
          rw [Classical.choose_spec (y.property (nd.mVec v) ⟨v, rfl⟩)]
    _ = nd.gammaMap (t • Classical.choose (y.property (nd.mVec v) ⟨v, rfl⟩)) := (map_smul _ _ _).symm)
}

theorem gammaMap_Cy (y : nd.Dsub) (v : Fin p → K) :
    nd.gammaMap (nd.Cy y v) = nd.mVec v * y.val :=
  Classical.choose_spec (y.property (nd.mVec v) ⟨v, rfl⟩)

/-- `B_t(v) ∈ Mat_{f×s}(K)` uniquely defined by `β_F(B_t(v)) = m(v) * t` for `t ∈ Z`. -/
noncomputable def Bt (hp : 0 < p) (z : nd.Zsub) : (Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K := {
  toFun := fun v => Classical.choose (z.property (nd.mVec v) ⟨v, rfl⟩)
  map_add' := fun v₁ v₂ => nd.betaFMap_injective hp (calc
    nd.betaFMap (Classical.choose (z.property (nd.mVec (v₁ + v₂)) ⟨v₁ + v₂, rfl⟩))
      = nd.mVec (v₁ + v₂) * z.val := Classical.choose_spec (z.property (nd.mVec (v₁ + v₂)) ⟨v₁ + v₂, rfl⟩)
    _ = nd.mVec v₁ * z.val + nd.mVec v₂ * z.val := by rw [map_add, add_mul]
    _ = nd.betaFMap (Classical.choose (z.property (nd.mVec v₁) ⟨v₁, rfl⟩)) +
        nd.betaFMap (Classical.choose (z.property (nd.mVec v₂) ⟨v₂, rfl⟩)) := by
          rw [Classical.choose_spec (z.property (nd.mVec v₁) ⟨v₁, rfl⟩),
              Classical.choose_spec (z.property (nd.mVec v₂) ⟨v₂, rfl⟩)]
    _ = nd.betaFMap (Classical.choose (z.property (nd.mVec v₁) ⟨v₁, rfl⟩) +
        Classical.choose (z.property (nd.mVec v₂) ⟨v₂, rfl⟩)) := (map_add _ _ _).symm)
  map_smul' := fun t v => nd.betaFMap_injective hp (calc
    nd.betaFMap (Classical.choose (z.property (nd.mVec (t • v)) ⟨t • v, rfl⟩))
      = nd.mVec (t • v) * z.val := Classical.choose_spec (z.property (nd.mVec (t • v)) ⟨t • v, rfl⟩)
    _ = t • (nd.mVec v * z.val) := by rw [map_smul, smul_mul_assoc]
    _ = t • nd.betaFMap (Classical.choose (z.property (nd.mVec v) ⟨v, rfl⟩)) := by
          rw [Classical.choose_spec (z.property (nd.mVec v) ⟨v, rfl⟩)]
    _ = nd.betaFMap (t • Classical.choose (z.property (nd.mVec v) ⟨v, rfl⟩)) := (map_smul _ _ _).symm)
}

theorem betaFMap_Bt (hp : 0 < p) (z : nd.Zsub) (v : Fin p → K) :
    nd.betaFMap (nd.Bt hp z v) = nd.mVec v * z.val :=
  Classical.choose_spec (z.property (nd.mVec v) ⟨v, rfl⟩)

/-- First reciprocity identity: `u ᵥ* (C_y(v))ᵀ = v ᵥ* (C_y(u))ᵀ`, i.e.,
`C_y(v) *ᵥ u = C_y(u) *ᵥ v` in `K^s`! -/
theorem Cy_recip (y : nd.Dsub) (u v : Fin p → K) :
    nd.Cy y v *ᵥ u = nd.Cy y u *ᵥ v := by
  ext a
  have hval : ∀ (w x : Fin p → K),
      (nd.Cy y w *ᵥ x) a =
      ∑ i : Fin r, nd.mVec x i * nd.mVec w i * y.val i * nd.alg.V i a 0 := by
    intro w x
    let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k j => x k * etaVec nd.t j
    let B : Matrix (Fin (f + 1)) (Fin s) K := unitMatrix 0 a
    have hl : (nd.Cy y w * (A * B)).trace = (nd.Cy y w *ᵥ x) a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, B, unitMatrix, Matrix.of_apply,
        etaVec, mul_ite, mul_one, mul_zero, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro k _
        simp [ha']
      · simp
    rw [← hl, nd.alg.correct A B (nd.Cy y w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htrU : (nd.alg.U i * A).trace = nd.mVec x i := (nd.mVec_eq_trace x i).symm
    have htrV : (nd.alg.V i * B).trace = nd.alg.V i a 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, B, unitMatrix, Matrix.of_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single 0]; simp; (intro j _ hj; simp [hj]); simp
      · intro x' _ hx'; apply Finset.sum_eq_zero; intro j _; simp [hx']
      · simp
    have htrW : (nd.alg.W i * nd.Cy y w).trace = nd.mVec w i * y.val i := by
      have := congrFun (nd.gammaMap_Cy y w) i; exact this
    rw [htrU, htrV, htrW]; ring
  rw [hval v u, hval u v]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Second reciprocity identity: `B_t(v) *ᵥ (C_y(u) *ᵥ w) = B_t(u) *ᵥ (C_y(v) *ᵥ w)` in `K^f`! -/
theorem Cy_Bt_recip (hp : 0 < p) (y : nd.Dsub) (z : nd.Zsub) (u v w : Fin p → K) :
    nd.Bt hp z v *ᵥ (nd.Cy y u *ᵥ w) = nd.Bt hp z u *ᵥ (nd.Cy y v *ᵥ w) := by
  ext c
  let θ : Fin (f + 1) → K := Pi.single c.succ 1
  have htr : ∀ (u' v' : Fin p → K),
      (nd.Bt hp z v' *ᵥ (nd.Cy y u' *ᵥ w)) c =
      ∑ i : Fin r, (nd.alg.U i * Matrix.of fun k j => w k * θ j).trace *
        nd.mVec v' i * z.val i * nd.mVec u' i * y.val i := by
    intro u' v'
    let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k j => w k * θ j
    let B : Matrix (Fin (f + 1)) (Fin s) K := Fmat nd.t * nd.Bt hp z v'
    have hl : (nd.Cy y u' * (A * B)).trace = (nd.Bt hp z v' *ᵥ (nd.Cy y u' *ᵥ w)) c := by
      have hθF : θ ᵥ* Fmat nd.t = Pi.single c 1 := by
        ext c'
        simp [Matrix.vecMul, dotProduct, θ, Fmat, Pi.single_apply, eq_comm]
      have hAB : ∀ k a, (A * B) k a = w k * nd.Bt hp z v' c a := by
        intro k a
        simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
        calc ∑ j, w k * θ j * ∑ r', Fmat nd.t j r' * nd.Bt hp z v' r' a
            = w k * ∑ r', (∑ j, θ j * Fmat nd.t j r') * nd.Bt hp z v' r' a := by
              calc ∑ j, w k * θ j * ∑ r', Fmat nd.t j r' * nd.Bt hp z v' r' a
                  = ∑ j, ∑ r', w k * θ j * (Fmat nd.t j r' * nd.Bt hp z v' r' a) :=
                    Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
                _ = ∑ r', ∑ j, w k * θ j * (Fmat nd.t j r' * nd.Bt hp z v' r' a) := Finset.sum_comm
                _ = ∑ r', w k * ((∑ j, θ j * Fmat nd.t j r') * nd.Bt hp z v' r' a) :=
                    Finset.sum_congr rfl fun r' _ => by
                      rw [Finset.sum_mul, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun j _ => by ring
                _ = w k * ∑ r', (∑ j, θ j * Fmat nd.t j r') * nd.Bt hp z v' r' a :=
                    (Finset.mul_sum _ _ _).symm
          _ = w k * ∑ r', (θ ᵥ* Fmat nd.t) r' * nd.Bt hp z v' r' a := rfl
          _ = w k * nd.Bt hp z v' c a := by
              rw [hθF]; simp [Pi.single_apply]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hAB, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [← hl, nd.alg.correct A B (nd.Cy y u')]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htrV : (nd.alg.V i * B).trace = nd.mVec v' i * z.val i := by
      have := congrFun (nd.betaFMap_Bt hp z v') i; exact this
    have htrW : (nd.alg.W i * nd.Cy y u').trace = nd.mVec u' i * y.val i :=
      congrFun (nd.gammaMap_Cy y u') i
    rw [htrV, htrW]; ring
  rw [htr u v, htr v u]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The symmetrizer space `T ⊆ Hom(K^p, K^s)` spanned by `v ↦ C_y(v) *ᵥ w`. -/
noncomputable def Tsub : Submodule K ((Fin p → K) →ₗ[K] (Fin s → K)) :=
  Submodule.span K {f | ∃ (y : nd.Dsub) (w : Fin p → K),
    f = { toFun := fun v => nd.Cy y v *ᵥ w
          map_add' := fun v₁ v₂ => by rw [map_add, Matrix.add_mulVec]
          map_smul' := fun c v => by rw [map_smul, Matrix.smul_mulVec]; rfl }}

/-- Every `C ∈ T` is a joint symmetrizer: `B_t(v) *ᵥ C(u) = B_t(u) *ᵥ C(v)`. -/
theorem Tsub_joint_sym (hp : 0 < p) {C : (Fin p → K) →ₗ[K] (Fin s → K)} (hC : C ∈ nd.Tsub)
    (z : nd.Zsub) (u v : Fin p → K) :
    nd.Bt hp z v *ᵥ C u = nd.Bt hp z u *ᵥ C v := by
  refine Submodule.span_induction (p := fun C _ => nd.Bt hp z v *ᵥ C u = nd.Bt hp z u *ᵥ C v)
    ?_ (by simp)
    (fun a b _ _ ha hb => by simp [Matrix.mulVec_add, ha, hb])
    (fun c a _ ha => by simp [Matrix.mulVec_smul, ha]) hC
  rintro _ ⟨y, w, rfl⟩
  exact nd.Cy_Bt_recip hp y z u v w

/-- Since `H = P`, `finrank T = finrank E`! -/
theorem finrank_Tsub_eq_Esub : finrank K nd.Tsub = finrank K nd.Esub := by
  -- Map `C_mat ∈ gammaMap⁻¹(E)` to `v ↦ C_mat *ᵥ v`!
  let toT : nd.Esub →ₗ[K] ((Fin p → K) →ₗ[K] (Fin s → K)) := {
    toFun := fun e => (Classical.choose (show ∃ C, nd.gammaMap C = e.val from
      nd.Esub_le_Nsub e.property)).mulVecLin
    map_add' := fun e₁ e₂ => by
      have h0 := Classical.choose_spec (nd.Esub_le_Nsub (e₁ + e₂).property)
      have h1 := Classical.choose_spec (nd.Esub_le_Nsub e₁.property)
      have h2 := Classical.choose_spec (nd.Esub_le_Nsub e₂.property)
      have heq : Classical.choose (nd.Esub_le_Nsub (e₁ + e₂).property) =
          Classical.choose (nd.Esub_le_Nsub e₁.property) +
          Classical.choose (nd.Esub_le_Nsub e₂.property) := nd.gammaMap_injective (by
        rw [map_add, h0, h1, h2]; rfl)
      rw [heq, Matrix.mulVecLin_add]
    map_smul' := fun c e => by
      have h0 := Classical.choose_spec (nd.Esub_le_Nsub (c • e).property)
      have h1 := Classical.choose_spec (nd.Esub_le_Nsub e.property)
      have heq : Classical.choose (nd.Esub_le_Nsub (c • e).property) =
          c • Classical.choose (nd.Esub_le_Nsub e.property) := nd.gammaMap_injective (by
        rw [map_smul, h0, h1]; rfl)
      rw [heq]; ext v i; simp
  }
  have hinj : Function.Injective toT := by
    intro e₁ e₂ h
    apply Subtype.ext
    have hM : Classical.choose (nd.Esub_le_Nsub e₁.property) =
        Classical.choose (nd.Esub_le_Nsub e₂.property) := by
      ext a k
      have := congrFun (LinearMap.congr_fun h (Pi.single k 1)) a
      simpa [toT, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    rw [← Classical.choose_spec (nd.Esub_le_Nsub e₁.property),
        ← Classical.choose_spec (nd.Esub_le_Nsub e₂.property), hM]
  have hrange : LinearMap.range toT = nd.Tsub := by
    apply le_antisymm
    · rintro _ ⟨⟨e, he⟩, rfl⟩
      refine Submodule.span_induction (p := fun e he => toT ⟨e, he⟩ ∈ nd.Tsub) ?_
        (by
          have : toT 0 = 0 := map_zero toT
          simpa using this ▸ nd.Tsub.zero_mem)
        (fun a b ha hb iha ihb => by
          have : toT ⟨a + b, nd.Esub.add_mem ha hb⟩ = toT ⟨a, ha⟩ + toT ⟨b, hb⟩ :=
            map_add toT ⟨a, ha⟩ ⟨b, hb⟩
          rw [this]; exact nd.Tsub.add_mem iha ihb)
        (fun c a ha iha => by
          have : toT ⟨c • a, nd.Esub.smul_mem c ha⟩ = c • toT ⟨a, ha⟩ :=
            map_smul toT c ⟨a, ha⟩
          rw [this]; exact nd.Tsub.smul_mem c iha) he
      rintro _ ⟨_, ⟨w, rfl⟩, y, hy, rfl⟩
      have hM : Classical.choose (nd.Esub_le_Nsub (mul_mem_prodSub ⟨w, rfl⟩ hy)) =
          nd.Cy ⟨y, hy⟩ w := nd.gammaMap_injective
        ((Classical.choose_spec (nd.Esub_le_Nsub (mul_mem_prodSub ⟨w, rfl⟩ hy))).trans
          (nd.gammaMap_Cy ⟨y, hy⟩ w).symm)
      refine Submodule.subset_span ⟨⟨y, hy⟩, w, LinearMap.ext fun v => funext fun a => ?_⟩
      have := congrFun (nd.Cy_recip ⟨y, hy⟩ w v) a
      simpa [toT, hM] using this.symm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, w, rfl⟩
      refine ⟨⟨nd.mVec w * y.val, mul_mem_prodSub ⟨w, rfl⟩ y.property⟩, ?_⟩
      have hM : Classical.choose (nd.Esub_le_Nsub (mul_mem_prodSub ⟨w, rfl⟩ y.property)) =
          nd.Cy y w := nd.gammaMap_injective
        ((Classical.choose_spec (nd.Esub_le_Nsub (mul_mem_prodSub ⟨w, rfl⟩ y.property))).trans
          (nd.gammaMap_Cy y w).symm)
      refine LinearMap.ext fun v => funext fun a => ?_
      have := congrFun (nd.Cy_recip y w v) a
      simpa [toT, hM] using this.symm
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

/-- The dual test space `L ⊆ Hom(K^p, K^s)` spanned by `v ↦ B_t(v)ᵀ *ᵥ θ` (`t ∈ Z, θ ∈ K^f`). -/
noncomputable def Lsub (hp : 0 < p) : Submodule K ((Fin p → K) →ₗ[K] (Fin s → K)) :=
  Submodule.span K {g | ∃ (z : nd.Zsub) (θ : Fin f → K),
    g = { toFun := fun v => (nd.Bt hp z v)ᵀ *ᵥ θ
          map_add' := fun v₁ v₂ => by rw [map_add, Matrix.transpose_add, Matrix.add_mulVec]
          map_smul' := fun c v => by rw [map_smul, Matrix.transpose_smul, Matrix.smul_mulVec]; rfl }}

/-- `z ≤ f * dim L(u)` for every `u ≠ 0`. -/
theorem finrank_Zsub_le_mul_Lu (hp : 0 < p) (u : Fin p → K) (hu : u ≠ 0) :
    finrank K nd.Zsub ≤ f * finrank K ((nd.Lsub hp).map (LinearMap.applyₗ u)) := by
  let Lu := (nd.Lsub hp).map (LinearMap.applyₗ u)
  let φ : nd.Zsub →ₗ[K] (Fin f → Lu) := {
    toFun := fun z c => ⟨(nd.Bt hp z u)ᵀ *ᵥ Pi.single c 1,
      ⟨_, Submodule.subset_span ⟨z, Pi.single c 1, rfl⟩, rfl⟩⟩
    map_add' := fun z₁ z₂ => funext fun c => Subtype.ext (by
      have hB : nd.Bt hp (z₁ + z₂) u = nd.Bt hp z₁ u + nd.Bt hp z₂ u :=
        nd.betaFMap_injective hp (by
          rw [map_add, nd.betaFMap_Bt, nd.betaFMap_Bt, nd.betaFMap_Bt]; exact mul_add _ _ _)
      show (nd.Bt hp (z₁ + z₂) u)ᵀ *ᵥ Pi.single c 1 =
        (nd.Bt hp z₁ u)ᵀ *ᵥ Pi.single c 1 + (nd.Bt hp z₂ u)ᵀ *ᵥ Pi.single c 1
      rw [hB, Matrix.transpose_add, Matrix.add_mulVec])
    map_smul' := fun t z => funext fun c => Subtype.ext (by
      have hB : nd.Bt hp (t • z) u = t • nd.Bt hp z u :=
        nd.betaFMap_injective hp (by
          rw [map_smul, nd.betaFMap_Bt, nd.betaFMap_Bt]; ext i; simp [mul_left_comm])
      show (nd.Bt hp (t • z) u)ᵀ *ᵥ Pi.single c 1 = t • ((nd.Bt hp z u)ᵀ *ᵥ Pi.single c 1)
      rw [hB, Matrix.transpose_smul, Matrix.smul_mulVec])
  }
  by_cases hs : s = 0
  · subst hs
    have hz0 : finrank K nd.Zsub = 0 := by
      have := (Submodule.finrank_mono nd.Zsub_le_BFsub).trans (nd.finrank_BFsub hp).le
      omega
    omega
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
  have hinj : Function.Injective φ := by
    intro z₁ z₂ h
    apply Subtype.ext
    have hB : nd.Bt hp z₁ u = nd.Bt hp z₂ u := by
      ext c a
      have := congrArg Subtype.val (congrFun h c)
      have ha := congrFun this a
      simpa [φ, Matrix.mulVec, dotProduct, Pi.single_apply] using ha
    have hmul : nd.mVec u * (z₁.val - z₂.val) = 0 := by
      rw [mul_sub, ← nd.betaFMap_Bt hp z₁ u, ← nd.betaFMap_Bt hp z₂ u, hB, sub_self]
    have hne : nd.mVec u ≠ 0 := fun h0 => hu (nd.mVec_injective hs_pos (by simpa using h0))
    exact sub_eq_zero.mp ((nd.no_zp_M_Z hp _ ⟨u, rfl⟩ _ (nd.Zsub.sub_mem z₁.property z₂.property) hmul).resolve_left hne)
  calc finrank K nd.Zsub
      ≤ finrank K (Fin f → Lu) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = f * finrank K Lu := by
        rw [Module.finrank_pi_fintype]; simp [Finset.sum_const]

/-- **`eq:phys` (Peng–Wu)**: `f * (finrank T + s - finrank (T u)) ≤ r - p * s` for `u ≠ 0`. -/
theorem phys_bound (hp : 0 < p) (hs : 0 < s) (u : Fin p → K) (hu : u ≠ 0) :
    f * (finrank K nd.Tsub + s - finrank K (nd.Tsub.map (LinearMap.applyₗ u))) ≤ r - p * s := by
  -- Work inside `Hom(K^p, Mat_{f×s}(K))` using `Y = span {m_i ⊗ (V_i * Fmat t)}`!
  let Y : Submodule K ((Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K) :=
    Submodule.span K (Set.range fun i : Fin r => {
      toFun := fun v => nd.mVec v i • (nd.alg.V i * Fmat nd.t)ᵀ
      map_add' := fun v₁ v₂ => by simp [map_add, add_smul]
      map_smul' := fun c v => by simp [map_smul, mul_smul]
    })
  -- `finrank Y = finrank (prodSub M BF) ≤ r - p * s`
  have hY_le : finrank K Y ≤ r - p * s := by
    let α : (Fin r → K) →ₗ[K] ((Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K) := {
      toFun := fun x => {
        toFun := fun v => ∑ i : Fin r, (nd.mVec v i * x i) • (nd.alg.V i * Fmat nd.t)ᵀ
        map_add' := fun v₁ v₂ => by simp [map_add, add_mul, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp [map_smul, mul_assoc, mul_smul, Finset.smul_sum]
      }
      map_add' := fun x₁ x₂ => by ext v c a; simp [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => LinearMap.ext fun v => Matrix.ext fun c' a => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    }
    -- Wait: `Y` is the image of `(prodSub M BF)^*` under `ev`! Better: map `prodSub M BF`? No,
    -- `Y` is spanned by the `r` coordinate functionals `g_i(v, B') = m_i(v) * β_F(B')_i`!
    let ev : Matrix (Fin f) (Fin s) K →ₗ[K] ((Fin p → K) →ₗ[K] (Fin r → K)) := {
      toFun := fun B' => {
        toFun := fun v => nd.mVec v * nd.betaFMap B'
        map_add' := fun v₁ v₂ => by rw [map_add, add_mul]
        map_smul' := fun c v => by rw [map_smul, smul_mul_assoc]; rfl
      }
      map_add' := fun B₁ B₂ => by ext v i; simp [mul_add]
      map_smul' := fun c B' => by ext v i; simp [mul_left_comm]
    }
    let P_MBF := prodSub nd.Msub nd.BFsub
    have hMBF_dim : finrank K P_MBF ≤ r - p * s := by
      have h1 := finrank_add_finrank_perp nd.Nsub
      rw [nd.finrank_Nsub, Fintype.card_fin] at h1
      have h2 : P_MBF ≤ perp nd.Nsub := fun x hx y hy => nd.ortho_prod_M_BF_N x hx y hy
      have := Submodule.finrank_mono h2; omega
    let Φ_MBF : (Fin p → K) →ₗ[K] (Matrix (Fin f) (Fin s) K →ₗ[K] P_MBF) := {
      toFun := fun v => {
        toFun := fun B' => ⟨nd.mVec v * nd.betaFMap B', mul_mem_prodSub ⟨v, rfl⟩ ⟨B', rfl⟩⟩
        map_add' := fun B₁ B₂ => Subtype.ext (by simp [mul_add])
        map_smul' := fun c B' => Subtype.ext (funext fun i => by
          change nd.mVec v i * nd.betaFMap (c • B') i = c * (nd.mVec v i * nd.betaFMap B' i)
          rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
      }
      map_add' := fun v₁ v₂ => by ext B' i; simp [add_mul]
      map_smul' := fun c v => by ext B' i; simp
    }
    let dualMap : (P_MBF →ₗ[K] K) →ₗ[K] ((Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K) := {
      toFun := fun ψ => {
        toFun := fun v => (reprMatrix (ψ.comp (Φ_MBF v)))ᵀ
        map_add' := fun v₁ v₂ => by ext c a; simp [reprMatrix]
        map_smul' := fun t v => by ext c a; simp [reprMatrix]
      }
      map_add' := fun ψ₁ ψ₂ => by ext v c a; simp [reprMatrix]
      map_smul' := fun t ψ => by ext v c a; simp [reprMatrix]
    }
    have hdual_inj : Function.Injective dualMap := by
      intro ψ₁ ψ₂ h
      apply LinearMap.ext; rintro ⟨x, hx⟩
      have hzero : ∀ x (hx : x ∈ P_MBF), (ψ₁ - ψ₂) ⟨x, hx⟩ = 0 := by
        intro x hx
        refine Submodule.span_induction (p := fun x hx => (ψ₁ - ψ₂) ⟨x, hx⟩ = 0) ?_
          (map_zero _)
          (fun a b ha hb iha ihb => by
            show (ψ₁ - ψ₂) (⟨a, ha⟩ + ⟨b, hb⟩) = 0
            rw [map_add, iha, ihb, add_zero])
          (fun c a ha iha => by
            show (ψ₁ - ψ₂) (c • ⟨a, ha⟩) = 0
            rw [map_smul, iha, smul_zero]) hx
        rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨B', rfl⟩, rfl⟩
        have hM : reprMatrix ((ψ₁ - ψ₂).comp (Φ_MBF v)) = 0 := by
          ext a c
          have hv := congrFun (congrFun (LinearMap.congr_fun h v) c) a
          simp only [dualMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply,
            reprMatrix, Matrix.of_apply] at hv
          simp only [reprMatrix, Matrix.of_apply, LinearMap.comp_apply, LinearMap.sub_apply,
            Matrix.zero_apply]
          exact sub_eq_zero.mpr hv
        have ht := trace_reprMatrix_mul ((ψ₁ - ψ₂).comp (Φ_MBF v)) B'
        rw [hM, Matrix.zero_mul, Matrix.trace_zero] at ht
        exact ht.symm
      exact sub_eq_zero.mp (hzero x hx)
    have hY_sub : Y ≤ LinearMap.range dualMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨(LinearMap.proj i).comp P_MBF.subtype, ?_⟩
      ext v c a
      simp only [dualMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, reprMatrix,
        Matrix.of_apply, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
        Φ_MBF, Pi.mul_apply, betaFMap_apply]
      have ht : ((nd.alg.V i * Fmat nd.t) * unitMatrix c a).trace = (nd.alg.V i * Fmat nd.t) a c := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single c]; simp; (intro j _ hj; simp [hj]); simp
        · intro x _ hx; apply Finset.sum_eq_zero; intro j _; simp [hx]
        · simp
      rw [ht]; simp [Matrix.smul_apply, LinearMap.single_apply, smul_eq_mul]
      left
      rw [← Matrix.transpose_mul]; rfl
    calc finrank K Y
        ≤ finrank K (LinearMap.range dualMap) := Submodule.finrank_mono hY_sub
      _ = finrank K (P_MBF →ₗ[K] K) := LinearMap.finrank_range_of_inj hdual_inj
      _ = finrank K P_MBF := Module.finrank_linearMap_self K K P_MBF
      _ ≤ r - p * s := hMBF_dim
  -- `Y` contains `F^* ⊗ T`: for `θ ∈ K^f`, `C ∈ T`, the map `v ↦ θ ⊗ C(v)` lies in `Y`!
  let embFT : (Fin f → K) →ₗ[K] (((Fin p → K) →ₗ[K] (Fin s → K)) →ₗ[K]
      ((Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K)) := {
    toFun := fun θ => {
      toFun := fun C => {
        toFun := fun v => Matrix.of fun c a => θ c * C v a
        map_add' := fun v₁ v₂ => by ext c a; simp [map_add, mul_add]
        map_smul' := fun t v => by ext c a; simp [map_smul, mul_left_comm]
      }
      map_add' := fun C₁ C₂ => by ext v c a; simp [mul_add]
      map_smul' := fun t C => by ext v c a; simp [mul_left_comm]
    }
    map_add' := fun θ₁ θ₂ => by ext C v c a; simp [add_mul]
    map_smul' := fun t θ => by ext C v c a; simp [mul_assoc]
  }
  let FT : Submodule K ((Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K) :=
    Submodule.span K {g | ∃ (θ : Fin f → K) (C : (Fin p → K) →ₗ[K] (Fin s → K)), C ∈ nd.Tsub ∧ g = embFT θ C}
  have hFT_le_Y : FT ≤ Y := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨θ, C, hC, rfl⟩
    refine Submodule.span_induction (p := fun C _ => embFT θ C ∈ Y) ?_
      (by simp [map_zero])
      (fun a b _ _ ha hb => by rw [map_add]; exact Y.add_mem ha hb)
      (fun t a _ ha => by rw [map_smul]; exact Y.smul_mem t ha) hC
    rintro _ ⟨y, w, rfl⟩
    -- Express `embFT θ (v ↦ C_y(v) *ᵥ w)` as `∑ i, (y_i * tr(U_i * (w ⊗ θ'))) • (m_i ⊗ (V_i * Fmat t)ᵀ)`!
    let θ' : Fin (f + 1) → K := Fin.cons 0 θ
    let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k j => w k * θ' j
    have heq : embFT θ { toFun := fun v => nd.Cy y v *ᵥ w, map_add' := fun _ _ => by rw [map_add, Matrix.add_mulVec], map_smul' := fun c v => by rw [map_smul, Matrix.smul_mulVec]; rfl } =
        ∑ i : Fin r, (y.val i * (nd.alg.U i * A).trace) • {
          toFun := fun v => nd.mVec v i • (nd.alg.V i * Fmat nd.t)ᵀ
          map_add' := fun v₁ v₂ => by simp [map_add, add_smul]
          map_smul' := fun c v => by simp [map_smul, mul_smul]
        } := by
      refine LinearMap.ext fun v => Matrix.ext fun c a => ?_
      have hθF : θ' ᵥ* Fmat nd.t = θ := by
        ext c'; simp [Matrix.vecMul, dotProduct, θ', Fmat, Fin.sum_univ_succ]
      have hLHS : ∑ i : Fin r, (nd.alg.U i * A).trace *
          ((nd.alg.V i * Fmat nd.t) a c) * (nd.mVec v i * y.val i) =
          θ c * (nd.Cy y v *ᵥ w) a := by
        let B : Matrix (Fin (f + 1)) (Fin s) K := Fmat nd.t * unitMatrix c a
        have htrB : ∀ i, (nd.alg.V i * B).trace = (nd.alg.V i * Fmat nd.t) a c := fun i => by
          rw [← Matrix.mul_assoc]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMatrix, Matrix.of_apply,
            mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single c]; simp; (intro j _ hj; simp [hj]); simp
          · intro x _ hx; apply Finset.sum_eq_zero; intro j _; simp [hx]
          · simp
        have htrC : ∀ i, (nd.alg.W i * nd.Cy y v).trace = nd.mVec v i * y.val i :=
          fun i => congrFun (nd.gammaMap_Cy y v) i
        have hcorr := nd.alg.correct A B (nd.Cy y v)
        simp_rw [htrB, htrC] at hcorr
        rw [← hcorr]
        have hAB : ∀ k a', (A * B) k a' = if a' = a then w k * θ c else 0 := by
          intro k a'
          simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
          calc ∑ j, w k * θ' j * ∑ r', Fmat nd.t j r' * unitMatrix c a r' a'
              = w k * ∑ r', (θ' ᵥ* Fmat nd.t) r' * unitMatrix c a r' a' := by
                rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' _ => ?_
                rw [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = w k * ∑ r', θ r' * unitMatrix c a r' a' := by rw [hθF]
            _ = if a' = a then w k * θ c else 0 := by
                simp only [unitMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
                split_ifs with ha'
                · subst ha'
                  rw [Finset.sum_eq_single c]
                  · simp
                  · intro r' _ hr'; simp [hr']
                  · simp
                · simp [ha']
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hAB, mul_ite, mul_zero,
          Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single a]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp; ring
        · intro a' _ ha'; simp [ha']
        · simp
      simp only [embFT, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← hLHS]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply]; ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- `finrank FT = f * finrank T`, `finrank (ev_u Y) = f * s`, `finrank (ev_u FT) = f * finrank (T u)`
  have hFT_dim : finrank K FT = f * finrank K nd.Tsub := by
    let toArr : ((Fin p → K) →ₗ[K] (Fin s → K)) ≃ₗ[K] (Fin p × Fin s → K) := {
      toFun := fun g q => g (Pi.single q.1 1) q.2
      invFun := fun arr => {
        toFun := fun v a => ∑ j : Fin p, v j * arr (j, a)
        map_add' := fun v₁ v₂ => funext fun a => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun t v => funext fun a => by simp [mul_assoc, Finset.mul_sum]
      }
      left_inv := fun g => LinearMap.ext fun v => funext fun a => by
        have hv : v = ∑ j : Fin p, v j • Pi.single j (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp [map_sum, map_smul, smul_eq_mul]
      right_inv := fun arr => funext fun ⟨j, a⟩ => by
        simp [Pi.single_apply, Finset.sum_eq_single j]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    let Tarr : Submodule K (Fin p × Fin s → K) := nd.Tsub.map toArr.toLinearMap
    have hTarr_dim : finrank K Tarr = finrank K nd.Tsub :=
      ((Submodule.equivMapOfInjective toArr.toLinearMap toArr.injective nd.Tsub).finrank_eq).symm
    let bT := Module.finBasis K Tarr
    let eFT : (Fin f × Fin (finrank K Tarr) → K) →ₗ[K]
        ((Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K) := {
      toFun := fun coeff => ∑ c : Fin f, ∑ k, coeff (c, k) • embFT (Pi.single c 1) (toArr.symm (bT k).val)
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun t a => by simp [mul_smul, Finset.smul_sum]
    }
    have heFT_inj : Function.Injective eFT := by
      intro a₁ a₂ h
      ext ⟨c, k⟩
      have h0 : ∀ j : Fin p, ∑ k', (a₁ (c, k') - a₂ (c, k')) • (bT k').val = 0 := fun _ => by
        refine funext fun ⟨j, idx⟩ => ?_
        have hv := congrFun (congrFun (LinearMap.congr_fun h (Pi.single j 1)) c) idx
        simp only [eFT, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
          LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, embFT, Matrix.of_apply,
          Pi.single_apply, ite_mul, one_mul, zero_mul, smul_eq_mul] at hv
        rw [Finset.sum_eq_single c, Finset.sum_eq_single c] at hv
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
            Pi.zero_apply]
          exact sub_eq_zero.mpr (by simpa [toArr, Pi.single_apply] using hv)
        · intro c' _ hc'; simp [hc'.symm]
        · simp
        · intro c' _ hc'; simp [hc'.symm]
        · simp
      have hlin : ∑ k', (a₁ (c, k') - a₂ (c, k')) • bT k' = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul_of_tower]
        exact h0 ⟨0, hp⟩
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bT.linearIndependent _ hlin k)
    have hFT_eq : LinearMap.range eFT = FT := by
      apply le_antisymm
      · rintro _ ⟨coeff, rfl⟩
        show ∑ c : Fin f, ∑ k, coeff (c, k) • embFT (Pi.single c 1) (toArr.symm (bT k).val) ∈ FT
        exact Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun k _ => by
          obtain ⟨C, hC, hCeq⟩ := (bT k).property
          have hmem : toArr.symm (bT k).val ∈ nd.Tsub := by
            rw [show (bT k).val = toArr C from hCeq.symm, toArr.symm_apply_apply]; exact hC
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single c 1, _, hmem, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨θ, C, hC, rfl⟩
        have hCarr : toArr C ∈ Tarr := ⟨C, hC, rfl⟩
        refine ⟨fun ⟨c, k⟩ => θ c * bT.repr ⟨toArr C, hCarr⟩ k, ?_⟩
        refine LinearMap.ext fun v => Matrix.ext fun c a => ?_
        simp only [eFT, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
          LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, embFT, Matrix.of_apply,
          Pi.single_apply, ite_mul, one_mul, zero_mul, smul_eq_mul]
        rw [Finset.sum_eq_single c]
        · have hCeq : C v a = ∑ k, bT.repr ⟨toArr C, hCarr⟩ k * (toArr.symm (bT k).val) v a := by
            have hsr := congrArg (fun x => toArr.symm x.val v a) (bT.sum_repr ⟨toArr C, hCarr⟩)
            have hl : toArr.symm (toArr C) v a = C v a := by rw [toArr.symm_apply_apply]
            have hr : toArr.symm (∑ k, bT.repr ⟨toArr C, hCarr⟩ k • (bT k).val) v a =
                ∑ k, bT.repr ⟨toArr C, hCarr⟩ k * toArr.symm (bT k).val v a := by
              simp [map_sum, map_smul, smul_eq_mul]
            rw [Submodule.coe_sum] at hsr
            exact hl.symm.trans (hsr.symm.trans hr)
          rw [hCeq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp only [ite_true]; ring
        · intro c' _ hc'; simp [hc'.symm]
        · simp
    rw [← hFT_eq, LinearMap.finrank_range_of_inj heFT_inj, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hTarr_dim]
  have hevY_dim : finrank K (Y.map (LinearMap.applyₗ u)) = f * s := by
    apply le_antisymm ((Submodule.finrank_le _).trans (by
      rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]))
    have htop : Y.map (LinearMap.applyₗ u) = ⊤ := by
      rw [eq_top_iff]; intro M _
      have hspan : Submodule.span K {V | ∃ i : Fin r, nd.mVec u i ≠ 0 ∧ V = nd.alg.V i} = ⊤ :=
        nd.span_of_supp u hu
      -- `Mᵀ * Fmat t`? No, we want `M : Mat_{f×s}` = `∑ c_i (V_i * Fmat t)ᵀ`. Since `span{V_i : m_i(u) ≠ 0} = ⊤`
      -- and `Fmat t` has full rank `f`, the map `V ↦ (V * Fmat t)ᵀ` is surjective onto `Mat_{f×s}`!
      let V0 : Matrix (Fin s) (Fin (f + 1)) K := Matrix.of fun a j =>
        Fin.cases 0 (fun c => M c a) j
      have hV0F : (V0 * Fmat nd.t)ᵀ = M := by
        ext c a
        simp only [Matrix.transpose_apply, Matrix.mul_apply, V0, Fmat, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, mul_ite,
          mul_one, mul_zero]
        rw [Finset.sum_eq_single c]; simp; (intro j _ hj; simp [hj]); simp
      have hmem : V0 ∈ Submodule.span K {V | ∃ i : Fin r, nd.mVec u i ≠ 0 ∧ V = nd.alg.V i} := by
        rw [hspan]; trivial
      rw [← hV0F]
      refine Submodule.span_induction (p := fun V _ => (V * Fmat nd.t)ᵀ ∈ Y.map (LinearMap.applyₗ u))
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [Matrix.add_mul, Matrix.transpose_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [Matrix.smul_mul, Matrix.transpose_smul]; exact Submodule.smul_mem _ c ha) hmem
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨(nd.mVec u i)⁻¹ • {
        toFun := fun v => nd.mVec v i • (nd.alg.V i * Fmat nd.t)ᵀ
        map_add' := fun v₁ v₂ => by simp [map_add, add_smul]
        map_smul' := fun c v => by simp [map_smul, mul_smul]
      }, Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
      simp [smul_smul, inv_mul_cancel₀ hi]
    rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self, mul_one]
  have hevFT_dim : finrank K (FT.map (LinearMap.applyₗ u)) =
      f * finrank K (nd.Tsub.map (LinearMap.applyₗ u)) := by
    let Tu := nd.Tsub.map (LinearMap.applyₗ u)
    let eTu : (Fin f → Tu) →ₗ[K] Matrix (Fin f) (Fin s) K := {
      toFun := fun g => Matrix.of fun c a => (g c).val a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hinj : Function.Injective eTu := fun g₁ g₂ h => funext fun c => Subtype.ext (funext fun a =>
      congrFun (congrFun h c) a)
    have hrng : LinearMap.range eTu = FT.map (LinearMap.applyₗ u) := by
      apply le_antisymm
      · rintro _ ⟨g, rfl⟩
        have hsum : eTu g = ∑ c : Fin f, Matrix.of (fun c' a =>
            if c' = c then (g c).val a else 0) := by
          ext c' a
          change (g c').val a = (∑ c : Fin f, Matrix.of (fun c' a => if c' = c then (g c).val a else 0)) c' a
          rw [Matrix.sum_apply]
          simp [Matrix.of_apply]
        rw [hsum]
        refine Submodule.sum_mem _ fun c _ => ?_
        obtain ⟨C, hC, hCu⟩ := (g c).property
        refine ⟨embFT (Pi.single c 1) C,
          Submodule.subset_span ⟨Pi.single c 1, C, hC, rfl⟩, ?_⟩
        ext c' a; simp [embFT, Pi.single_apply, ← hCu]
      · rintro _ ⟨g, hg, rfl⟩
        refine Submodule.span_induction (p := fun g _ => g u ∈ LinearMap.range eTu) ?_
          (Submodule.zero_mem _)
          (fun a b _ _ ha hb => by simp only [LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
          (fun t a _ ha => by simp only [LinearMap.smul_apply]; exact Submodule.smul_mem _ t ha) hg
        rintro _ ⟨θ, C, hC, rfl⟩
        exact ⟨fun c => ⟨θ c • C u, Submodule.smul_mem _ _ ⟨C, hC, rfl⟩⟩, by
          ext c a; simp only [eTu, embFT, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul]; rfl⟩
    rw [← hrng, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
  -- Rank-nullity in flat `Pi` space (avoids `Matrix` AddCommGroup diamond completely)!
  let homToFlat : ((Fin p → K) →ₗ[K] Matrix (Fin f) (Fin s) K) ≃ₗ[K] (Fin p × Fin f × Fin s → K) := {
    toFun := fun g q => g (Pi.single q.1 1) q.2.1 q.2.2
    invFun := fun arr => {
      toFun := fun v => Matrix.of fun c a => ∑ k : Fin p, v k * arr (k, c, a)
      map_add' := fun v₁ v₂ => by ext c a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t v => by ext c a; simp [Finset.mul_sum, mul_assoc]
    }
    left_inv := fun g => LinearMap.ext fun v => by
      have hv : v = ∑ k : Fin p, v k • Pi.single k (1 : K) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]; ext c a; rw [Matrix.sum_apply]
      simp [Matrix.of_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    right_inv := fun arr => funext fun ⟨k, c, a⟩ => by
      simp [Matrix.of_apply, Pi.single_apply]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let evFlat : (Fin p × Fin f × Fin s → K) →ₗ[K] (Fin f × Fin s → K) := {
    toFun := fun arr q => ∑ k : Fin p, u k * arr (k, q.1, q.2)
    map_add' := fun _ _ => funext fun q => by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun t arr => funext fun q => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  }
  have hevFlat_eq : ∀ g, evFlat (homToFlat g) = fun q : Fin f × Fin s => g u q.1 q.2 := fun g =>
    funext fun ⟨c, a⟩ => by
      have hu_exp : u = ∑ k : Fin p, u k • Pi.single k (1 : K) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu_exp]
      rw [map_sum, Matrix.sum_apply]
      simp only [evFlat, homToFlat, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
        map_smul, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => rfl
  let FTf : Submodule K (Fin p × Fin f × Fin s → K) := FT.map homToFlat.toLinearMap
  let Yf : Submodule K (Fin p × Fin f × Fin s → K) := Y.map homToFlat.toLinearMap
  have hFTf_le_Yf : FTf ≤ Yf := Submodule.map_mono hFT_le_Y
  have hFTf_dim : finrank K FTf = f * finrank K nd.Tsub := by
    rw [(Submodule.equivMapOfInjective homToFlat.toLinearMap homToFlat.injective FT).symm.finrank_eq, hFT_dim]
  have hYf_dim : finrank K Yf ≤ r - p * s := by
    rw [(Submodule.equivMapOfInjective homToFlat.toLinearMap homToFlat.injective Y).symm.finrank_eq]
    exact hY_le
  have hker_le : finrank K (evFlat.comp FTf.subtype).ker ≤ finrank K (evFlat.comp Yf.subtype).ker :=
    LinearMap.finrank_le_finrank_of_injective
      (f := { toFun := fun x => ⟨⟨x.val.val, hFTf_le_Yf x.val.property⟩, x.property⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl })
      fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
  have hnull_FT := LinearMap.finrank_range_add_finrank_ker (evFlat.comp FTf.subtype)
  have hnull_Y := LinearMap.finrank_range_add_finrank_ker (evFlat.comp Yf.subtype)
  let matToFun : Matrix (Fin f) (Fin s) K ≃ₗ[K] (Fin f × Fin s → K) := {
    toFun := fun M q => M q.1 q.2
    invFun := fun g => Matrix.of fun c a => g (c, a)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hrng_FT : finrank K (evFlat.comp FTf.subtype).range = finrank K (FT.map (LinearMap.applyₗ u)) := by
    have heq : (evFlat.comp FTf.subtype).range = (FT.map (LinearMap.applyₗ u)).map matToFun.toLinearMap := by
      ext x
      constructor
      · rintro ⟨⟨_, ⟨g, hg, rfl⟩⟩, rfl⟩
        exact ⟨g u, ⟨g, hg, rfl⟩, (hevFlat_eq g).symm⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨⟨homToFlat g, ⟨g, hg, rfl⟩⟩, hevFlat_eq g⟩
    rw [heq, (Submodule.equivMapOfInjective matToFun.toLinearMap matToFun.injective _).symm.finrank_eq]
  have hrng_Y : finrank K (evFlat.comp Yf.subtype).range = finrank K (Y.map (LinearMap.applyₗ u)) := by
    have heq : (evFlat.comp Yf.subtype).range = (Y.map (LinearMap.applyₗ u)).map matToFun.toLinearMap := by
      ext x
      constructor
      · rintro ⟨⟨_, ⟨g, hg, rfl⟩⟩, rfl⟩
        exact ⟨g u, ⟨g, hg, rfl⟩, (hevFlat_eq g).symm⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨⟨homToFlat g, ⟨g, hg, rfl⟩⟩, hevFlat_eq g⟩
    rw [heq, (Submodule.equivMapOfInjective matToFun.toLinearMap matToFun.injective _).symm.finrank_eq]
  rw [hrng_FT, hevFT_dim] at hnull_FT
  rw [hrng_Y, hevY_dim] at hnull_Y
  rw [hFTf_dim] at hnull_FT
  have hle_Tu : finrank K (nd.Tsub.map (LinearMap.applyₗ u)) ≤ s :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_pi])
  have hle_T : finrank K (nd.Tsub.map (LinearMap.applyₗ u)) ≤ finrank K nd.Tsub :=
    Submodule.finrank_map_le _ _
  have hfinal : f * finrank K nd.Tsub + f * s ≤ r - p * s + f * finrank K (nd.Tsub.map (LinearMap.applyₗ u)) := by
    omega
  have hsub_eq : f * (finrank K nd.Tsub + s - finrank K (nd.Tsub.map (LinearMap.applyₗ u))) +
      f * finrank K (nd.Tsub.map (LinearMap.applyₗ u)) = f * finrank K nd.Tsub + f * s := by
    rw [← mul_add, Nat.sub_add_cancel (by omega), mul_add]
  omega

/-- **`eq:phys2` (Peng–Wu)**: `∃ j, p * j ≤ finrank L ∧ (f + 1) * s + p * finrank L ≤ r + j`. -/
theorem phys2_bound (hp : 0 < p) :
    ∃ j : ℕ, p * j ≤ finrank K (nd.Lsub hp) ∧
      (f + 1) * s + p * finrank K (nd.Lsub hp) ≤ r + j := by
  let toArrL : ((Fin p → K) →ₗ[K] (Fin s → K)) ≃ₗ[K] (Fin p × Fin s → K) := {
    toFun := fun g q => g (Pi.single q.1 1) q.2
    invFun := fun arr => {
      toFun := fun v a => ∑ j : Fin p, v j * arr (j, a)
      map_add' := fun v₁ v₂ => funext fun a => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t v => funext fun a => by simp [mul_assoc, Finset.mul_sum]
    }
    left_inv := fun g => LinearMap.ext fun v => funext fun a => by
      have hv : v = ∑ j : Fin p, v j • Pi.single j (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul]
    right_inv := fun arr => funext fun ⟨j, a⟩ => by
      simp [Pi.single_apply, Finset.sum_eq_single j]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  -- Flat target `Fin p × Fin p × Fin s → K` avoids all nested `LinearMap.addCommMonoid` diamonds!
  let Ψ : (Fin r → K) →ₗ[K] (Fin p × Fin p × Fin s → K) := {
    toFun := fun c q => ∑ i : Fin r, nd.mVec (Pi.single q.1 1) i * c i * nd.alg.W i q.2.1 q.2.2
    map_add' := fun c₁ c₂ => funext fun q => by simp [mul_add, add_mul, Finset.sum_add_distrib]
    map_smul' := fun t c => funext fun q => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  }
  have hBF_ker : nd.BFsub ≤ LinearMap.ker Ψ := by
    rintro _ ⟨B', rfl⟩
    refine funext fun ⟨u, w, a⟩ => ?_
    have h := nd.dot_mVec_betaF_gamma (Pi.single u 1) B' (Matrix.of fun a' k => if a' = a ∧ k = w then 1 else 0)
    have hC : ∀ i, nd.gammaMap (Matrix.of fun a' k => if a' = a ∧ k = w then 1 else 0) i = nd.alg.W i w a := fun i => by
      simp [gammaMap, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single w]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    simpa [Ψ, dotProduct, Pi.mul_apply, hC] using h
  have hdim_im : finrank K (LinearMap.range Ψ) ≤ r - f * s := by
    have hnull := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [Module.finrank_pi, Fintype.card_fin] at hnull
    have hk := Submodule.finrank_mono hBF_ker
    rw [nd.finrank_BFsub hp] at hk
    omega
  -- `embS : (Fin s → K) →ₗ[K] (Fin p × Fin p × Fin s → K)` sends `b' ↦ (u, w, a) ↦ (u = w ? b' a : 0)`
  let embS : (Fin s → K) →ₗ[K] (Fin p × Fin p × Fin s → K) := {
    toFun := fun b' q => if q.1 = q.2.1 then b' q.2.2 else 0
    map_add' := fun _ _ => funext fun q => by by_cases h : q.1 = q.2.1 <;> simp [h]
    map_smul' := fun _ _ => funext fun q => by by_cases h : q.1 = q.2.1 <;> simp [h]
  }
  have hembS_inj : Function.Injective embS := fun b₁ b₂ h => funext fun a => by
    simpa [embS] using congrFun h (⟨0, hp⟩, ⟨0, hp⟩, a)
  have hS_le : LinearMap.range embS ≤ LinearMap.range Ψ := by
    rintro _ ⟨b', rfl⟩
    let B : Matrix (Fin (f + 1)) (Fin s) K := Matrix.of fun j a => if j = 0 then b' a else 0
    refine ⟨nd.betaMap B, funext fun ⟨u, w, a⟩ => ?_⟩
    let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k j => (Pi.single u (1 : K) : Fin p → K) k * etaVec nd.t j
    let C : Matrix (Fin s) (Fin p) K := Matrix.of fun a' k => if a' = a ∧ k = w then 1 else 0
    have hcorr := nd.alg.correct A B C
    have htrC : ∀ i, (nd.alg.W i * C).trace = nd.alg.W i w a := fun i => by
      simp [C, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single w]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    have htrA : ∀ i, (nd.alg.U i * A).trace = nd.mVec (Pi.single u 1) i :=
      fun i => (nd.mVec_eq_trace (Pi.single u 1) i).symm
    simp_rw [htrA, htrC] at hcorr
    have hLHS : (C * (A * B)).trace = if u = w then b' a else 0 := by
      simp [C, A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, etaVec, ite_mul, zero_mul,
        Pi.single_apply, eq_comm]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · simp
    rw [hLHS] at hcorr
    simpa [Ψ, embS, betaMap] using hcorr.symm
  -- `embL : (Fin p → Fin p × Fin s → K) →ₗ[K] (Fin p × Fin p × Fin s → K)` sends `J ↦ (u, w, a) ↦ J w (u, a)`
  let embL : (Fin p → Fin p × Fin s → K) →ₗ[K] (Fin p × Fin p × Fin s → K) := {
    toFun := fun J q => J q.2.1 (q.1, q.2.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hembL_inj : Function.Injective embL := fun J₁ J₂ h => funext fun w => funext fun ⟨u, a⟩ =>
    congrFun h (u, w, a)
  let Larr : Submodule K (Fin p × Fin s → K) := (nd.Lsub hp).map toArrL.toLinearMap
  have hLarr_dim : finrank K Larr = finrank K (nd.Lsub hp) :=
    ((Submodule.equivMapOfInjective toArrL.toLinearMap toArrL.injective (nd.Lsub hp)).finrank_eq).symm
  let LP : Submodule K (Fin p × Fin p × Fin s → K) :=
    (Submodule.pi Set.univ fun _ : Fin p => Larr).map embL
  have hLP_dim : finrank K LP = p * finrank K (nd.Lsub hp) := by
    let eSub : (Fin p → Larr) →ₗ[K] (Fin p × Fin p × Fin s → K) := {
      toFun := fun J q => (J q.2.1).val (q.1, q.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hinj : Function.Injective eSub := fun J₁ J₂ h => funext fun w => Subtype.ext
      (funext fun ⟨u, a⟩ => congrFun h (u, w, a))
    have hrng : LinearMap.range eSub = LP := by
      ext g; simp only [LinearMap.mem_range, LP, Submodule.mem_map, Submodule.mem_pi, Set.mem_univ,
        forall_true_left]
      exact ⟨fun ⟨J, hJ⟩ => ⟨fun w => (J w).val, fun w => (J w).property, hJ⟩,
        fun ⟨J, hJ, hg⟩ => ⟨fun w => ⟨J w, hJ w⟩, hg⟩⟩
    rw [← hrng, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    simp [Finset.sum_const, hLarr_dim]
  have hLP_le : LP ≤ LinearMap.range Ψ := by
    rintro _ ⟨J, hJ, rfl⟩
    have hgen : ∀ (k : Fin p) (fL : (Fin p → K) →ₗ[K] (Fin s → K)), fL ∈ nd.Lsub hp →
        embL (Pi.single k (toArrL fL)) ∈ LinearMap.range Ψ := by
      intro k fL hfL
      refine Submodule.span_induction (p := fun fL _ =>
          embL (Pi.single k (toArrL fL)) ∈ LinearMap.range Ψ) ?_
        (by
          have : embL (Pi.single k (toArrL 0)) = 0 := funext fun ⟨u, w, a⟩ => by
            simp [embL, Pi.single_apply]
          rw [this]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by
          have : embL (Pi.single k (toArrL (a + b))) =
              embL (Pi.single k (toArrL a)) + embL (Pi.single k (toArrL b)) :=
            funext fun ⟨u, w, a'⟩ => by
              simp only [embL, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.single_apply,
                map_add]
              split_ifs <;> simp
          rw [this]; exact Submodule.add_mem _ ha hb)
        (fun t a _ ha => by
          have : embL (Pi.single k (toArrL (t • a))) = t • embL (Pi.single k (toArrL a)) :=
            funext fun ⟨u, w, a'⟩ => by
              simp only [embL, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
                Pi.single_apply, map_smul]
              split_ifs <;> simp
          rw [this]; exact Submodule.smul_mem _ t ha) hfL
      rintro _ ⟨z, θ, rfl⟩
      let θ' : Fin (f + 1) → K := Fin.cons 0 θ
      let A : Matrix (Fin p) (Fin (f + 1)) K := Matrix.of fun k' j => (if k' = k then 1 else 0) * θ' j
      refine ⟨fun i => z.val i * (nd.alg.U i * A).trace, funext fun ⟨u, w, a⟩ => ?_⟩
      let B : Matrix (Fin (f + 1)) (Fin s) K := Fmat nd.t * nd.Bt hp z (Pi.single u 1)
      let C : Matrix (Fin s) (Fin p) K := Matrix.of fun a' k' => if a' = a ∧ k' = w then 1 else 0
      have hcorr := nd.alg.correct A B C
      have htrV : ∀ i, (nd.alg.V i * B).trace = nd.mVec (Pi.single u 1) i * z.val i := fun i =>
        congrFun (nd.betaFMap_Bt hp z (Pi.single u 1)) i
      have htrC : ∀ i, (nd.alg.W i * C).trace = nd.alg.W i w a := fun i => by
        simp [C, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single w]
        · simp
        · intro k' _ hk'; simp [hk']
        · simp
      simp_rw [htrV, htrC] at hcorr
      have hLHS : (C * (A * B)).trace =
          if w = k then ((nd.Bt hp z (Pi.single u 1))ᵀ *ᵥ θ) a else 0 := by
        have hθF : θ' ᵥ* Fmat nd.t = θ := by
          ext c'; simp [Matrix.vecMul, dotProduct, θ', Fmat, Fin.sum_univ_succ]
        have hAB : ∀ k' a', (A * B) k' a' =
            if k' = k then ∑ c, θ c * nd.Bt hp z (Pi.single u 1) c a' else 0 := by
          intro k' a'
          simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
          split_ifs with hk'
          · subst hk'; simp only [one_mul]
            calc ∑ j, θ' j * ∑ c, Fmat nd.t j c * nd.Bt hp z (Pi.single u 1) c a'
                = ∑ c, (∑ j, θ' j * Fmat nd.t j c) * nd.Bt hp z (Pi.single u 1) c a' := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun c _ => by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ c, (θ' ᵥ* Fmat nd.t) c * nd.Bt hp z (Pi.single u 1) c a' := rfl
              _ = ∑ c, θ c * nd.Bt hp z (Pi.single u 1) c a' := by rw [hθF]
          · simp
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, C, Matrix.of_apply, hAB,
          ite_mul, zero_mul, mul_ite, mul_zero, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single w]
          · by_cases hwk : w = k
            · simp only [hwk, ite_true, and_self, one_mul]
              exact Finset.sum_congr rfl fun c _ => mul_comm _ _
            · simp [hwk]
          · intro k' _ hk'; simp [hk']
          · simp
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro k' _; simp [ha']
        · simp
      rw [hLHS] at hcorr
      simp only [Ψ, embL, toArrL, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      by_cases hwk : w = k
      · simp only [hwk, ite_true] at hcorr ⊢
        change ∑ x, nd.mVec (Pi.single u 1) x * (z.val x * (nd.alg.U x * A).trace) * nd.alg.W x k a =
          ((nd.Bt hp z (Pi.single u 1))ᵀ *ᵥ θ) a
        rw [hcorr]; exact Finset.sum_congr rfl fun i _ => by ring
      · simp only [hwk, ite_false] at hcorr ⊢
        change ∑ x, nd.mVec (Pi.single u 1) x * (z.val x * (nd.alg.U x * A).trace) * nd.alg.W x w a = 0
        rw [hcorr]; exact Finset.sum_congr rfl fun i _ => by ring
    have hsum : embL J = ∑ k : Fin p, embL (Pi.single k (J k)) :=
      funext fun ⟨u, w, a⟩ => by
        simp only [embL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.single_apply]
        rw [Finset.sum_eq_single w]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
    rw [hsum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hJk : J k ∈ Larr := hJ k (Set.mem_univ k)
    obtain ⟨fL, hfL, hfeq⟩ := hJk
    rw [← hfeq]; exact hgen k fL hfL
  -- Define `j := finrank (range embS ⊓ LP)`, check `p * j ≤ finrank L`!
  let J_int := LinearMap.range embS ⊓ LP
  let j := finrank K J_int
  have hpj_le : p * j ≤ finrank K (nd.Lsub hp) := by
    let B0 : Submodule K (Fin s → K) := J_int.comap embS
    have hB0_dim : finrank K B0 = j := by
      have heq : B0.map embS = J_int := by
        ext g; simp only [B0, J_int, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf]
        exact ⟨fun ⟨b', ⟨_, hlp⟩, he⟩ => he ▸ ⟨⟨b', rfl⟩, hlp⟩,
          fun ⟨⟨b', hb'⟩, hlp⟩ => ⟨b', ⟨⟨b', rfl⟩, hb' ▸ hlp⟩, hb'⟩⟩
      rw [(Submodule.equivMapOfInjective embS hembS_inj B0).finrank_eq, heq]
    have hB0_in_Larr : ∀ b' ∈ B0, ∀ k : Fin p, (fun q : Fin p × Fin s => if q.1 = k then b' q.2 else 0) ∈ Larr := by
      intro b' hb' k
      obtain ⟨J, hJ, hJeq⟩ := hb'.2
      have hJk : J k ∈ Larr := hJ k (Set.mem_univ k)
      have heq : J k = fun q : Fin p × Fin s => if q.1 = k then b' q.2 else 0 :=
        funext fun ⟨u, a⟩ => by simpa [embL, embS] using congrFun hJeq (u, k, a)
      rwa [← heq]
    let bB := Module.finBasis K B0
    let embPB' : (Fin p → Fin (finrank K B0) → K) →ₗ[K] (Fin p × Fin s → K) := {
      toFun := fun c q => ∑ m : Fin (finrank K B0), c q.1 m * (bB m).val q.2
      map_add' := fun _ _ => funext fun q => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c => funext fun q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    }
    have hinj : Function.Injective embPB' := fun c₁ c₂ h => funext fun k => by
      have h0 : ∑ m : Fin (finrank K B0), (c₁ k m - c₂ k m) • bB m = 0 := by
        apply Subtype.ext; funext a
        have := congrFun h (k, a)
        simp only [embPB', LinearMap.coe_mk, AddHom.coe_mk] at this
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ZeroMemClass.coe_zero,
          Pi.zero_apply]
        exact sub_eq_zero.mpr this
      exact funext fun m => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bB.linearIndependent _ h0 m)
    have hle_L : LinearMap.range embPB' ≤ Larr := by
      rintro _ ⟨c, rfl⟩
      have hsum : embPB' c = ∑ k : Fin p, ∑ m : Fin (finrank K B0), c k m •
          (fun q : Fin p × Fin s => if q.1 = k then (bB m).val q.2 else 0) :=
        funext fun ⟨u, a⟩ => by
          simp only [embPB', LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, mul_ite, mul_zero]
          rw [Finset.sum_eq_single u]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
      rw [hsum]
      exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (hB0_in_Larr (bB m).val (bB m).property k)
    calc p * j = p * finrank K B0 := by rw [hB0_dim]
      _ = finrank K (Fin p → Fin (finrank K B0) → K) := by
          simp [Module.finrank_pi_fintype, Finset.sum_const]
      _ = finrank K (LinearMap.range embPB') := (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ finrank K Larr := Submodule.finrank_mono hle_L
      _ = finrank K (nd.Lsub hp) := hLarr_dim
  -- Finish via `finrank (S ⊔ LP) + finrank (S ⊓ LP) = finrank S + finrank LP`!
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range embS) LP
  have hsup_le : finrank K ↥(LinearMap.range embS ⊔ LP) ≤ r - f * s :=
    (Submodule.finrank_mono (sup_le hS_le hLP_le)).trans hdim_im
  have hS_dim : finrank K (LinearMap.range embS) = s := by
    rw [LinearMap.finrank_range_of_inj hembS_inj, Module.finrank_pi, Fintype.card_fin]
  rw [hS_dim, hLP_dim, show LinearMap.range embS ⊓ LP = J_int from rfl] at hsup
  have hj_eq : finrank K J_int = j := rfl
  rw [hj_eq] at hsup
  refine ⟨j, hpj_le, ?_⟩
  have hfs_le : f * s ≤ r := by
    have h2 := Submodule.finrank_le nd.BFsub
    rw [nd.finrank_BFsub hp, Module.finrank_pi, Fintype.card_fin] at h2; exact h2
  rw [add_mul, one_mul]
  omega

end NormAlgData

end MM345
