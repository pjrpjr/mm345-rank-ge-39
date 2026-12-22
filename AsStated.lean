module

public import LeapsInBounds.Statements.MatMulRank
public import MM345.Rank39

@[expose] public section

/-!
# Bridge to `LeapsInBounds.MatMulRank.LowerBound 3 4 5 39`

Directly proves the exact statement `LeapsInBounds.MatMulRank.LowerBound 3 4 5 39` over `ℂ`
by converting any `IsDecomposition u v w` into `MM345.TraceAlg ℂ 3 4 5 r` and applying
`MM345.rank_three_four_five_ge_39 ℂ`.
-/

namespace MM345.LIB

open scoped BigOperators
open LeapsInBounds.MatMulRank YangBounds

/-- Any tensor decomposition `IsDecomposition u v w` over `ℂ` yields a `TraceAlg ℂ n m p r`. -/
def ofDecomposition {n m p r : ℕ}
    (u : Fin r → Fin n → Fin m → ℂ)
    (v : Fin r → Fin m → Fin p → ℂ)
    (w : Fin r → Fin p → Fin n → ℂ)
    (h : IsDecomposition u v w) : MM345.TraceAlg ℂ n m p r where
  U t := Matrix.of fun j i => u t i j
  V t := Matrix.of fun k j => v t j k
  W t := Matrix.of fun i k => w t k i
  correct A B C := by
    have htr : ∀ {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℂ) (X : Matrix (Fin a) (Fin b) ℂ),
        (M * X).trace = ∑ x : Fin a, ∑ y : Fin b, M y x * X x y := fun M X => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; exact Finset.sum_comm
    have h6 : ∑ i : Fin n, ∑ j : Fin m, ∑ j' : Fin m, ∑ k : Fin p, ∑ k' : Fin p, ∑ i' : Fin n,
        A i j * B j' k * C k' i' * (if j = j' ∧ k = k' ∧ i' = i then (1 : ℂ) else 0) =
        (C * (A * B)).trace := by
      simp only [mul_ite, mul_one, mul_zero]
      have hs : ∑ i : Fin n, ∑ j : Fin m, ∑ j' : Fin m, ∑ k : Fin p, ∑ k' : Fin p, ∑ i' : Fin n,
          (if j = j' ∧ k = k' ∧ i' = i then A i j * B j' k * C k' i' else 0) =
          ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin p, A i j * B j k * C k i := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hi'; simp [hi']
            · simp
          · intro k' _ hk'; simp [Ne.symm hk']
          · simp
        · intro j' _ hj'; simp [Ne.symm hj']
        · simp
      rw [hs]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
      let Lidx := Fin n × Fin m × Fin p
      let Ridx := Fin p × Fin n × Fin m
      let eLR : Lidx ≃ Ridx := {
        toFun := fun ⟨i, j, k⟩ => ⟨k, i, j⟩
        invFun := fun ⟨k, i, j⟩ => ⟨i, j, k⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
      }
      have h1 : (∑ i, ∑ j, ∑ k, A i j * B j k * C k i) =
          ∑ x : Lidx, A x.1 x.2.1 * B x.2.1 x.2.2 * C x.2.2 x.1 := by
        simp only [Lidx, Fintype.sum_prod_type]
      have h2 : (∑ k, ∑ i, ∑ j, C k i * (A i j * B j k)) =
          ∑ y : Ridx, C y.1 y.2.1 * (A y.2.1 y.2.2 * B y.2.2 y.1) := by
        simp only [Ridx, Fintype.sum_prod_type]
      exact h1.trans ((Fintype.sum_equiv eLR _ _ fun ⟨_, _, _⟩ => by
        dsimp only [eLR, Equiv.coe_fn_mk]; ring).trans h2.symm)
    rw [← h6]
    have hsub : ∀ (i : Fin n) (j j' : Fin m) (k k' : Fin p) (i' : Fin n),
        (if j = j' ∧ k = k' ∧ i' = i then (1 : ℂ) else 0) =
          ∑ t : Fin r, u t i j * v t j' k * w t k' i' :=
      fun i j j' k k' i' => (h i j j' k k' i').symm
    simp_rw [hsub, Finset.mul_sum]
    simp_rw [htr]
    simp only [Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    let Lidx := ((Fin n × Fin m) × (Fin m × Fin p) × (Fin p × Fin n)) × Fin r
    let Ridx := Fin r × ((Fin p × Fin n) × (Fin m × Fin p) × (Fin n × Fin m))
    let eLR : Lidx ≃ Ridx := {
      toFun := fun ⟨⟨ab, bc, ca⟩, t⟩ => ⟨t, ⟨ca, bc, ab⟩⟩
      invFun := fun ⟨t, ⟨ca, bc, ab⟩⟩ => ⟨⟨ab, bc, ca⟩, t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    have hL : (∑ i, ∑ j, ∑ j', ∑ k, ∑ k', ∑ i', ∑ t : Fin r,
        A i j * B j' k * C k' i' * (u t i j * v t j' k * w t k' i')) =
        ∑ x : Lidx,
          A x.1.1.1 x.1.1.2 * B x.1.2.1.1 x.1.2.1.2 * C x.1.2.2.1 x.1.2.2.2 *
            (u x.2 x.1.1.1 x.1.1.2 * v x.2 x.1.2.1.1 x.1.2.1.2 * w x.2 x.1.2.2.1 x.1.2.2.2) := by
      simp only [Lidx, Fintype.sum_prod_type]
    have hR : (∑ t : Fin r, ∑ k', ∑ i', ∑ j', ∑ k, ∑ i, ∑ j,
        u t i j * A i j * (v t j' k * B j' k) * (w t k' i' * C k' i')) =
        ∑ y : Ridx,
          u y.1 y.2.2.2.1 y.2.2.2.2 * A y.2.2.2.1 y.2.2.2.2 *
            (v y.1 y.2.2.1.1 y.2.2.1.2 * B y.2.2.1.1 y.2.2.1.2) *
            (w y.1 y.2.1.1 y.2.1.2 * C y.2.1.1 y.2.1.2) := by
      simp only [Ridx, Fintype.sum_prod_type]
    exact hL.trans ((Fintype.sum_equiv eLR _ _ fun ⟨⟨_, _, _⟩, _⟩ => by
      dsimp only [eLR, Equiv.coe_fn_mk]; ring).trans hR.symm)

/-- **`LeapsInBounds.MatMulRank.LowerBound 3 4 5 39`** over `ℂ`. -/
theorem lowerBound_3_4_5_39 : LowerBound 3 4 5 39 := by
  intro r ⟨u, v, w, h⟩
  have hbil : Nonempty (BilinearAlgorithm ℂ 3 4 5 r) := ⟨(ofDecomposition u v w h).toBilinear⟩
  exact (MM345.rank_three_four_five_ge_39 ℂ).trans (YangBounds.tensorRank_le hbil.some)

end MM345.LIB
