module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic

/-!
# Ranks of small matrix multiplication tensors

Formal statements of bounds on `R(⟨n,m,p⟩)`: the rank over `ℂ` of the tensor
of multiplying an `n × m` matrix by an `m × p` matrix,

  `⟨n,m,p⟩ = ∑_{i,j,k} a_{ij} ⊗ b_{jk} ⊗ c_{ki}`,

the fewest terms `u ⊗ v ⊗ w` it is a sum of. Equivalently, it is the fewest
multiplications in a bilinear algorithm for the product: one that computes `r`
products of a linear form in the entries of `A` by a linear form in the
entries of `B`, and gets each entry of `A * B` as a linear combination of
them. A decomposition with factors `u t`, `v t`, `w t` gives
`(A * B) i k = ∑ t, (∑ i' j, u t i' j * A i' j) * (∑ j k', v t j k' * B j k') * w t k i`.

A certificate for `matmul-rank-{n}-{m}-{p}` with lower bound `a` must prove
`LowerBound n m p a`, and one with upper bound `a` must prove
`UpperBound n m p a`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.MatMulRank

/-- `u`, `v` and `w` decompose the tensor `⟨n,m,p⟩` into `r` terms: the
coefficient of `a_{ij} ⊗ b_{j'k} ⊗ c_{k'i'}` in `∑ t, u t ⊗ v t ⊗ w t` is `1`
if `j = j'`, `k = k'` and `i' = i`, and `0` otherwise. -/
def IsDecomposition {n m p r : ℕ} (u : Fin r → Fin n → Fin m → ℂ)
    (v : Fin r → Fin m → Fin p → ℂ) (w : Fin r → Fin p → Fin n → ℂ) : Prop :=
  ∀ (i : Fin n) (j j' : Fin m) (k k' : Fin p) (i' : Fin n),
    ∑ t, u t i j * v t j' k * w t k' i' = if j = j' ∧ k = k' ∧ i' = i then 1 else 0

/-- The tensor `⟨n,m,p⟩` is a sum of `r` terms. -/
def HasDecomposition (n m p r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin n → Fin m → ℂ) (v : Fin r → Fin m → Fin p → ℂ)
    (w : Fin r → Fin p → Fin n → ℂ), IsDecomposition u v w

/-- `R(⟨n,m,p⟩) ≥ a`: the tensor isn't a sum of fewer than `a` terms. -/
def LowerBound (n m p a : ℕ) : Prop :=
  ∀ r, HasDecomposition n m p r → a ≤ r

/-- `R(⟨n,m,p⟩) ≤ a`: the tensor is a sum of at most `a` terms. -/
def UpperBound (n m p a : ℕ) : Prop :=
  ∃ r ≤ a, HasDecomposition n m p r

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {n m p a b : ℕ} (hl : LowerBound n m p a)
    (hu : UpperBound n m p b) : a ≤ b := by
  obtain ⟨r, hr, hd⟩ := hu
  exact (hl r hd).trans hr

end LeapsInBounds.MatMulRank
