module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Challenge: `R_K(⟨3, 4, 5⟩) ≥ 39` over every field `K`

This is the statement file (Challenge) for the Palomar registry. It imports only Mathlib.

## The notion

For a field `K` and natural numbers `n, l, m`, a *bilinear algorithm of length `r`* for
`⟨n, l, m⟩` is a family of `r` linear forms `α_k` on `n × l` matrices, `r` linear forms `β_k`
on `l × m` matrices and `r` matrices `C_k` of size `n × m` such that

  `A * B = ∑_{k < r} α_k(A) β_k(B) C_k`   for all `A ∈ K^{n×l}`, `B ∈ K^{l×m}`.

The *tensor rank* `R_K(⟨n, l, m⟩)` is the smallest such `r`.

`MatMulRank.BilinearAlgorithm K n l m r` and `MatMulRank.tensorRank K n l m` repeat verbatim the
shared definitions block from `Justus42/matmul-rank-n2m` (`lean/MatMulRank/Definitions.lean`).

## The claim

`MatMulRank.rank_three_four_five_ge_39`: for every field `K` (no assumption on the
characteristic, finiteness, or algebraic closedness), `39 ≤ R_K(⟨3, 4, 5⟩)`.

## Limitations of the statement

* Concerns exact bilinear rank (tensor rank), not border rank, symmetric rank, or commutative
  algorithms.
* `tensorRank` is written as `sInf` of the set of lengths of bilinear algorithms. Since the
  schoolbook algorithm witnesses nonemptiness, Mathlib's convention `sInf ∅ = 0` is never used
  (and would make `39 ≤ 0` false anyway).
-/

-- BEGIN SHARED DEFINITIONS (identical in MM345Cert/Challenge.lean and MM345Cert/Definitions.lean)

namespace MatMulRank

open scoped BigOperators

universe u

/-- A bilinear algorithm of length `r` for `⟨n, l, m⟩` matrix multiplication over the field `K`:
linear forms `alpha k` on `n × l` matrices, linear forms `beta k` on `l × m` matrices and
fixed `n × m` matrices `coeff k` (for `k : Fin r`) with
`A * B = ∑ k, (alpha k A * beta k B) • coeff k` for all `A`, `B`.
Here `A * B` is the ordinary Mathlib matrix product. In the usual language of algebraic
complexity this is a decomposition of the matrix multiplication tensor `⟨n, l, m⟩` into `r`
tensors of rank one. -/
structure BilinearAlgorithm (K : Type u) [Field K] (n l m r : ℕ) where
  alpha : Fin r → (Matrix (Fin n) (Fin l) K →ₗ[K] K)
  beta : Fin r → (Matrix (Fin l) (Fin m) K →ₗ[K] K)
  coeff : Fin r → Matrix (Fin n) (Fin m) K
  correct : ∀ (A : Matrix (Fin n) (Fin l) K) (B : Matrix (Fin l) (Fin m) K),
    A * B = ∑ k : Fin r, (alpha k A * beta k B) • coeff k

/-- `R_K(⟨n, l, m⟩)`, the tensor rank of `⟨n, l, m⟩` matrix multiplication over the field `K`:
the smallest length `r` of a bilinear algorithm for `⟨n, l, m⟩` over `K`.
It is written as the infimum of a set of natural numbers. The set is never empty (the
schoolbook algorithm has length `n * l * m`), so the infimum is its least element; Mathlib's
convention `sInf ∅ = 0` is never used. -/
noncomputable def tensorRank (K : Type u) [Field K] (n l m : ℕ) : ℕ :=
  sInf {r : ℕ | Nonempty (BilinearAlgorithm K n l m r)}

end MatMulRank

-- END SHARED DEFINITIONS

namespace MatMulRank

universe u

/-- **Lower bound for `⟨3, 4, 5⟩`.** For every field `K`, every bilinear algorithm multiplying
a `3 × 4` matrix by a `4 × 5` matrix over `K` requires at least `39` multiplications:
`39 ≤ R_K(⟨3, 4, 5⟩)`. -/
theorem rank_three_four_five_ge_39 (K : Type u) [Field K] : 39 ≤ tensorRank K 3 4 5 := by
  sorry

end MatMulRank
