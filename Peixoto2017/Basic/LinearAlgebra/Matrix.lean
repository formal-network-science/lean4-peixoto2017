module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! # Primitive matrices

An irreducible nonnegative matrix with a positive diagonal is primitive. -/

@[expose] public section

open Finset

namespace Matrix

/-- For a nonnegative matrix, a positive entry `(P ^ k) i j` and a positive entry `P j l` give a
positive entry `(P ^ (k + 1)) i l`. -/
theorem pow_succ_apply_pos_of_nonneg {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {k : ℕ} {i j l : S} (hk : 0 < (P ^ k) i j) (hjl : 0 < P j l) :
    0 < (P ^ (k + 1)) i l := by
  rw [pow_succ, Matrix.mul_apply]
  exact (mul_pos hk hjl).trans_le (single_le_sum (f := fun x => (P ^ k) i x * P x l)
    (fun x _ => mul_nonneg (Matrix.pow_apply_nonneg hP k i x) (hP x l)) (mem_univ j))

/-- An irreducible nonnegative matrix with a positive diagonal is primitive: a path of positive
entries from `i` to `j` can be lengthened by the loop at `j` to any greater length, so the power
whose exponent exceeds the lengths of such paths chosen for all the pairs has all its entries
positive. -/
theorem IsIrreducible.isPrimitive_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P.IsIrreducible) (hdiag : ∀ x, 0 < P x x) : P.IsPrimitive := by
  choose k _ hk using (Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg).1 hP
  have hmono : ∀ i j m, k i j ≤ m → 0 < (P ^ m) i j := by
    intro i j m hm
    induction m, hm using Nat.le_induction with
    | base => exact hk i j
    | succ m _ ih => exact Matrix.pow_succ_apply_pos_of_nonneg hP.nonneg ih (hdiag j)
  refine ⟨hP.nonneg, (univ : Finset (S × S)).sup (fun p => k p.1 p.2) + 1, Nat.succ_pos _,
    fun i j => hmono i j _ ?_⟩
  exact (le_sup (f := fun p : S × S => k p.1 p.2) (mem_univ (i, j))).trans (Nat.le_succ _)

end Matrix
