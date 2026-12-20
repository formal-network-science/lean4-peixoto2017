module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! # Factorials, multinomial coefficients and multiset coefficients

Facts about natural numbers: `((n k)) > 0` for `n > 0`, and `1/((n m))` as a ratio of factorials;
the method of types, the bounds
`(∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i} ≤ (∑ f)^{∑ f} ≤ T (∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i}` with `T` the number of
types, from `n! n^m ≤ m! n^n`, and `((B N)) ≤ (N + 1)^{B - 1}`; the positivity of `n^n`, `n‼` and
`n(n + 1)/2`; `σ(σ + 1)/2` as a real number; and `L² ≤ 4 ⋅ 2^L`. -/

@[expose] public section

open Finset
open scoped Nat

namespace Nat

/-- `((n k)) > 0` for `n > 0`. -/
theorem multichoose_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Nat.multichoose n k := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- `n! n^m ≤ m! n^n` for all natural numbers `n` and `m`, that is `n^m/m! ≤ n^n/n!`: the terms
of the exponential series of `e^n` are largest at `m = n`. -/
theorem factorial_mul_pow_le_factorial_mul_pow (n m : ℕ) : n ! * n ^ m ≤ m ! * n ^ n := by
  rcases le_total n m with h | h
  · -- `n! n^{m - n} ≤ n! (n + 1)^{m - n} ≤ m!`
    have h1 := Nat.factorial_mul_pow_le_factorial (m := n) (n := m - n)
    rw [Nat.add_sub_cancel' h] at h1
    calc n ! * n ^ m = n ! * n ^ (m - n) * n ^ n := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ n ! * (n + 1) ^ (m - n) * n ^ n := by gcongr; omega
      _ ≤ m ! * n ^ n := by gcongr
  · -- `n! = m! n(n - 1)⋯(m + 1) ≤ m! n^{n - m}`
    have h1 := Nat.factorial_mul_descFactorial (n := n) (k := n - m) (Nat.sub_le n m)
    rw [Nat.sub_sub_self h] at h1
    calc n ! * n ^ m = m ! * n.descFactorial (n - m) * n ^ m := by rw [h1]
      _ ≤ m ! * n ^ (n - m) * n ^ m := by gcongr; exact Nat.descFactorial_le_pow _ _
      _ = m ! * n ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- **The method of types**, upper bound: `(∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i} ≤ (∑ f)^{∑ f}`, the term
`k = f` of the multinomial expansion of `(∑_i f_i)^{∑ f}`. -/
theorem multinomial_mul_prod_pow_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) :
    Nat.multinomial s f * ∏ i ∈ s, f i ^ f i ≤ (∑ i ∈ s, f i) ^ ∑ i ∈ s, f i := by
  set S := ∑ i ∈ s, f i
  set g : ι → ℕ := fun i => if i ∈ s then f i else 0 with hg
  have hgs : ∀ i ∈ s, g i = f i := fun i hi => by simp [hg, hi]
  have hmt := Finset.sum_pow_eq_sum_piAntidiag s f S
  simp only [Nat.cast_id] at hmt
  have hmem : g ∈ piAntidiag s S := by
    rw [mem_piAntidiag, sum_congr rfl hgs]
    refine ⟨rfl, fun i hi => ?_⟩
    by_contra h
    exact hi (by simp [hg, h])
  rw [hmt]
  convert single_le_sum (f := fun k => Nat.multinomial s k * ∏ i ∈ s, f i ^ k i)
    (fun _ _ => Nat.zero_le _) hmem using 1
  rw [Nat.multinomial_congr hgs]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [hgs i hi]

/-- **The method of types**, lower bound: `(∑ f)^{∑ f} ≤ T ⋅ (∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i}`, where
`T` is the number of types (the functions on `s` with the same sum): every term of the
multinomial expansion of `(∑_i f_i)^{∑ f}` is at most the term `k = f`
(`Nat.factorial_mul_pow_le_factorial_mul_pow`). -/
theorem pow_le_card_piAntidiag_mul_multinomial {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ ∑ i ∈ s, f i ≤
      #(piAntidiag s (∑ i ∈ s, f i)) * (Nat.multinomial s f * ∏ i ∈ s, f i ^ f i) := by
  set S := ∑ i ∈ s, f i
  rw [Finset.sum_pow_eq_sum_piAntidiag s f S, ← smul_eq_mul]
  simp only [Nat.cast_id]
  refine sum_le_card_nsmul _ _ _ fun k hk => ?_
  have hkS : ∑ i ∈ s, k i = S := (mem_piAntidiag.1 hk).1
  have hpos : 0 < (∏ i ∈ s, (k i)!) * ∏ i ∈ s, (f i)! := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hk := Nat.multinomial_spec s k
  have hf := Nat.multinomial_spec s f
  rw [hkS] at hk
  calc (Nat.multinomial s k * ∏ i ∈ s, f i ^ k i) * ((∏ i ∈ s, (k i)!) * ∏ i ∈ s, (f i)!)
      = ((∏ i ∈ s, (k i)!) * Nat.multinomial s k) * ∏ i ∈ s, ((f i)! * f i ^ k i) := by
        rw [prod_mul_distrib]; ring
    _ ≤ ((∏ i ∈ s, (k i)!) * Nat.multinomial s k) * ∏ i ∈ s, ((k i)! * f i ^ f i) := by
        exact Nat.mul_le_mul_left _ (prod_le_prod₀ (fun i _ => Nat.zero_le _)
          fun i _ => Nat.factorial_mul_pow_le_factorial_mul_pow (f i) (k i))
    _ = (Nat.multinomial s f * ∏ i ∈ s, f i ^ f i) * ((∏ i ∈ s, (k i)!) * ∏ i ∈ s, (f i)!) := by
        rw [hk, ← hf, prod_mul_distrib]; ring

/-- The number of types: `((B N)) ≤ (N + 1)^{B - 1}` for `B ≥ 1`, since
`((B N)) = C(N + B - 1, B - 1) = ∏_{j=1}^{B-1} (N + j)/j` and `(N + j)/j ≤ N + 1`. -/
theorem multichoose_le_succ_pow {B : ℕ} (hB : 1 ≤ B) (N : ℕ) :
    Nat.multichoose B N ≤ (N + 1) ^ (B - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, B = c + 1 := ⟨B - 1, by omega⟩
  rw [Nat.multichoose_eq, show c + 1 + N - 1 = N + c by omega, Nat.add_sub_cancel,
    Nat.choose_symm_add]
  induction c with
  | zero => simp
  | succ c ih =>
    have h := Nat.add_one_mul_choose_eq (N + c) c
    refine Nat.le_of_mul_le_mul_right (c := c + 1) ?_ (Nat.succ_pos c)
    rw [show N + (c + 1) = N + c + 1 by ring, ← h, pow_succ]
    calc (N + c + 1) * (N + c).choose c ≤ (N + c + 1) * (N + 1) ^ c := by
          gcongr; exact ih (by omega)
      _ ≤ (N + 1) ^ c * (N + 1) * (c + 1) := by
        rw [mul_comm (N + c + 1), mul_assoc]
        gcongr
        nlinarith

/-- The natural number `σ(σ+1)/2` as a real number is `σ(σ+1)/2`. -/
theorem cast_mul_succ_div_two (σ : ℕ) :
    (((σ * (σ + 1) / 2 : ℕ)) : ℝ) = (σ : ℝ) * (σ + 1) / 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self σ)) two_ne_zero]
  push_cast
  ring

/-- `L² ≤ 4 ⋅ 2^L`. -/
theorem cast_sq_le_four_mul_two_pow (L : ℕ) : (L : ℝ) ^ 2 ≤ 4 * 2 ^ L := by
  have h : L ^ 2 ≤ 4 * 2 ^ L := by
    induction L with
    | zero => norm_num
    | succ L ih =>
      have := Nat.lt_two_pow_self (n := L)
      have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := _root_.pow_succ' 2 L
      nlinarith
  exact_mod_cast h

/-- `1/((n m)) = m! (n - 1)!/(m + n - 1)!` for `n > 0`. -/
theorem cast_multichoose_inv {n m : ℕ} (hn : 0 < n) :
    ((Nat.multichoose n m : ℕ) : ℝ)⁻¹ = (m ! : ℝ) * ((n - 1)! / ((m + n - 1)! : ℝ)) := by
  rw [Nat.multichoose_eq, Nat.cast_choose ℝ (by omega : m ≤ n + m - 1),
    show n + m - 1 - m = n - 1 by omega, show n + m - 1 = m + n - 1 by omega]
  field_simp

/-- On a set of at most one element, `(∑ k)! = ∏ k!`. -/
theorem cast_factorial_sum_of_card_le_one {N : ℕ} (k : Fin N → ℕ) {s : Finset (Fin N)}
    (hs : #s ≤ 1) :
    (((∑ i ∈ s, k i)! : ℕ) : ℝ) = ∏ i ∈ s, ((k i)! : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx => card_le_one.mp hs x hx a ha⟩]
    simp

/-- `n^n > 0` in `ℝ` for every natural `n` (`0^0 = 1`). -/
theorem cast_pow_self_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · positivity

/-- `n‼ > 0` in `ℝ`. -/
theorem cast_doubleFactorial_pos (n : ℕ) : (0 : ℝ) < ((n‼ : ℕ) : ℝ) := by
  exact_mod_cast Nat.doubleFactorial_pos n

/-- `n(n + 1)/2 > 0` for `n > 0`. -/
theorem mul_succ_div_two_pos {n : ℕ} (hn : 0 < n) : 0 < n * (n + 1) / 2 :=
  Nat.div_pos (Nat.mul_le_mul hn (by omega : 2 ≤ n + 1)) two_pos

end Nat
