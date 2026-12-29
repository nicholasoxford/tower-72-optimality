import Cuts
open Finset
namespace Tower
set_option maxHeartbeats 500000
theorem deflection {d : D} {u : J → ℝ} (h : Admissible d true u) :
    (∑ j : J, (gauge true j:ℝ)*u j) ≤ 50/3 := by
  have fact : ∀ j : J, gauge true j =
      (if j = 36 then 1 else 0) + (if j = 37 then 1 else 0) := by native_decide
  simp only [fact, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul,
     sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have hx := (abs_le.mp (h.2.2 36 (by decide) (by decide))).2
  have hy := (abs_le.mp (h.2.2 37 (by decide) (by decide))).2
  linarith only [hx,hy]

theorem compression {d : D} {u : J → ℝ} (h : Admissible d false u) :
    (∑ j : J, (gauge false j:ℝ)*u j) ≤ 20 := by
  have hp : posts.card = 4 := by decide +kernel
  have hz : ∀ b ∈ posts, n2 b = 1 := by decide +kernel
  have hx (b : Bar) (hb : b ∈ posts) : -strain roof b u ≤ 5 := by
    have hn := (abs_le.mp (h.2.1 roof b (mem_filter.mp hb).1)).1
    rw [hz b hb, Int.cast_one,mul_one] at hn
    exact neg_le.mpr hn
  simp only [gauge, Bool.false_eq_true, if_false, Int.cast_neg,Int.cast_sum,
    neg_mul, sum_mul, ← sum_neg_distrib]
  rw [sum_comm]
  calc
    _ ≤ ∑ _b ∈ posts, (5:ℝ) := by
      apply sum_le_sum; intro b hb
      simpa only [strain, sum_neg_distrib] using hx b hb
    _ = 20 := by norm_num [hp]
theorem responseLimit {d : D} {u : J → ℝ} {one : Bool} (h : Admissible d one u) :
    (∑ j : J, (output one j:ℝ)*((T:ℝ)*u j)) ≤ (limit one:ℝ) := by
  have e : (∑ j : J, (output one j:ℝ)*((T:ℝ)*u j)) =
      (unitK:ℝ)*T * ∑ j : J, (gauge one j:ℝ)*u j := by
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    simp only [output,Int.cast_mul]
    ring
  rw [e]
  have hp : 0 ≤ (unitK:ℝ)*T := by norm_num [unitK,T,Q]
  cases one with
  | false =>
    refine (mul_le_mul_of_nonneg_left (compression h) hp).trans ?_
    norm_num [limit,unitK,Q,T]
  | true =>
    refine (mul_le_mul_of_nonneg_left (deflection h) hp).trans ?_
    norm_num [limit,unitK,Q,T]
end Tower
