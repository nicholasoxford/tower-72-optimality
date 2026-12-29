import Window
import Sound
namespace Tower
open Finset
set_option maxHeartbeats 700000

/- The wider classification uses the same per-choice scores. This module
changes only the aggregate mass and displacement thresholds. -/
private theorem windowMass (d : D) (hm : mass d ≤ 389458/1000) :
    ∑ g, mlo g (d g) ≤ 389458 * Q := by
  -- The lower root bounds follow also from the two diagonal stiffness bounds.
  have h5 := (stiffnessBounds (1,1) 4).1
  have h2 := (stiffnessBounds (1,1) 16).1
  norm_num [kl, K, stiff] at h5 h2
  have h₅ : (0:ℝ) ≤ ∑ g, (mb g (d g):ℝ) := by
    apply Finset.sum_nonneg
    intro g _
    unfold mb
    split <;> push_cast <;> positivity
  have h₂ : (0:ℝ) ≤ ∑ g, (mc g (d g):ℝ) := by
    apply Finset.sum_nonneg
    intro g _
    unfold mc
    split <;> push_cast <;> positivity
  have qpos : (0:ℝ) ≤ Q := by norm_num [Q]
  have cap : millipounds d ≤ 389458 := by unfold mass at hm; linarith
  apply Int.cast_le (R := ℝ) |>.mp
  unfold mlo
  unfold millipounds at cap
  push_cast at cap ⊢
  simp only [Finset.sum_add_distrib,← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_left h5 h₅, mul_le_mul_of_nonneg_left h2 h₂,
    mul_le_mul_of_nonneg_left cap qpos]

private def ceilingResponse (one : Bool) : ℤ :=
  if one then unitK * 5000200000 else limit false

private theorem windowResponse {d : D} {u : J → ℝ} {one : Bool}
    (h : weakAdm (250010/1000000) d one u) :
    dotR (output one) (scaled u) ≤ (ceilingResponse one:ℝ) := by
  have e : dotR (output one) (scaled u) =
      (unitK:ℝ)*T * ∑ j : J, (gauge one j:ℝ)*u j := by
    unfold dotR scaled
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    simp only [output,Int.cast_mul]
    ring
  rw [e]
  have hp : 0 ≤ (unitK:ℝ)*T := by norm_num [unitK,T,Q]
  cases one with
  | false =>
    have hp4 : posts.card = 4 := by decide +kernel
    have hz : ∀ b ∈ posts, n2 b = 1 := by decide +kernel
    have hx (b : Bar) (hb : b ∈ posts) : -strain roof b u ≤ 5 := by
      have hn := (abs_le.mp (h.2.1 roof b (mem_filter.mp hb).1)).1
      rw [hz b hb, Int.cast_one,mul_one] at hn
      exact neg_le.mpr hn
    have hr : (∑ j : J, (gauge false j:ℝ)*u j) ≤ 20 := by
      simp only [gauge, Bool.false_eq_true, if_false, Int.cast_neg,Int.cast_sum,
        neg_mul, sum_mul, ← sum_neg_distrib]
      rw [sum_comm]
      calc
        _ ≤ ∑ _b ∈ posts, (5:ℝ) := by
          apply sum_le_sum; intro b hb
          simpa only [strain, sum_neg_distrib] using hx b hb
        _ = 20 := by norm_num [hp4]
    refine (mul_le_mul_of_nonneg_left hr hp).trans ?_
    norm_num [ceilingResponse,limit,unitK,Q,T]
  | true =>
    have fact : ∀ j : J, gauge true j =
        (if j = 36 then 1 else 0) + (if j = 37 then 1 else 0) := by decide +kernel
    have hr : (∑ j : J, (gauge true j:ℝ)*u j) ≤ 2*(100/3)*(250010/1000000) := by
      simp only [fact, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul,
        sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      have hx := (abs_le.mp (h.2.2 36 (by decide) (by decide))).2
      have hy := (abs_le.mp (h.2.2 37 (by decide) (by decide))).2
      linarith only [hx,hy]
    refine (mul_le_mul_of_nonneg_left hr hp).trans ?_
    norm_num [ceilingResponse,unitK,Q,T]

private theorem windowComponent {w : Input} {one : Bool} {d : D}
    (h : weakFeas (250010/1000000) d) (hb : Balanced w one) :
    (∑ g, component w one g (d g)) ≤ ceilingResponse one - workZ one (baseV w one) := by
  obtain ⟨u,hu⟩ := h.2 one
  let v := trial w one d
  have hl : workZ one v - (∑ g, ∑ b ∈ bars g, loss w one d v g b) ≤ ceilingResponse one := by
    have hs := sum_le_sum (s := (univ : Finset G)) fun g _ =>
      sum_le_sum (s := bars g) fun b hbg =>
        localIneq (w := w) (one := one) (u := u) v g b (h.1 g) hbg
    simp only [sum_sub_distrib,sum_add_distrib, ← mul_sum] at hs
    rw [fromEquilibrium hu.1, fromBalance hb, fromEquilibrium hu.1, fromBalance hb] at hs
    apply Int.cast_le (R := ℝ) |>.mp
    simp only [Int.cast_sub,Int.cast_sum,work_real]
    exact transfer _ _ _ _ _ _ hs (windowResponse hu)
  have eq : (∑ g, ∑ b ∈ bars g, loss w one d (trial w one d) g b) =
      ∑ g, ∑ b ∈ bars g, penalty (d g) b
        (extZ g b (fun j => baseV w one j + delta w one g (d g) j)) (dual w one g b) := by
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro b hbg
    unfold loss
    rw [localized hbg]
  unfold v at hl
  rw [work_add,eq,add_sub_assoc] at hl
  simp only [component, sum_sub_distrib]
  exact le_sub_left_of_add_le hl

theorem windowNecessary {w : Input} {d : D} (hw : good w)
    (hd : weakFeas (250010/1000000) d) (hm : mass d ≤ 389458/1000) :
    (∑ g, score w g (d g)) ≤ wideBound w := by
  unfold wideBound
  apply floorSum (fun g => raw w g (d g))
  unfold raw
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (windowMass d hm)
      (mul_nonneg hw.1 (by decide : 0 ≤ factor)))
      (mul_le_mul_of_nonneg_left (windowComponent hd hw.2.2.2.1) hw.2.1))
    (mul_le_mul_of_nonneg_left (windowComponent hd hw.2.2.2.2) hw.2.2.1)

end Tower
