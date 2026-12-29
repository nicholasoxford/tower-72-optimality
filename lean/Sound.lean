import Work
import Gauge
import Combine
namespace Tower
open Finset
set_option maxHeartbeats 600000

def loss (w : Input) (one : Bool) (d : D) (v : J → ℤ) (g : G) (b : Bar) : ℤ :=
  penalty (d g) b (extZ g b v) (dual w one g b)

theorem localIneq {w : Input} {one : Bool} {d : D} {u : J → ℝ}
    (v : J → ℤ) (g : G) (b : Bar) (ho : d g ∈ dom g) (hb : b ∈ bars g) :
    2 * (internal d u g b * strain g b (embed v)) +
      2 * (dual w one g b:ℝ) * strain g b (embed v) - (loss w one d v g b : ℝ) ≤
      internal d u g b * strain g b (scaled u) +
      2 * (dual w one g b:ℝ) * strain g b (scaled u) := by
  have hk := stiffnessBounds (d g) b
  rw [extension_z]
  have hs := scalar _ _ (extZ g b v) (dual w one g b)
    _ (strain g b (scaled u)) (posEntry ho hb) hk.1 hk.2
  rw [mul_add,add_mul,mul_assoc 2] at hs
  exact hs

theorem work_real (v : J → ℤ) (one : Bool) : (workZ one v:ℝ) =
    dotR (load one) (embed v) + dotR (output one) (embed v) := by
  simp only [workZ,dotR,embed,Int.cast_sum,Int.cast_mul,Int.cast_add,add_mul,sum_add_distrib]

theorem transfer (a b c e l t : ℝ)
    (h : 2*a + (b-a) - l ≤ c + (e-c)) (he : e ≤ t) : a + b - l ≤ t := by
  linarith only [h,he]

-- The measured response is bounded below by the work of ANY trial field
-- less an integer overestimate of its primal and complementary energies.
theorem lowerResponse {w : Input} {one : Bool} {d : D} {u : J → ℝ}
    (hd : ∀ g, d g ∈ dom g) (h : Admissible d one u) (bal : Balanced w one)
    (v : J → ℤ) :
    workZ one v - (∑ g, ∑ b ∈ bars g, loss w one d v g b) ≤ limit one := by
  have hs := sum_le_sum (s := (univ : Finset G)) fun g _ =>
    sum_le_sum (s := bars g) fun b hb =>
      localIneq (w := w) (one := one) (u := u) v g b (hd g) hb
  simp only [sum_sub_distrib,sum_add_distrib, ← mul_sum] at hs
  rw [fromEquilibrium h.1, fromBalance bal, fromEquilibrium h.1, fromBalance bal] at hs
  apply Int.cast_le (R := ℝ) |>.mp
  simp only [Int.cast_sub,Int.cast_sum,work_real]
  exact transfer _ _ _ _ _ _ hs (responseLimit h)

theorem componentBound {w : Input} {one : Bool} {d : D}
    (h : Feasible d) (hb : Balanced w one) :
    (∑ g, component w one g (d g)) ≤ budgetOf w one := by
  obtain ⟨u,hu⟩ := h.2 one
  have hl := lowerResponse h.1 hu hb (trial w one d)
  have eq : (∑ g, ∑ b ∈ bars g, loss w one d (trial w one d) g b) =
      ∑ g, ∑ b ∈ bars g, penalty (d g) b
        (extZ g b (fun j => baseV w one j + delta w one g (d g) j)) (dual w one g b) := by
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro b hbg
    unfold loss
    rw [localized hbg]
  rw [work_add,eq,add_sub_assoc] at hl
  simp only [component, sum_sub_distrib,budgetOf]
  exact le_sub_left_of_add_le hl

theorem necessary {w : Input} {d : D}
    (hw : good w) (hd : Feasible d) (hm : mass d ≤ optimum) :
    ∑ g, score w g (d g) ≤ bound w := by
  apply scoreBound w d hw hm
  intro one
  apply componentBound hd
  cases one
  · exact hw.2.2.2.2
  · exact hw.2.2.2.1
end Tower
