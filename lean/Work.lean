import Algebra
open Finset
namespace Tower
set_option maxHeartbeats 300000
def trial (w : Input) (one : Bool) (d : D) (j : J) : ℤ :=
  baseV w one j + ∑ g : G, delta w one g (d g) j

theorem localized {g : G} {b : Bar} (hb : b ∈ bars g) (w : Input) (one : Bool) (d : D) :
    extZ g b (trial w one d) =
    extZ g b (fun j => baseV w one j + delta w one g (d g) j) := by
  have vanish (h : G) (hne : h ≠ g) : extZ g b (delta w one h (d h)) = 0 := by
    unfold delta
    split
    · simp [extZ]
    · exact modeOther g h hne b hb _ _ _
  simp only [extZ, trial, mul_add, mul_sum, sum_add_distrib]
  refine congrArg (fun z : ℤ => _ + z) ?_
  rw [sum_comm]
  exact sum_eq_single g (fun h _ hn => vanish h hn) (by simp)
theorem work_add (w : Input) (one : Bool) (d : D) :
    workZ one (trial w one d) = workZ one (baseV w one) +
    ∑ g : G, workZ one (delta w one g (d g)) := by
  simp only [workZ, trial, mul_add, mul_sum, sum_add_distrib]
  refine congrArg (fun z : ℤ => _ + z) ?_
  exact sum_comm
noncomputable def dotR (f : J → ℤ) (u : J → ℝ) : ℝ := ∑ j, (f j:ℝ)*u j
noncomputable def scaled (u : J → ℝ) (j : J) := (T:ℝ)*u j
noncomputable def embed (v : J → ℤ) (j : J) := (v j:ℝ)
theorem extension_z (g : G) (b : Bar) (v : J → ℤ) :
    strain g b (embed v) = (extZ g b v:ℝ) := by
  simp only [strain, embed, extZ, Int.cast_sum, Int.cast_mul]
theorem extension_s (g : G) (b : Bar) (u : J → ℝ) :
    strain g b (scaled u) = (T:ℝ) * strain g b u := by
  unfold strain scaled
  rw [mul_sum]; apply sum_congr rfl; intros; ring

theorem virtual (p : G → Bar → ℝ) (f : J → ℤ)
    (h : ∀ j : J, (∑ g : G, ∑ b ∈ bars g, p g b * (row g b j:ℝ)) = (f j:ℝ))
    (v : J → ℝ) :
    (∑ g : G, ∑ b ∈ bars g, p g b * strain g b v) = dotR f v := by
  simp only [strain,dotR, ← h, mul_sum, sum_mul, ← mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun g _ => sum_comm)

noncomputable def internal (d : D) (u : J → ℝ) (g : G) (b : Bar) : ℝ :=
  ((Q:ℝ)*stiff (d g) b) * strain g b (scaled u)

theorem fromEquilibrium {d : D} {one : Bool} {u : J → ℝ}
    (h : Equilibrium d one u) (v : J → ℝ) :
    (∑ g : G, ∑ b ∈ bars g, internal d u g b * strain g b v) = dotR (load one) v := by
  apply virtual
  intro j
  simp only [load,unitK,Int.cast_mul,Int.cast_ofNat,internal,extension_s]
  calc
    _ = (Q:ℝ)*T * ∑ g : G, ∑ b ∈ bars g, stiff (d g) b * strain g b u * (row g b j : ℝ) := by
      simp only [mul_sum]
      apply sum_congr rfl; intro g _
      apply sum_congr rfl; intro b _
      ring
    _ = _ := by rw [h j]; ring

theorem fromBalance {w : Input} {one : Bool} (hb : Balanced w one) (v : J → ℝ) :
    (∑ g : G, ∑ b ∈ bars g, 2*(dual w one g b:ℝ)*strain g b v) =
      dotR (output one) v - dotR (load one) v := by
  let f := fun j => output one j - load one j
  have h : ∀ j : J, (∑ g : G, ∑ b ∈ bars g, 2*(dual w one g b:ℝ)*(row g b j:ℝ)) = (f j:ℝ) := by
    intro j
    unfold f
    rw [← hb j]
    push_cast
    simp only [mul_sum,mul_assoc]
  rw [virtual (fun g b => 2*(dual w one g b:ℝ)) f h v]
  simp only [dotR, f, Int.cast_sub, sub_mul, sum_sub_distrib]
end Tower
