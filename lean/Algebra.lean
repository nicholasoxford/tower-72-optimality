import Cuts
open Finset
namespace Tower
set_option maxHeartbeats 1000000
theorem positiveK : ∀ g : G, (dom g).all (fun o =>
    decide (∀ b ∈ bars g, 0 < kl o b)) = true := by native_decide
theorem posEntry {g : G} {o : O} {b : Bar} (ho : o ∈ dom g) (hb : b ∈ bars g) :
    0 < kl o b := (of_decide_eq_true (List.all_eq_true.mp (positiveK g) o ho)) b hb
theorem scalar (l h y f : ℤ) (k x : ℝ) (pl : 0 < l) (lo : (l:ℝ) ≤ k) (hi : k ≤ (h:ℝ)) :
    2*(k*x + (f:ℝ))*(y:ℝ) - ((h*y^2 - ((-(f^2))/l):ℤ):ℝ) ≤
    k*x*x + 2*(f:ℝ)*x := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast pl
  have kp := lt_of_lt_of_le hp lo
  let z := -(f^2) / l
  have he : z*l ≤ -(f^2) := Int.ediv_mul_le _ pl.ne'
  have he' : (z:ℝ)*l ≤ -(f:ℝ)^2 := by exact_mod_cast he
  have hz : (z:ℝ) ≤ 0 := le_of_mul_le_mul_right (by nlinarith [sq_nonneg (f:ℝ)] : (z:ℝ)*l ≤ 0 * l) hp
  have hk := (mul_le_mul_of_nonpos_left lo hz).trans he'
  have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg (y:ℝ))
  change 2*(k*x + (f:ℝ))*(y:ℝ) - ((h*y^2-z:ℤ):ℝ) ≤ _
  push_cast
  apply le_of_mul_le_mul_left _ kp
  nlinarith only [hk, mul_le_mul_of_nonneg_left hm kp.le, sq_nonneg (k*(x-y)+f)]
theorem modeBasis : ∀ g h : G, h ≠ g → ∀ b ∈ bars g,
    extZ g b (fun j => mode h j 1 0 0) = 0 ∧
    extZ g b (fun j => mode h j 0 1 0) = 0 ∧
    extZ g b (fun j => mode h j 0 0 1) = 0 := by native_decide

theorem modeOther (g h : G) (hne : h ≠ g) (b : Bar) (hb : b ∈ bars g) (s a v : ℤ) :
    extZ g b (fun j => mode h j s a v) = 0 := by
  have eq : ∀ j, row g b j * mode h j s a v =
    row g b j * mode h j 1 0 0 * s + row g b j * mode h j 0 1 0 * a +
    row g b j * mode h j 0 0 1 * v := by
    intro j
    unfold mode
    dsimp only
    split_ifs <;> ring
  obtain ⟨hs,ha,hv⟩ := modeBasis g h hne b hb
  simp only [extZ] at *
  simp only [eq, sum_add_distrib, ← sum_mul, hs,ha,hv,zero_mul,zero_add]
end Tower
