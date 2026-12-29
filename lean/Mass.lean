import Units
open Finset
namespace Tower
def ca (b : Bar) : ℤ := if b.val < 4 then 6 else if b.val < 12 then 0 else if b.val < 16 then 12 else 0
def cb (b : Bar) : ℤ := if 4 ≤ b.val ∧ b.val < 12 then 6 else 0
def cc (b : Bar) : ℤ := if 16 ≤ b.val then 12 else 0

theorem section_totals : ∀ g : G,
    (∑ b ∈ bars g, ca b) = (if g.val % 3 = 0 then 24 else if g.val % 3 = 1 then 48 else 0) ∧
    (∑ b ∈ bars g, cb b) = (if g.val % 3 = 0 then 48 else 0) ∧
    (∑ b ∈ bars g, cc b) = (if g.val % 3 = 2 then 24 else 0) := by native_decide

theorem piece {g : G} {b : Bar} (hb : b ∈ bars g) (o : O) :
    (1/10:ℝ)*area o b*inches g b =
      ((ca b:ℝ)*o.1 + (cb b:ℝ)*o.2*Real.sqrt 5 + (cc b:ℝ)*o.1*Real.sqrt 2)*(1000:ℝ)⁻¹ := by
  have r8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2 * 2 by norm_num,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  have r4 : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [inches,(geometry g b hb).1]
  unfold area n2 ca cb cc
  split_ifs <;> try omega
  all_goals norm_num [r4,r8]; ring

theorem groupWeight (g : G) (o : O) :
    (∑ b ∈ bars g, (1/10:ℝ)*area o b*inches g b) =
     ((ma g o:ℝ) + (mb g o:ℝ)*Real.sqrt 5 + (mc g o:ℝ)*Real.sqrt 2)*(1000:ℝ)⁻¹ := by
  obtain ⟨h1,h2,h3⟩ := section_totals g
  rw [sum_congr rfl (fun b hb => piece (g:=g) (b:=b) hb o)]
  simp only [← sum_mul, sum_add_distrib, ← Int.cast_sum,h1,h2,h3]
  unfold ma mb mc
  have cases : g.val % 3 = 0 ∨ g.val % 3 = 1 ∨ g.val % 3 = 2 := by omega
  rcases cases with h|h|h <;> norm_num [h]
theorem weight_eq (d : D) : weight d = mass d := by
  simp only [weight,groupWeight]
  simp only [← sum_mul,sum_add_distrib,← Int.cast_sum,
    mass,millipounds,div_eq_mul_inv]
end Tower
