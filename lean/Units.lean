import Model
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace Tower
set_option maxHeartbeats 800000

-- Square length in grid units reconstructed from the two node positions.
def lengthSq (g : G) (b : Bar) : ℤ :=
  let (s,t) := ends g b
  ∑ i : Fin 3, (xyz t i.val - xyz s i.val)^2
theorem geometry : ∀ g : G, ∀ b ∈ bars g, lengthSq g b = n2 b ∧
    0 < n2 b ∧ (ends g b).1 < 20 ∧ (ends g b).2 < 20 := by native_decide
theorem barCount : (∑ g : G, (bars g).card) = 72 := by native_decide
theorem sizeCount : (∏ g : G, (dom g).length) = 79228162514264337593543950336 ∧
    catalog.length = 64 ∧ catalog.Nodup := by native_decide
noncomputable section
def inches (g : G) (b : Bar) : ℝ := 60 * Real.sqrt (lengthSq g b)
def area (o : O) (b : Bar) : ℝ := (if 4 ≤ b.val ∧ b.val < 12 then (o.2:ℝ) else o.1) / 1000
def weight (d : D) : ℝ := ∑ g : G, ∑ b ∈ bars g, (1/10:ℝ) * area (d g) b * inches g b
def extensionNumerator (g : G) (b : Bar) (v : J → ℝ) := 60 * strain g b v
def stress (g : G) (b : Bar) (v : J → ℝ) :=
  10000 * extensionNumerator g b v / inches g b ^ 2
def nodalForce (o : O) (g : G) (b : Bar) (v : J → ℝ) (j : J) :=
  10000 * area o b / inches g b ^ 3 * extensionNumerator g b v * (60 * (row g b j:ℝ))
def Meets (d : D) (one : Bool) (v : J → ℝ) : Prop :=
  (∀ j : J, (∑ g : G, ∑ b ∈ bars g, nodalForce (d g) g b v j) = 5 * (force one j:ℝ)) ∧
  (∀ g, ∀ b ∈ bars g, |stress g b v| ≤ 25) ∧
  (∀ j : J, 36 ≤ j.val → j.val % 3 ≠ 2 → |v j| ≤ 1/4)
def Physical (d : D) : Prop :=
  (∀ g, d g ∈ dom g) ∧ ∀ one : Bool, ∃ v, Meets d one v
def dispIn (u : J → ℝ) (j : J) := 3/100 * u j
theorem strainIn (g : G) (b : Bar) (u : J → ℝ) :
    extensionNumerator g b (dispIn u) = 60 * (3/100 * strain g b u) := by
  unfold extensionNumerator strain dispIn
  refine congrArg (fun x : ℝ => 60 * x) ?_
  rw [mul_sum]
  apply sum_congr rfl
  intros; ring
theorem lengthPow {g : G} {b : Bar} (hb : b ∈ bars g) :
    inches g b ^ 2 = 3600 * (n2 b:ℝ) := by
  have hp : (0:ℝ) < n2 b := by exact_mod_cast (geometry g b hb).2.1
  rw [inches,(geometry g b hb).1,mul_pow, Real.sq_sqrt hp.le]; norm_num
theorem stressIff {g : G} {b : Bar} (hb : b ∈ bars g) (u : J → ℝ) :
    |stress g b (dispIn u)| ≤ 25 ↔ |strain g b u| ≤ 5 * (n2 b:ℝ) := by
  have hp : (0:ℝ) < n2 b := by exact_mod_cast (geometry g b hb).2.1
  rw [stress,strainIn,lengthPow hb,abs_div,abs_of_pos (by positivity : (0:ℝ) < 3600 * n2 b),
    div_le_iff₀ (by positivity)]
  simp only [abs_mul, abs_div]
  norm_num
  constructor <;> intro h <;> linarith
theorem stiffPhys (o : O) (b : Bar) :
    stiff o b * (n2 b:ℝ) * Real.sqrt (n2 b) = 800000 * area o b := by
  have r5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have r2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have r8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2 * 2 by norm_num,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  have r4 : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  unfold stiff n2 area
  split_ifs <;> try omega
  all_goals norm_num [r8,r4]
  all_goals first | ring1 | linear_combination 160*(o.2:ℝ) * r5 | linear_combination 400*(o.1:ℝ) * r2
theorem nodalEq {g : G} {b : Bar} (hb : b ∈ bars g) (o : O) (u : J → ℝ) (j : J) :
    nodalForce o g b (dispIn u) j = (stiff o b * strain g b u * (row g b j:ℝ))/160000 := by
  have hp : (0:ℝ) < n2 b := by exact_mod_cast (geometry g b hb).2.1
  have hs := stiffPhys o b
  have hp' : 0 < Real.sqrt (n2 b) := Real.sqrt_pos.mpr hp
  rw [nodalForce, strainIn, pow_succ, lengthPow hb, inches, (geometry g b hb).1]
  field_simp
  linear_combination -360000 * strain g b u * (row g b j:ℝ) * hs

theorem meetsIff (d : D) (one : Bool) (u : J → ℝ) :
    Meets d one (dispIn u) ↔ Admissible d one u := by
  unfold Meets Admissible Equilibrium
  apply and_congr
  · apply forall_congr'
    intro j
    have e : (∑ g, ∑ b ∈ bars g, nodalForce (d g) g b (dispIn u) j) =
        (∑ g, ∑ b ∈ bars g, stiff (d g) b * strain g b u * (row g b j:ℝ))/160000 := by
      simp only [div_eq_mul_inv,sum_mul]
      exact sum_congr rfl (fun g _ => sum_congr rfl (fun b hb => by simpa only [div_eq_mul_inv] using nodalEq hb (d g) u j))
    rw [e, div_eq_iff (by norm_num : (160000:ℝ) ≠ 0)]
    rw [show 5 * (force one j:ℝ) * 160000 = 800000 * (force one j:ℝ) by ring]
  · apply and_congr
    · exact forall_congr' (fun g => forall_congr' (fun b => forall_congr' (fun hb => stressIff hb u)))
    · apply forall_congr'
      intro j
      apply forall_congr'; intro _
      apply forall_congr'; intro _
      rw [dispIn, abs_mul]
      norm_num
      constructor <;> intro h <;> linarith

theorem physical_iff (d : D) : Physical d ↔ Feasible d := by
  apply and_congr Iff.rfl
  apply forall_congr'
  intro one
  constructor
  · rintro ⟨v,h⟩
    let u := fun j => (100/3:ℝ)*v j
    have e : dispIn u = v := by funext j; unfold dispIn u; ring
    exact ⟨u,(meetsIff d one u).mp (e.symm ▸ h)⟩
  · rintro ⟨u,h⟩
    exact ⟨dispIn u,(meetsIff d one u).mpr h⟩
end
end Tower
