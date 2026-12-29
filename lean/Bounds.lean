import Cuts
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace Tower

private theorem rootBracket (t : ℝ) (n m : ℤ) (pos : 0 ≤ t) (tsq : t^2 = (n:ℝ))
    (p : 0 ≤ m) (h : m*m ≤ Q^2*n) (k : Q^2*n ≤ (m+1)*(m+1)) :
    (m:ℝ) ≤ Q*t ∧ (Q:ℝ)*t ≤ (m:ℝ)+1 := by
  have h' : (m:ℝ)*m ≤ (Q:ℝ)^2*(n:ℝ) := by exact_mod_cast h
  have k' : (Q:ℝ)^2*(n:ℝ) ≤ ((m:ℝ)+1)*(m+1) := by exact_mod_cast k
  have p' : (0:ℝ) ≤ m := by exact_mod_cast p
  have ts : ((Q:ℝ)*t)^2 = (Q:ℝ)^2*n := by rw [mul_pow,tsq]
  have qpos : (0:ℝ) ≤ Q := by norm_num [Q]
  have qt := mul_nonneg qpos pos
  constructor
  · by_contra! hlt
    nlinarith only [h',ts,mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+Q*t by linarith)]
  · by_contra! hlt
    nlinarith only [k',ts,mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+1+Q*t by linarith)]

private theorem twoBracket :
    (two:ℝ) ≤ Q * Real.sqrt 2 ∧ (Q:ℝ) * Real.sqrt 2 ≤ (two:ℝ)+1 :=
  rootBracket (Real.sqrt 2) 2 two (Real.sqrt_nonneg _) (by norm_num)
    (by decide) (by decide) (by decide)

private theorem fiveBracket :
    (five:ℝ) ≤ Q * Real.sqrt 5 ∧ (Q:ℝ) * Real.sqrt 5 ≤ (five:ℝ)+1 :=
  rootBracket (Real.sqrt 5) 5 five (Real.sqrt_nonneg _) (by norm_num)
    (by decide) (by decide) (by decide)

noncomputable def K (o : O) (b : Bar) : ℝ := (Q:ℝ)*stiff o b

theorem stiffnessBounds (o : O) (b : Bar) :
    (kl o b:ℝ) ≤ K o b ∧ K o b ≤ (ku o b:ℝ) := by
  unfold K kl ku stiff
  split_ifs <;> push_cast
  · constructor <;> exact le_of_eq (by ring)
  · have h : (0:ℝ) ≤ 32 * o.2 := by positivity
    constructor
    · linarith only [mul_le_mul_of_nonneg_left fiveBracket.1 h]
    · linarith only [mul_le_mul_of_nonneg_left fiveBracket.2 h]
  · constructor <;> exact le_of_eq (by ring)
  · have h : (0:ℝ) ≤ 25 * o.1 := by positivity
    constructor
    · linarith only [mul_le_mul_of_nonneg_left twoBracket.1 h]
    · linarith only [mul_le_mul_of_nonneg_left twoBracket.2 h]

private theorem massStep (d : D) : ((∑ g, mlo g (d g) : ℤ):ℝ) ≤ (Q:ℝ)*millipounds d := by
  unfold millipounds mlo
  push_cast
  simp only [Finset.sum_add_distrib,← Finset.sum_mul]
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
  linarith only [mul_le_mul_of_nonneg_left twoBracket.1 h₂, mul_le_mul_of_nonneg_left fiveBracket.1 h₅]

theorem massBound (d : D) (hm : mass d ≤ optimum) : ∑ g, mlo g (d g) ≤ mhi := by
  have qpos : (0:ℝ) ≤ Q := by norm_num [Q]
  unfold mass optimum at hm
  have h : (Q:ℝ)*millipounds d ≤ (mhi:ℝ) := by
    unfold mhi
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hm qpos, twoBracket.2, fiveBracket.2]
  exact_mod_cast (massStep d).trans h
end Tower
