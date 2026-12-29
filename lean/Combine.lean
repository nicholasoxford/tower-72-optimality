import Bounds

open Finset
namespace Tower

/- Integer lower rounding preserves an inequality when each summand
is rounded down separately and the right hand side is rounded once. -/
theorem floorSum (cost : G → ℤ) (cap : ℤ) (h : ∑ g, cost g ≤ cap) :
    ∑ g, cost g / radix ≤ cap / radix := by
  have hp : 0 < radix := by decide
  apply (Int.le_ediv_iff_mul_le hp).mpr
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun g _ => Int.ediv_mul_le (cost g) hp.ne')).trans h

/- The nonnegative weights combine a mass bound with independently
certified response inequalities for the two physical load cases. -/
theorem scoreBound (w : Input) (d : D) (hw : good w) (hm : mass d ≤ optimum)
    (h : ∀ one, (∑ g, component w one g (d g)) ≤ budgetOf w one) :
    ∑ g, score w g (d g) ≤ bound w := by
  apply floorSum (fun g => raw w g (d g)) (ceiling w)
  unfold raw ceiling
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (massBound d hm)
      (mul_nonneg hw.1 (by decide : 0 ≤ factor)))
      (mul_le_mul_of_nonneg_left (h true) hw.2.1))
    (mul_le_mul_of_nonneg_left (h false) hw.2.2.1)

end Tower
