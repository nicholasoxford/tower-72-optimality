import FastReplay
import Validate
import Sound
import Primal

namespace Tower
theorem feasiblePass {w : Input} {d : D} (hw : w ∈ inputs) (hd : Feasible d) (hm : mass d ≤ optimum) :
    Pass (frule w) d := by
  simp only [Pass,frule,fastScore_eq]
  exact necessary (checked hw) hd hm

theorem ranking (d : D) (hd : Feasible d) :
    optimum ≤ mass d ∧ (mass d = optimum ↔ d = win 1 ∨ d = win 2 ∨ d = win 3) := by
  apply rank_of_replay fast_computation _ d hd
  intro x hx hm
  refine ⟨feasiblePass first_mem hx hm, ?_⟩
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  exact feasiblePass hw hx hm

theorem no_lighter (d : D) (hd : Feasible d) :
    (130200 + 102288 * Real.sqrt 5 + 21504 * Real.sqrt 2) / 1000 ≤ mass d :=
  (ranking d hd).1

theorem distinct : win 1 ≠ win 2 ∧ win 1 ≠ win 3 ∧ win 2 ≠ win 3 := by
  exact ⟨fun h => (by decide : win 1 9 ≠ win 2 9) (congrFun h 9),
    fun h => (by decide : win 1 9 ≠ win 3 9) (congrFun h 9),
    fun h => (by decide : win 2 6 ≠ win 3 6) (congrFun h 6)⟩

theorem exactly_three (d : D) :
    Feasible d ∧ mass d = optimum ↔ d = win 1 ∨ d = win 2 ∨ d = win 3 := by
  constructor
  · exact fun ⟨h,e⟩ => (ranking d h).2.mp e
  · intro h
    refine ⟨?_, winner_mass h⟩
    rcases h with rfl|rfl|rfl
    · exact attained
    · exact attained₂
    · exact attained₃

#print axioms no_lighter
#print axioms exactly_three
end Tower
