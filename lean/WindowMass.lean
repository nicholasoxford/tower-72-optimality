import Window

namespace Tower

noncomputable def runnerMass : ℝ :=
  (129000 + 102288 * Real.sqrt 5 + 22440 * Real.sqrt 2) / 1000

noncomputable def challengerMass : ℝ :=
  (129936 + 102288 * Real.sqrt 5 + 21504 * Real.sqrt 2) / 1000

theorem runner_mass {d : D} (h : d = runner 1 ∨ d = runner 2 ∨ d = runner 3) :
    mass d = runnerMass := by
  have sums : (∑ g : G, ma g (d g)) = 129000 ∧
      (∑ g : G, mb g (d g)) = 102288 ∧ (∑ g : G, mc g (d g)) = 22440 := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  unfold mass millipounds runnerMass
  rw [sums.1, sums.2.1, sums.2.2]
  norm_num

theorem challenger_mass : mass challenger = challengerMass := by
  have sums : (∑ g : G, ma g (challenger g)) = 129936 ∧
      (∑ g : G, mb g (challenger g)) = 102288 ∧
      (∑ g : G, mc g (challenger g)) = 21504 := by decide +kernel
  unfold mass millipounds challengerMass
  rw [sums.1, sums.2.1, sums.2.2]
  norm_num

theorem runner_distinct :
    runner 1 ≠ runner 2 ∧ runner 1 ≠ runner 3 ∧ runner 2 ≠ runner 3 := by
  exact ⟨fun h => (by decide : runner 1 9 ≠ runner 2 9) (congrFun h 9),
    fun h => (by decide : runner 1 9 ≠ runner 3 9) (congrFun h 9),
    fun h => (by decide : runner 2 6 ≠ runner 3 6) (congrFun h 6)⟩

theorem mass_drop : optimum - challengerMass = 264/1000 := by
  unfold optimum challengerMass
  ring

private theorem sqrt_two_interval :
    14142135623730950/10000000000000000 < Real.sqrt 2 ∧
    Real.sqrt 2 < 14142135623730951/10000000000000000 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private theorem sqrt_five_interval :
    22360679774997896/10000000000000000 < Real.sqrt 5 ∧
    Real.sqrt 5 < 22360679774997897/10000000000000000 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem runner_mass_bounds :
    389457873622150/1000000000000 < runnerMass ∧
    runnerMass < 389457873622151/1000000000000 := by
  unfold runnerMass
  constructor
  · linarith only [sqrt_two_interval.1, sqrt_five_interval.1]
  · linarith only [sqrt_two_interval.2, sqrt_five_interval.2]

theorem mass_order :
    challengerMass < optimum ∧ optimum < runnerMass ∧ runnerMass < 389458/1000 := by
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mass_drop]
  · unfold optimum runnerMass
    linarith only [sqrt_two_interval.1]
  · linarith only [runner_mass_bounds.2]

end Tower
