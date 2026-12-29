import Search

/-! The final transition from the replay to a statement about real mass.
The executable check only has to show that every surviving list belongs
to the three named assignments. Existence is checked separately. -/
namespace Tower

def winningLists : List (List O) :=
  [List.ofFn (win 1), List.ofFn (win 2), List.ofFn (win 3)]

def onlyWinners (r : Rule) (rules : List Rule) : Bool :=
  (runWithTrim dom r rules).all winningLists.contains

theorem replay_classifies {r : Rule} {rules : List Rule} {d : D}
    (replay : onlyWinners r rules = true) (hd : ∀ g, d g ∈ dom g)
    (h0 : Pass r d) (hr : ∀ s ∈ rules, Pass s d) :
    d = win 1 ∨ d = win 2 ∨ d = win 3 := by
  have hx := completeWithTrim dom r rules d hd h0 hr
  have hm : List.ofFn d ∈ winningLists :=
    List.contains_iff_mem.mp (List.all_eq_true.mp replay _ hx)
  simp only [winningLists,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with ha | hb | hc
  · exact .inl (List.ofFn_injective ha)
  · exact .inr (.inl (List.ofFn_injective hb))
  · exact .inr (.inr (List.ofFn_injective hc))

theorem winner_mass {d : D} (h : d = win 1 ∨ d = win 2 ∨ d = win 3) :
    mass d = optimum := by
  have sums : (∑ g : G, ma g (d g)) = 130200 ∧
      (∑ g : G, mb g (d g)) = 102288 ∧ (∑ g : G, mc g (d g)) = 21504 := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  unfold mass millipounds optimum
  rw [sums.1,sums.2.1,sums.2.2]
  norm_num

theorem rank_of_replay {r : Rule} {rules : List Rule}
    (replay : onlyWinners r rules = true)
    (sound : ∀ d, Feasible d → mass d ≤ optimum →
      Pass r d ∧ ∀ s ∈ rules, Pass s d)
    (d : D) (hd : Feasible d) :
    optimum ≤ mass d ∧ (mass d = optimum ↔ d = win 1 ∨ d = win 2 ∨ d = win 3) := by
  have classify (hle : mass d ≤ optimum) := replay_classifies replay hd.1
    (sound d hd hle).1 (sound d hd hle).2
  constructor
  · rcases le_total optimum (mass d) with h | h
    · exact h
    · exact (winner_mass (classify h)).symm.le
  · exact ⟨fun h => classify h.le, winner_mass⟩

end Tower
