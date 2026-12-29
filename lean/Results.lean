import Tower72
import Limit
import WindowMass
import WindowPrimal
import WindowReplay
import WindowSearch

/-! Second feasible weight and the first change of the optimum under relaxation. -/
namespace Tower
set_option maxHeartbeats 1200000

theorem switch_range : 1/4 < switch ∧ switch < 250010/1000000 := by
  constructor <;> linarith only [switch_bounds.1,switch_bounds.2]

theorem challenger_iff (x : ℝ) : AtLimit x challenger ↔ switch ≤ x := by
  constructor
  · intro h
    exact switch_required ((atLimit_iff _ _).mp h)
  · intro h
    exact relax h ((atLimit_iff _ _).mpr challenger_feasible)

theorem challenger_fails : ¬ Physical challenger := by
  exact fun h => switch_range.1.not_ge ((challenger_iff _).mp ((atQuarter _).mpr h))

theorem wFacts {d : D} (h : IsWinner d) : Physical d ∧ weight d = optimum :=
  (equality d).mpr h

theorem rFacts {d : D} (h : IsRunner d) : Physical d ∧ weight d = runnerMass := by
  rw [physical_iff,weight_eq]
  refine ⟨?_,runner_mass h⟩
  rcases h with rfl|rfl|rfl
  · exact runners_feasible.1
  · exact runners_feasible.2.1
  · exact runners_feasible.2.2

theorem tWeight : weight challenger = challengerMass := by
  rw [weight_eq, challenger_mass]

-- A single complete classification suffices throughout the window.
theorem in_window {d : D} {x : ℝ} (hx : x ≤ 250010/1000000)
    (hd : AtLimit x d) (hm : weight d ≤ 389458/1000) :
    IsWinner d ∨ IsRunner d ∨ d = challenger := by
  have hf := (atLimit_iff _ _).mp (relax hx hd)
  rw [weight_eq] at hm
  apply windowClass hf.1
  intro w hw
  simp only [Pass,windowRule,fastScore_eq]
  exact windowNecessary (allChecked hw) hf hm

theorem seven_iff (d : D) :
    AtLimit (250010/1000000) d ∧ weight d ≤ 389458/1000 ↔
    IsWinner d ∨ IsRunner d ∨ d = challenger := by
  have hw := mass_order.2.1.trans mass_order.2.2
  have lim : (1/4:ℝ) ≤ 250010/1000000 := by norm_num
  constructor
  · exact fun h => in_window le_rfl h.1 h.2
  · rintro (h|h|rfl)
    · exact ⟨relax lim ((atQuarter _).mpr (wFacts h).1), (wFacts h).2.le.trans hw.le⟩
    · exact ⟨relax lim ((atQuarter _).mpr (rFacts h).1), (rFacts h).2.le.trans mass_order.2.2.le⟩
    · exact ⟨(challenger_iff _).mpr switch_range.2.le,tWeight.le.trans (mass_order.1.trans hw).le⟩

theorem second_bound {d : D} (hd : Physical d) (hm : optimum < weight d) :
    runnerMass ≤ weight d := by
  by_contra! hl
  rcases in_window (by norm_num : (1/4:ℝ) ≤ 250010/1000000) ((atQuarter _).mpr hd)
      (hl.trans mass_order.2.2).le with h|h|rfl
  · exact hm.ne (wFacts h).2.symm
  · exact hl.ne (rFacts h).2
  · exact challenger_fails hd

theorem second_iff (d : D) :
    Physical d ∧ weight d = runnerMass ↔ d = runner 1 ∨ d = runner 2 ∨ d = runner 3 := by
  refine ⟨?_,fun h => rFacts h⟩
  rintro ⟨hd,hm⟩
  rcases in_window (by norm_num : (1/4:ℝ) ≤ 250010/1000000) ((atQuarter _).mpr hd)
      (hm.le.trans mass_order.2.2.le) with h|h|rfl
  · exact (mass_order.2.1.ne ((wFacts h).2.symm.trans hm)).elim
  · exact h
  · exact (challenger_fails hd).elim

theorem second_minimum :
    IsLeast {m : ℝ | optimum < m ∧ ∃ d : D, Physical d ∧ weight d = m} runnerMass := by
  constructor
  · exact ⟨mass_order.2.1,runner 1,(second_iff _).mpr (.inl rfl)⟩
  · rintro _ ⟨h,d,hd,rfl⟩
    exact second_bound hd h

-- This equivalence holds for every real limit, including beyond the window.
theorem first_change (x : ℝ) :
    (∃ d : D, AtLimit x d ∧ weight d < optimum) ↔ switch ≤ x := by
  constructor
  · rintro ⟨d,hd,hm⟩
    by_contra! hl
    rcases in_window (hl.trans switch_range.2).le hd
        (hm.trans (mass_order.2.1.trans mass_order.2.2)).le with h|h|rfl
    · exact hm.ne (wFacts h).2
    · exact (hm.trans mass_order.2.1).ne (rFacts h).2
    · exact hl.not_ge ((challenger_iff _).mp hd)
  · intro h
    exact ⟨challenger,(challenger_iff x).mpr h, tWeight.trans_lt mass_order.1⟩

theorem before_change {x : ℝ} (lo : 1/4 ≤ x) (hi : x < switch) :
    IsLeast {m : ℝ | ∃ d : D, AtLimit x d ∧ weight d = m} optimum ∧
    ∀ d : D, AtLimit x d ∧ weight d = optimum ↔ IsWinner d := by
  have wins {d : D} (h : IsWinner d) : AtLimit x d ∧ weight d = optimum :=
    ⟨relax lo ((atQuarter _).mpr (wFacts h).1),(wFacts h).2⟩
  refine ⟨⟨⟨win 1,wins (.inl rfl)⟩,?_⟩,?_⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact le_of_not_gt fun h => hi.not_ge ((first_change x).mp ⟨d,hd,h⟩)
  · intro d
    refine ⟨?_,wins⟩
    rintro ⟨hd,he⟩
    rcases in_window (hi.trans switch_range.2).le hd
        (he.le.trans (mass_order.2.1.trans mass_order.2.2).le) with h|h|rfl
    · exact h
    · exact (mass_order.2.1.ne (he.symm.trans (rFacts h).2)).elim
    · exact (hi.not_ge ((challenger_iff _).mp hd)).elim

theorem after_change {x : ℝ} (lo : switch ≤ x) (hi : x ≤ 250010/1000000) :
    IsLeast {m : ℝ | ∃ d : D, AtLimit x d ∧ weight d = m} challengerMass ∧
    ∀ d : D, AtLimit x d ∧ weight d = challengerMass ↔ d = challenger := by
  have best : AtLimit x challenger ∧ weight challenger = challengerMass :=
    ⟨(challenger_iff x).mpr lo,tWeight⟩
  have only {d : D} (hd : AtLimit x d) (hm : weight d ≤ challengerMass) : d = challenger := by
    have lt := hm.trans_lt mass_order.1
    rcases in_window hi hd (lt.trans (mass_order.2.1.trans mass_order.2.2)).le with h|h|h
    · exact (lt.ne (wFacts h).2).elim
    · exact ((lt.trans mass_order.2.1).ne (rFacts h).2).elim
    · exact h
  refine ⟨⟨⟨challenger,best⟩,?_⟩,?_⟩
  · rintro _ ⟨d,hd,rfl⟩
    by_contra! h
    exact h.ne ((congrArg weight (only hd h.le)).trans tWeight)
  · intro d
    exact ⟨fun h => only h.1 h.2.le,fun h => h.symm ▸ best⟩

#check second_minimum
#check second_iff
#check first_change
#check before_change
#check after_change
#check switch_bounds
#check mass_drop
#print axioms seven_iff
#print axioms second_minimum
#print axioms second_iff
#print axioms first_change
#print axioms before_change
#print axioms after_change
#print axioms mass_drop
#print axioms runner_mass_bounds
end Tower
