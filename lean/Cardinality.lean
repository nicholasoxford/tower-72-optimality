import Units
namespace Tower

-- A finite set specification of the legal designs. Its cardinality counts
-- distinct assignments even if an encoding were to contain repeats.
def assignments : Finset D := Fintype.piFinset (fun g : G => (dom g).toFinset)

theorem assignment_iff (d : D) : d ∈ assignments ↔ ∀ g : G, d g ∈ dom g := by
  simp only [assignments, Fintype.mem_piFinset,List.mem_toFinset]

theorem unique_options : ∀ g : G, (dom g).Nodup := by
  intro g
  have h := sizeCount.2.2
  unfold dom
  split
  · rw [List.nodup_flatMap]
    constructor
    · intro x _
      exact h.map (fun a b he => congrArg Prod.snd he)
    · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp h)
      intro x y hxy
      rw [Function.onFun,List.disjoint_left]
      intro o h₁ h₂
      obtain ⟨a,_,ha⟩ := List.mem_map.mp h₁
      obtain ⟨b,_,hb⟩ := List.mem_map.mp h₂
      exact hxy (congrArg Prod.fst (ha.trans hb.symm))
  · exact h.map (fun a b he => congrArg Prod.fst he)

theorem design_count : assignments.card = 79228162514264337593543950336 := by
  rw [assignments,Fintype.card_piFinset]
  simp only [fun g => List.toFinset_card_of_nodup (unique_options g)]
  exact sizeCount.1

theorem catalog_power : assignments.card = 64 ^ 16 :=
  design_count.trans (by decide)

#print axioms design_count
end Tower
