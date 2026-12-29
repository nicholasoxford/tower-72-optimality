import Window
import Validate
import Fast
import FinishDFS

namespace Tower

def lastCut : Input := (((include_str "extra_cut.txt").trim.splitOn " ").map String.toInt!).toArray
def allCuts := inputs ++ [lastCut]
def windowRule (w : Input) : Rule := ⟨fastScore w, wideBound w⟩
def seven : List (List O) :=
  [List.ofFn (win 1),List.ofFn (win 2),List.ofFn (win 3),
   List.ofFn (runner 1),List.ofFn (runner 2),List.ofFn (runner 3),List.ofFn challenger]
def IsWinner (d : D) : Prop := d = win 1 ∨ d = win 2 ∨ d = win 3
def IsRunner (d : D) : Prop := d = runner 1 ∨ d = runner 2 ∨ d = runner 3
theorem allChecked {w : Input} (hw : w ∈ allCuts) : good w := by
  simp only [allCuts,List.mem_append,List.mem_singleton] at hw
  rcases hw with h|rfl
  · exact checked h
  · exact (by native_decide : good lastCut)

theorem windowReplay :
    (runWithTrim dom (windowRule inputs.head!) (allCuts.map windowRule)).all seven.contains = true :=
  by native_decide

theorem windowClass {d : D} (hd : ∀ g, d g ∈ dom g)
    (hp : ∀ w ∈ allCuts, Pass (windowRule w) d) :
    IsWinner d ∨ IsRunner d ∨ d = challenger := by
  have first : inputs.head! ∈ allCuts := List.mem_append.mpr (.inl first_mem)
  have hs : ∀ r ∈ allCuts.map windowRule, Pass r d := by
    intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    exact hp w hw
  have hm : List.ofFn d ∈ seven :=
    List.contains_iff_mem.mp (List.all_eq_true.mp windowReplay _ (completeWithTrim _ _ _ d hd (hp _ first) hs))
  simp only [seven,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h|h|h|h
  · exact .inl (.inl (List.ofFn_injective h))
  · exact .inl (.inr (.inl (List.ofFn_injective h)))
  · exact .inl (.inr (.inr (List.ofFn_injective h)))
  · exact .inr (.inl (.inl (List.ofFn_injective h)))
  · exact .inr (.inl (.inr (.inl (List.ofFn_injective h))))
  · exact .inr (.inl (.inr (.inr (List.ofFn_injective h))))
  · exact .inr (.inr (List.ofFn_injective h))
#print axioms windowClass
end Tower
