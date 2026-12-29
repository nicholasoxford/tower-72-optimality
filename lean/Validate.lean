import Data
namespace Tower
theorem input_count : inputs.length = 16 := by native_decide
theorem first_mem : inputs.head! ∈ inputs := by native_decide
theorem validated : inputs.all (fun w => decide (good w)) = true := by native_decide
theorem checked {w : Input} (hw : w ∈ inputs) : good w :=
  of_decide_eq_true (List.all_eq_true.mp validated w hw)
end Tower
