import Data
import FinishDFS
import Fast

namespace Tower

def frule (w : Input) : Rule := ⟨fastScore w, bound w⟩

theorem fast_computation :
    onlyWinners (frule inputs.head!) (inputs.map frule) = true := by native_decide
#print axioms fast_computation
end Tower
