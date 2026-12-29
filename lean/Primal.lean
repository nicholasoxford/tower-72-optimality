import PrimalCore

namespace Tower
namespace Primal

-- For each of W1, W2, W3 in order, load I then load II. Each line consists
-- of a denominator and 48 quadruples in the basis 1, √2, √5, √2√5.
def raw := include_str "witnesses.txt"

def candidate (i : Nat) (one : Bool) : VectorData :=
  let j := 2*(i-1) + (if one then 0 else 1)
  let xs := (((raw.trim.splitOn "\n")[j]!.splitOn " ").map String.toInt!).toArray
  ⟨xs[0]!, fun k =>
    ⟨xs[4*k.val+1]!,xs[4*k.val+2]!,xs[4*k.val+3]!,xs[4*k.val+4]!⟩⟩

-- Caching influences speed only. The conditions include exact force identities
-- checked separately for every member and every free coordinate.
@[noinline] def table (v : VectorData) (d : D) : Array (Array Quad) :=
  Array.ofFn (fun g => Array.ofFn (fun b => intens v d g b))
@[noinline] def readCell (mat : Array (Array Quad)) (g : G) (b : Bar) :=
  (mat[g.val]!)[b.val]!

def Test (i : Nat) : Prop :=
    (∀ g : G, win i g ∈ dom g) ∧
    ∀ one : Bool, Conditions (win i) one (candidate i one) (readCell (table (candidate i one) (win i)))
instance (i : Nat) : Decidable (Test i) := by unfold Test; infer_instance

theorem valid {i : Nat} (h : Test i) : Feasible (win i) :=
  ⟨h.1, fun one => ⟨_, sound (h.2 one)⟩⟩

theorem cert : Test 1 ∧ Test 2 ∧ Test 3 := by native_decide

end Primal

theorem attained : Feasible (win 1) := Primal.valid Primal.cert.1
theorem attained₂ : Feasible (win 2) := Primal.valid Primal.cert.2.1
theorem attained₃ : Feasible (win 3) := Primal.valid Primal.cert.2.2

#print axioms attained
end Tower
