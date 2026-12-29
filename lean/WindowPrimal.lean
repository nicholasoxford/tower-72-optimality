import Window
import WindowRad
import Rigidity

namespace Tower
namespace Peak
open Tower.Primal

-- Rows of the four designs, ordered R1, R2, R3, T, with the corner-loaded
-- solution of each followed by its four-load solution. Same basis as W1-W3.
def raw := include_str "extra_vectors.txt"

def solution (i : Nat) (one : Bool) : VectorData :=
  let j := 2*(i-1) + (if one then 0 else 1)
  let xs := (((raw.trim.splitOn "\n")[j]!.splitOn " ").map String.toInt!).toArray
  ⟨xs[0]!, fun k =>
    ⟨xs[4*k.val+1]!,xs[4*k.val+2]!,xs[4*k.val+3]!,xs[4*k.val+4]!⟩⟩

def RunnerTest (i : Nat) : Prop :=
    (∀ g : G, runner i g ∈ dom g) ∧
    ∀ one : Bool, Conditions (runner i) one (solution i one)
      (readCell (table (solution i one) (runner i)))
instance (i : Nat) : Decidable (RunnerTest i) := by unfold RunnerTest; infer_instance

theorem runner_valid {i : Nat} (h : RunnerTest i) : Feasible (runner i) :=
  ⟨h.1, fun one => ⟨_, sound (h.2 one)⟩⟩

theorem runner_cert : RunnerTest 1 ∧ RunnerTest 2 ∧ RunnerTest 3 := by native_decide

def corner := solution 4 true
def roofLoad := solution 4 false

theorem challenger_cert :
    (∀ g : G, challenger g ∈ dom g) ∧
    Isolated corner ∧
    Wide challenger corner (readCell (table corner challenger)) ∧
    Conditions challenger false roofLoad (readCell (table roofLoad challenger)) := by
  native_decide

end Peak

open Peak Primal

theorem runners_feasible : Feasible (runner 1) ∧ Feasible (runner 2) ∧ Feasible (runner 3) :=
  ⟨runner_valid runner_cert.1,runner_valid runner_cert.2.1,runner_valid runner_cert.2.2⟩

-- The exact switch is the physical displacement in inches, not a rounded endpoint.
noncomputable def switch : ℝ := 3/100 * actual corner 36

theorem switch_bounds :
    (2500093498682694/10^16:ℝ) < switch ∧ switch < 2500093498682695/10^16 :=
  isolate challenger_cert.2.1

theorem challenger_feasible : weakFeas switch challenger := by
  have hs : (1/4:ℝ) < switch := by linarith only [switch_bounds.1]
  have hu : (100/3:ℝ)*switch = actual corner 36 := by unfold switch; ring
  refine ⟨challenger_cert.1, ?_⟩
  intro one
  cases one with
  | false =>
    obtain ⟨e,s,u⟩ := sound challenger_cert.2.2.2
    exact ⟨actual roofLoad,e,s,fun j ha hb => (u j ha hb).trans (by linarith only [hs])⟩
  | true =>
    obtain ⟨e,s,u⟩ := wide_sound challenger_cert.2.2.1
    refine ⟨actual corner,e,s,?_⟩
    intro j _ _
    rcases u j with eq | lt
    · rw [eq,← hu,abs_of_pos (by linarith only [hs] : (0:ℝ) < 100/3*switch)]
    · linarith only [lt,hs]

theorem switch_required {x : ℝ} (h : weakFeas x challenger) : switch ≤ x := by
  obtain ⟨v,hv,_,hu⟩ := h.2 true
  have eq := equilibrium_unique h.1 hv (wide_sound challenger_cert.2.2.1).1
  have ub := hu 36 (by decide) (by decide)
  rw [eq] at ub
  have u := (le_abs_self _).trans ub
  unfold switch
  linarith only [u]

#print axioms runners_feasible
#print axioms switch_bounds
#print axioms challenger_feasible
#print axioms switch_required
end Tower
