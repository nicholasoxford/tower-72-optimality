import Units
import Cuts
namespace Tower

def weakAdm (limitIn : ℝ) (d : D) (one : Bool) (u : J → ℝ) : Prop :=
  Equilibrium d one u ∧ (∀ g : G, ∀ b ∈ bars g, |strain g b u| ≤ 5 * (n2 b : ℝ)) ∧
  (∀ j : J, 36 ≤ j.val → j.val % 3 ≠ 2 → |u j| ≤ 100/3 * limitIn)
def weakFeas (limitIn : ℝ) (d : D) : Prop :=
  (∀ g, d g ∈ dom g) ∧ ∀ one : Bool, ∃ u, weakAdm limitIn d one u

def runner (i : Nat) (g : G) : O :=
  let n := level g
  if g.val % 3 == 0 then ([1800,1266,563,196][n]!,if n+1 == i then 442 else 563)
  else if n == 3 then (if g.val % 3 == 1 then 442 else 602,0) else (111,0)

def challenger (g : G) : O :=
  let n := level g
  if g.val % 3 == 0 then ([1800,1266,602,196][n]!,if n == 1 then 442 else 563)
  else if n == 3 then (if g.val % 3 == 1 then 442 else 563,0) else (111,0)

def wideBound (w : Input) : ℤ :=
  (w[0]!*factor*(389458*Q) + w[1]!*(unitK*5000200000 - workZ true (baseV w true)) +
   w[2]!*budgetOf w false) / radix

end Tower
