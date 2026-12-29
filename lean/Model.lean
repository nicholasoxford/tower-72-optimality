import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
open Finset
namespace Tower
abbrev G := Fin 12
abbrev J := Fin 48
abbrev Bar := Fin 18
abbrev O := Nat × Nat
abbrev D := G → O
def catalog : List Nat := [111,141,196,250,307,391,442,563,602,766,785,994,1000,1228,1266,1457,1563,1620,1800,1990,2130,2380,2620,2630,2880,2930,3090,3130,3380,3470,3550,3630,3840,3870,3880,4180,4220,4490,4590,4800,4970,5120,5740,7220,7970,8530,9300,10850,11500,13500,13900,14200,15500,16000,16900,18800,19900,22000,22900,24500,26500,28000,30000,33500]
def dom (g : G) : List O :=
  if g.val % 3 == 0 then catalog.flatMap (fun a => catalog.map (a,·)) else catalog.map (·,0)
def level (g : G) := 3 - g.val / 3
def win (i : Nat) (g : G) : O :=
  let n := level g
  if g.val % 3 == 0 then ([1990,1228,563,196][n]!,if n+1 == i then 442 else 563)
  else if n == 3 then (if g.val % 3 == 1 then 391 else 563,0) else (111,0)
def bars (g : G) : Finset Bar :=
  univ.filter (fun b => (if b.val < 12 then 0 else if b.val < 16 then 1 else 2) = g.val % 3)
def sx (c : Nat) : ℤ := if c%4 == 1 || c%4 == 2 then 1 else -1
def sy (c : Nat) : ℤ := if c%4 ≥ 2 then 1 else -1
def ends (g : G) (b : Bar) : Nat × Nat :=
  let i := level g * 4
  let c := b.val % 4
  let f := i+4+c
  if b.val < 4 then (i+c,f)
  else if b.val < 8 then (i+(c ^^^ 1),f)
  else if b.val < 12 then (i+(c ^^^ 3),f)
  else if b.val < 16 then (f,i+4+(c+1)%4)
  else (f,f+2)
def xyz (n a : Nat) : ℤ := if a == 0 then sx n else if a == 1 then sy n else (n/4 : Nat)
def row (g : G) (b : Bar) (j : J) : ℤ :=
  let (s,t) := ends g b
  let v := 4+j.val/3
  let a := j.val%3
  (xyz t a - xyz s a) * (if v == t then 1 else if v == s then -1 else 0)
def extZ (g : G) (b : Bar) (u : J → ℤ) := ∑ j, row g b j * u j
noncomputable def strain (g : G) (b : Bar) (u : J → ℝ) := ∑ j, (row g b j : ℝ) * u j
def n2 (b : Bar) : ℤ := if b.val < 4 then 1 else if b.val < 12 then 5 else if b.val < 16 then 4 else 8
noncomputable def stiff (o : O) (b : Bar) : ℝ :=
  if b.val < 4 then 800*(o.1:ℝ) else if b.val < 12 then 32*(o.2:ℝ)*Real.sqrt 5
  else if b.val < 16 then 100*(o.1:ℝ) else 25*(o.1:ℝ)*Real.sqrt 2
def force (one : Bool) (j : J) : ℤ :=
  if one then (if j.val == 36 || j.val == 37 then 1 else if j.val == 38 then -1 else 0)
  else if j.val ≥ 36 && j.val % 3 == 2 then -1 else 0
def Equilibrium (d : D) (one : Bool) (u : J → ℝ) : Prop :=
  ∀ j : J, (∑ g : G, ∑ b ∈ bars g, stiff (d g) b * strain g b u * (row g b j : ℝ)) = 800000 * (force one j : ℝ)
def Admissible (d : D) (one : Bool) (u : J → ℝ) : Prop :=
  Equilibrium d one u ∧ (∀ g : G, ∀ b ∈ bars g, |strain g b u| ≤ 5 * (n2 b : ℝ)) ∧
  (∀ j : J, 36 ≤ j.val → j.val % 3 ≠ 2 → |u j| ≤ 25/3)
def Feasible (d : D) : Prop := (∀ g, d g ∈ dom g) ∧ ∀ one : Bool, ∃ u, Admissible d one u

-- Mass coefficients in thousandths of a pound, in the basis 1, sqrt(5), sqrt(2).
def ma (g : G) (o : O) : ℤ :=
  if g.val % 3 == 0 then 24*(o.1:ℤ) else if g.val % 3 == 1 then 48*(o.1:ℤ) else 0
def mb (g : G) (o : O) : ℤ := if g.val % 3 == 0 then 48*(o.2:ℤ) else 0
def mc (g : G) (o : O) : ℤ := if g.val % 3 == 2 then 24*(o.1:ℤ) else 0
noncomputable def millipounds (d : D) : ℝ :=
  (∑ g, ma g (d g) : ℤ) + (∑ g, mb g (d g) : ℤ) * Real.sqrt 5 +
   (∑ g, mc g (d g) : ℤ) * Real.sqrt 2
noncomputable def mass (d : D) := millipounds d / 1000
noncomputable def optimum : ℝ := (130200 + 102288 * Real.sqrt 5 + 21504 * Real.sqrt 2) / 1000
end Tower
