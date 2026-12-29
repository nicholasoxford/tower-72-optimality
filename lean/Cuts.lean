import Model
open Finset
namespace Tower
def Q : ℤ := 1000000000000
def T : ℤ := 300000000
def unitK : ℤ := 800000*Q*T
def five : ℤ := 2236067977499
def two : ℤ := 1414213562373
def kl (o : O) (b : Bar) : ℤ :=
  if b.val < 4 then 800*(o.1:ℤ)*Q else if b.val < 12 then 32*(o.2:ℤ)*five
  else if b.val < 16 then 100*(o.1:ℤ)*Q else 25*(o.1:ℤ)*two
def ku (o : O) (b : Bar) : ℤ :=
  if b.val < 4 then 800*(o.1:ℤ)*Q else if b.val < 12 then 32*(o.2:ℤ)*(five+1)
  else if b.val < 16 then 100*(o.1:ℤ)*Q else 25*(o.1:ℤ)*(two+1)
def mlo (g : G) (o : O) := ma g o * Q + mb g o * five + mc g o * two
def mhi : ℤ := 130200 * Q + 102288 * (five+1) + 21504 * (two+1)
def roof : G := 0
def posts := (bars roof).filter (fun b => b.val < 4)
def gauge (one : Bool) (j : J) : ℤ :=
  if one then (if j.val = 36 ∨ j.val = 37 then 1 else 0)
  else -(∑ b ∈ posts, row roof b j)
def load (one : Bool) (j : J) := unitK * force one j
def output (one : Bool) (j : J) := unitK * gauge one j
def limit (one : Bool) : ℤ := unitK * (if one then 5000000000 else 6000000000)
def workZ (one : Bool) (v : J → ℤ) := ∑ j, (load one j + output one j)*v j
abbrev Input := Array ℤ
def startAt (one : Bool) : Nat := if one then 3 else 131
def dual (w : Input) (one : Bool) (g : G) (b : Bar) := w[startAt one+18*level g+b.val]!
def baseV (w : Input) (one : Bool) (j : J) := w[startAt one+72+j.val]!
def Balanced (w : Input) (one : Bool) : Prop := ∀ j : J,
    2 * (∑ g : G, ∑ b ∈ bars g, dual w one g b * row g b j) = output one j - load one j
instance (w : Input) (one : Bool) : Decidable (Balanced w one) := by unfold Balanced; infer_instance
def mode (g : G) (j : J) (s a v : ℤ) : ℤ :=
  let i := j.val / 12
  let k := level g
  if g.val % 3 != 0 || i < k then 0
  else if j.val % 3 == 2 then v + a*(sx (j.val/3)+sy (j.val/3))
  else s - ((i-k : Nat) : ℤ)*a
def delta (w : Input) (one : Bool) (g : G) (o : O) : J → ℤ :=
  if g.val%3 != 0 then fun _ => 0 else
  let k := level g
  let r := w[startAt one+120+k]!
  let p := w[startAt one+124+k]!
  let aa := 1000000000 * (o.1:ℤ)
  let bb := 89442719 * (o.2:ℤ)
  let h := if one then T/2 else if k == 3 then 4*T else 2*T
  let m := if one then 2*(3-(k:ℤ)) else 0
  let a := (-(m*T*Q+8*bb*r))/(8*(aa+bb))
  let v := (-(h*Q+8*bb*p))/(4*aa+8*bb)
  let s := ((if one then T*Q/(8*bb) else 0)-a)/2
  fun j => mode g j s a v
def penalty (o : O) (b : Bar) (y f : ℤ) : ℤ := ku o b * y^2 - ((-(f^2)) / kl o b)
def component (w : Input) (one : Bool) (g : G) (o : O) : ℤ :=
  let dv := delta w one g o
  workZ one dv - ∑ b ∈ bars g, penalty o b
    (extZ g b (fun j => baseV w one j + dv j)) (dual w one g b)
def budgetOf (w : Input) (one : Bool) := limit one - workZ one (baseV w one)
def factor : ℤ := 800*T*T
def radix : ℤ := factor * 100 * 1000 * 1000
def raw (w : Input) (g : G) (o : O) : ℤ :=
  w[0]!*factor*mlo g o + w[1]!*component w true g o + w[2]!*component w false g o
def ceiling (w : Input) : ℤ :=
  w[0]!*factor*mhi + w[1]!*budgetOf w true + w[2]!*budgetOf w false
def score (w : Input) (g : G) (o : O) := raw w g o / radix
def bound (w : Input) := ceiling w / radix
def good (w : Input) : Prop :=
  0 ≤ w[0]! ∧ 0 ≤ w[1]! ∧ 0 ≤ w[2]! ∧ Balanced w true ∧ Balanced w false
instance (w : Input) : Decidable (good w) := by unfold good; infer_instance
end Tower
