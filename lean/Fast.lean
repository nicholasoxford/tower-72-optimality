import Cuts

/-! Sparse implementation of the full-bar integer scores.
    All cached values are derived from the original geometric definitions. -/
namespace Tower
open Finset

namespace Sparse
abbrev Form := List (J × ℤ)

def compress (f : J → ℤ) : Form :=
  ((List.finRange 48).filter fun j => f j != 0).map fun j => (j,f j)

def eval (r : Form) (x : J → ℤ) : ℤ :=
  (r.map fun p => p.2 * x p.1).sum

theorem eval_compress (f x : J → ℤ) :
    eval (compress f) x = ∑ j : J, f j * x j := by
  unfold eval compress
  rw [List.map_map, ← List.sum_toFinset _ ((List.nodup_finRange 48).filter _)]
  rw [List.toFinset_filter, List.toFinset_finRange,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : f j = 0 <;> simp [h]

def matrix : Vector (Vector Form 18) 12 :=
  Vector.ofFn fun g => Vector.ofFn fun b => compress (row g b)
def loadForms : Form × Form :=
  (compress fun j => load true j + output true j,
   compress fun j => load false j + output false j)
def barExt (g : G) (b : Bar) (x : J → ℤ) := eval matrix[g.val][b.val] x
def work (one : Bool) (x : J → ℤ) := eval (if one then loadForms.1 else loadForms.2) x

theorem barExt_eq (g : G) (b : Bar) (x : J → ℤ) : barExt g b x = extZ g b x := by
  simp only [barExt,matrix,Vector.getElem_ofFn,Fin.eta,eval_compress,extZ]

theorem work_eq (one : Bool) (x : J → ℤ) : work one x = workZ one x := by
  cases one <;> simp only [work,loadForms,Bool.false_eq_true,if_false,if_true,eval_compress,workZ]

structure Parameters where
  s : ℤ
  a : ℤ
  v : ℤ

-- Materialize the three coefficients once per option, before traversing bars.
@[noinline] def params (w : Input) (one : Bool) (g : G) (o : O) : Parameters :=
  if g.val%3 != 0 then ⟨0,0,0⟩ else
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
  ⟨s,a,v⟩

def shift (p : Parameters) (g : G) (j : J) := mode g j p.s p.a p.v

theorem shift_eq (w : Input) (one : Bool) (g : G) (o : O) :
    shift (params w one g o) g = delta w one g o := by
  by_cases h : g.val%3 != 0
  · funext j
    simp only [delta,shift,mode,h,if_true,Bool.true_or]
  · simp only [params,delta,h]
    rfl

def part (w : Input) (one : Bool) (g : G) (o : O) : ℤ :=
  let p := params w one g o
  work one (shift p g) - ∑ b ∈ bars g, penalty o b
    (barExt g b (fun j => baseV w one j + shift p g j)) (dual w one g b)
theorem part_eq (w : Input) (one : Bool) (g : G) (o : O) :
    part w one g o = component w one g o := by
  simp only [part,component,work_eq,barExt_eq,shift_eq]

def term (a : ℤ) (w : Input) (one : Bool) (g : G) (o : O) : ℤ :=
  if a = 0 then 0 else a * part w one g o
theorem term_eq (a : ℤ) (w : Input) (one : Bool) (g : G) (o : O) :
    term a w one g o = a * component w one g o := by
  unfold term
  split <;> simp_all only [part_eq,zero_mul]
end Sparse

def fastScore (w : Input) (g : G) (o : O) : ℤ :=
  (w[0]!*factor*mlo g o + Sparse.term w[1]! w true g o + Sparse.term w[2]! w false g o) / radix

theorem fastScore_eq (w : Input) (g : G) (o : O) : fastScore w g o = score w g o := by
  simp only [fastScore,Sparse.term_eq,score,raw]

end Tower
