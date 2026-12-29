import Model
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace Tower.Primal
structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving Inhabited, DecidableEq

def scale (x : Quad) (k : ℤ) : Quad := ⟨x.a*k,x.b*k,x.c*k,x.d*k⟩
def byTwo (x : Quad) : Quad := ⟨2*x.b,x.a,2*x.d,x.c⟩
def byFive (x : Quad) : Quad := ⟨5*x.c,5*x.d,x.a,x.b⟩
def total {α : Type} (s : Finset α) (f : α → Quad) : Quad :=
  ⟨∑ i ∈ s, (f i).a, ∑ i ∈ s, (f i).b, ∑ i ∈ s, (f i).c, ∑ i ∈ s, (f i).d⟩
def rational (k : ℤ) : Quad := ⟨k,0,0,0⟩
noncomputable def ev (x : Quad) : ℝ :=
 x.a + x.b * Real.sqrt 2 + x.c * Real.sqrt 5 + x.d * (Real.sqrt 2 * Real.sqrt 5)
@[simp] theorem ev_rational (k : ℤ) : ev (rational k) = k := by simp [ev,rational]
@[simp] theorem ev_scale (x : Quad) (k : ℤ) : ev (scale x k) = k * ev x := by
  simp [ev,scale]
  ring
@[simp] theorem ev_byTwo (x : Quad) : ev (byTwo x) = Real.sqrt 2 * ev x := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  simp [ev,byTwo]
  linear_combination -(↑x.b+(x.d:ℝ)*Real.sqrt 5)*h
@[simp] theorem ev_byFive (x : Quad) : ev (byFive x) = Real.sqrt 5 * ev x := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  simp [ev,byFive]
  linear_combination -(↑x.c+(x.d:ℝ)*Real.sqrt 2)*h
@[simp] theorem ev_total {α : Type} (s : Finset α) (f : α → Quad) :
    ev (total s f) = ∑ i ∈ s, ev (f i) := by
  simp [ev,total,Finset.sum_add_distrib,Finset.sum_mul]

-- Directed bounds in units of 10^-8, independent of coefficient signs.
def hi (k m : ℤ) := if k ≤ 0 then k*m else k*(m+1)
def upper (x : Quad) : ℤ :=
  x.a*100000000 + hi x.b 141421356 + hi x.c 223606797 + hi x.d 316227766

theorem hi_spec (k m : ℤ) (t : ℝ) (l : (m:ℝ) ≤ 100000000*t)
    (u : 100000000*t ≤ (m:ℝ)+1) : (k:ℝ)*(100000000*t) ≤ hi k m := by
  unfold hi
  split
  · rw [Int.cast_mul]
    apply mul_le_mul_of_nonpos_left l
    exact_mod_cast ‹k ≤ 0›
  · push_cast
    apply mul_le_mul_of_nonneg_left u
    have h : 0 ≤ k := by omega
    exact_mod_cast h

private theorem bracket (t : ℝ) (n m : ℤ) (pos : 0 ≤ t) (tsq : t^2 = (n:ℝ))
    (p : 0 ≤ m) (h : m*m ≤ 100000000^2*n) (k : 100000000^2*n ≤ (m+1)*(m+1)) :
    (m:ℝ) ≤ 100000000*t ∧ 100000000*t ≤ (m:ℝ)+1 := by
  have h' : (m:ℝ)*m ≤ 100000000^2*(n:ℝ) := by exact_mod_cast h
  have k' : 100000000^2*(n:ℝ) ≤ ((m:ℝ)+1)*(m+1) := by exact_mod_cast k
  have p' : (0:ℝ) ≤ m := by exact_mod_cast p
  constructor
  · by_contra! hlt
    nlinarith only [h',tsq,mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+100000000*t by linarith)]
  · by_contra! hlt
    nlinarith only [k',tsq,mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+1+100000000*t by linarith)]

theorem upper_spec (x : Quad) : 100000000*ev x ≤ upper x := by
  have r₂ := bracket (Real.sqrt 2) 2 141421356 (Real.sqrt_nonneg _)
    (by norm_num) (by decide) (by decide) (by decide)
  have r₅ := bracket (Real.sqrt 5) 5 223606797 (Real.sqrt_nonneg _)
    (by norm_num) (by decide) (by decide) (by decide)
  have r₁₀ := bracket (Real.sqrt 2 * Real.sqrt 5) 10 316227766 (by positivity)
    (by rw [mul_pow]; norm_num) (by decide) (by decide) (by decide)
  have b := hi_spec x.b _ _ r₂.1 r₂.2
  have c := hi_spec x.c _ _ r₅.1 r₅.2
  have d := hi_spec x.d _ _ r₁₀.1 r₁₀.2
  unfold ev upper
  push_cast
  linarith only [b,c,d]

def within (x : Quad) (k : ℤ) : Prop :=
    upper x ≤ 100000000*k ∧ upper (scale x (-1)) ≤ 100000000*k
instance (x : Quad) (k : ℤ) : Decidable (within x k) := by unfold within; infer_instance
theorem within_spec {x : Quad} {k : ℤ} (h : within x k) : |ev x| ≤ (k:ℝ) := by
  have up : (upper x : ℝ) ≤ 100000000*k := by exact_mod_cast h.1
  have dn : (upper (scale x (-1)) : ℝ) ≤ 100000000*k := by exact_mod_cast h.2
  have lb := upper_spec (scale x (-1))
  rw [ev_scale] at lb
  push_cast at lb
  exact abs_le.mpr ⟨by linarith,by linarith [upper_spec x]⟩
end Tower.Primal
