import Primal
open Finset
namespace Tower.Peak
open Tower.Primal

-- Resolve the corner response to a 10^(-16) inch interval by taking
-- directed radical bounds in units of 10^(-40).
def upper (x : Quad) : ℤ :=
  x.a*10000000000000000000000000000000000000000 + hi x.b 14142135623730950488016887242096980785696 + hi x.c 22360679774997896964091736687312762354406 + hi x.d 31622776601683793319988935444327185337195

theorem hi_spec (k m : ℤ) (t : ℝ) (l : (m:ℝ) ≤ 10000000000000000000000000000000000000000*t)
    (u : 10000000000000000000000000000000000000000*t ≤ (m:ℝ)+1) : (k:ℝ)*(10000000000000000000000000000000000000000*t) ≤ hi k m := by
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
    (p : 0 ≤ m) (h : m*m ≤ 10000000000000000000000000000000000000000^2*n) (k : 10000000000000000000000000000000000000000^2*n ≤ (m+1)*(m+1)) :
    (m:ℝ) ≤ 10000000000000000000000000000000000000000*t ∧ 10000000000000000000000000000000000000000*t ≤ (m:ℝ)+1 := by
  have h' : (m:ℝ)*m ≤ 10000000000000000000000000000000000000000^2*(n:ℝ) := by exact_mod_cast h
  have k' : 10000000000000000000000000000000000000000^2*(n:ℝ) ≤ ((m:ℝ)+1)*(m+1) := by exact_mod_cast k
  have p' : (0:ℝ) ≤ m := by exact_mod_cast p
  constructor
  · by_contra! hlt
    nlinarith only [h',tsq,mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+10000000000000000000000000000000000000000*t by linarith)]
  · by_contra! hlt
    nlinarith only [k',tsq,mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+1+10000000000000000000000000000000000000000*t by linarith)]

theorem upper_spec (x : Quad) : 10000000000000000000000000000000000000000*ev x ≤ upper x := by
  have r₂ := bracket (Real.sqrt 2) 2 14142135623730950488016887242096980785696 (Real.sqrt_nonneg _)
    (by norm_num) (by decide) (by decide) (by decide)
  have r₅ := bracket (Real.sqrt 5) 5 22360679774997896964091736687312762354406 (Real.sqrt_nonneg _)
    (by norm_num) (by decide) (by decide) (by decide)
  have r₁₀ := bracket (Real.sqrt 2 * Real.sqrt 5) 10 31622776601683793319988935444327185337195 (by positivity)
    (by rw [mul_pow]; norm_num) (by decide) (by decide) (by decide)
  have b := hi_spec x.b _ _ r₂.1 r₂.2
  have c := hi_spec x.c _ _ r₅.1 r₅.2
  have d := hi_spec x.d _ _ r₁₀.1 r₁₀.2
  unfold ev upper
  push_cast
  linarith only [b,c,d]

def Wide (d : D) (v : VectorData) (t : G → Bar → Quad) : Prop :=
  0 < v.den ∧
  (∀ g : G, ∀ b ∈ bars g, t g b = intens v d g b) ∧
  (∀ j, balance t j = rational (800000 * force true j * v.den)) ∧
  (∀ g : G, ∀ b ∈ bars g, within (du v g b) (5 * n2 b * v.den)) ∧
  (∀ j, v.u j = v.u 36 ∨ within (scale (v.u j) 3) (25 * v.den))

instance (d : D) (v : VectorData) (t : G → Bar → Quad) :
    Decidable (Wide d v t) := by
  unfold Wide
  infer_instance

theorem wide_sound {d : D} {v : VectorData} {t : G → Bar → Quad}
    (h : Wide d v t) :
    Equilibrium d true (actual v) ∧
    (∀ g : G, ∀ b ∈ bars g, |strain g b (actual v)| ≤ 5 * (n2 b : ℝ)) ∧
    (∀ j : J, actual v j = actual v 36 ∨ |actual v j| ≤ 25/3) := by
  obtain ⟨hp,ht,he,hs,hu⟩ := h
  have pos : (0:ℝ) < v.den := by exact_mod_cast hp
  refine ⟨?_,?_,?_⟩
  · intro j
    have e := congrArg ev (he j)
    rw [balance,ev_total,ev_rational] at e
    push_cast at e
    apply (mul_right_cancel₀ pos.ne')
    rw [← e,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro g _
    rw [ev_total, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro b hb
    rw [ev_scale, ht g b hb, intens, ev_term, ev_du]
    field_simp
  · intro g b hb
    have p := within_spec (hs g b hb)
    push_cast at p
    rw [ev_du, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    exact p
  · intro j
    rcases hu j with e | a
    · left; simp only [actual,e]
    right
    have p := within_spec a
    rw [ev_scale, abs_mul] at p
    norm_num at p
    rw [actual, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    linarith

def Isolated (v : VectorData) : Prop :=
  0 < v.den ∧
  2500093498682694 * 100 * (10:ℤ)^40 * v.den <
    -(3 * (10:ℤ)^16 * upper (scale (v.u 36) (-1))) ∧
  3 * (10:ℤ)^16 * upper (v.u 36) <
    2500093498682695 * 100 * (10:ℤ)^40 * v.den
instance (v : VectorData) : Decidable (Isolated v) := by unfold Isolated; infer_instance

theorem isolate {v : VectorData} (h : Isolated v) :
    (2500093498682694/10^16:ℝ) < 3/100 * actual v 36 ∧
    3/100 * actual v 36 < 2500093498682695/10^16 := by
  have pos : (0:ℝ) < v.den := by exact_mod_cast h.1
  have l : 2500093498682694 * 100 * (10:ℝ)^40 * v.den <
    -(3 * (10:ℝ)^16 * upper (scale (v.u 36) (-1))) := by exact_mod_cast h.2.1
  have u : 3 * (10:ℝ)^16 * upper (v.u 36) <
    2500093498682695 * 100 * (10:ℝ)^40 * v.den := by exact_mod_cast h.2.2
  have elo := upper_spec (scale (v.u 36) (-1))
  rw [ev_scale] at elo
  push_cast at elo
  have ehi := upper_spec (v.u 36)
  unfold actual
  constructor
  · field_simp; linarith only [elo,l]
  · field_simp; linarith only [ehi,u]

end Tower.Peak
