import PrimalRad

open Finset
namespace Tower.Primal

-- Give every component of the displacement a common positive denominator.
structure VectorData where
  den : ℤ
  u : J → Quad

noncomputable def actual (v : VectorData) (j : J) := ev (v.u j) / v.den

def term (o : O) (b : Bar) (x : Quad) : Quad :=
  if b.val < 4 then scale x (800*(o.1:ℤ))
  else if b.val < 12 then scale (byFive x) (32*(o.2:ℤ))
  else if b.val < 16 then scale x (100*(o.1:ℤ))
  else scale (byTwo x) (25*(o.1:ℤ))

theorem ev_term (o : O) (b : Bar) (x : Quad) :
    ev (term o b x) = stiff o b * ev x := by
  simp only [term, stiff]
  split_ifs <;> simp <;> ring

def du (v : VectorData) (g : G) (b : Bar) : Quad :=
  total univ fun j => scale (v.u j) (row g b j)

theorem ev_du (v : VectorData) (g : G) (b : Bar) :
    strain g b (actual v) = ev (du v g b) / v.den := by
  simp only [strain,actual,du,ev_total,ev_scale,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

-- Cache the exact member-force numerators across all free equations.
def intens (v : VectorData) (d : D) (g : G) (b : Bar) : Quad :=
  term (d g) b (du v g b)

def balance (t : G → Bar → Quad) (j : J) : Quad :=
  total univ fun g => total (bars g) fun b => scale (t g b) (row g b j)

def Conditions (d : D) (one : Bool) (v : VectorData) (t : G → Bar → Quad) : Prop :=
  0 < v.den ∧
  (∀ g : G, ∀ b ∈ bars g, t g b = intens v d g b) ∧
  (∀ j, balance t j = rational (800000 * force one j * v.den)) ∧
  (∀ g : G, ∀ b ∈ bars g, within (du v g b) (5 * n2 b * v.den)) ∧
  (∀ j, within (scale (v.u j) 3) (25 * v.den))

instance (d : D) (one : Bool) (v : VectorData) (t : G → Bar → Quad) :
    Decidable (Conditions d one v t) := by
  unfold Conditions
  infer_instance

theorem sound {d : D} {one : Bool} {v : VectorData} {t : G → Bar → Quad}
    (h : Conditions d one v t) : Admissible d one (actual v) := by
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
  · intro j _ _
    have p := within_spec (hu j)
    rw [ev_scale, abs_mul] at p
    norm_num at p
    rw [actual, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    linarith

end Tower.Primal
