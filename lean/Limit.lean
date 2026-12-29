import Window
open Finset
namespace Tower
def MeetsLimit (t : ℝ) (d : D) (one : Bool) (v : J → ℝ) : Prop :=
  (∀ j : J, (∑ g : G, ∑ b ∈ bars g, nodalForce (d g) g b v j) = 5 * (force one j:ℝ)) ∧
  (∀ g, ∀ b ∈ bars g, |stress g b v| ≤ 25) ∧
  (∀ j : J, 36 ≤ j.val → j.val % 3 ≠ 2 → |v j| ≤ t)
def AtLimit (t : ℝ) (d : D) : Prop :=
  (∀ g, d g ∈ dom g) ∧ ∀ one : Bool, ∃ v, MeetsLimit t d one v
theorem atQuarter (d : D) : AtLimit (1/4) d ↔ Physical d := Iff.rfl
theorem meetsLimitIff (t : ℝ) (d : D) (one : Bool) (u : J → ℝ) :
    MeetsLimit t d one (dispIn u) ↔ weakAdm t d one u := by
  unfold MeetsLimit weakAdm Equilibrium
  apply and_congr
  · apply forall_congr'
    intro j
    have e : (∑ g, ∑ b ∈ bars g, nodalForce (d g) g b (dispIn u) j) =
        (∑ g, ∑ b ∈ bars g, stiff (d g) b * strain g b u * (row g b j:ℝ))/160000 := by
      simp only [div_eq_mul_inv,sum_mul]
      exact sum_congr rfl (fun g _ => sum_congr rfl (fun b hb => by simpa only [div_eq_mul_inv] using nodalEq hb (d g) u j))
    rw [e, div_eq_iff (by norm_num : (160000:ℝ) ≠ 0)]
    rw [show 5 * (force one j:ℝ) * 160000 = 800000 * (force one j:ℝ) by ring]
  · apply and_congr
    · exact forall_congr' (fun g => forall_congr' (fun b => forall_congr' (fun hb => stressIff hb u)))
    · apply forall_congr'
      intro j
      apply forall_congr'; intro _
      apply forall_congr'; intro _
      rw [dispIn, abs_mul]
      norm_num
      constructor <;> intro h <;> linarith

theorem atLimit_iff (t : ℝ) (d : D) : AtLimit t d ↔ weakFeas t d := by
  apply and_congr Iff.rfl
  apply forall_congr'
  intro one
  constructor
  · rintro ⟨v,h⟩
    let u := fun j => (100/3:ℝ)*v j
    have e : dispIn u = v := by funext j; unfold dispIn u; ring
    exact ⟨u,(meetsLimitIff t d one u).mp (e.symm ▸ h)⟩
  · rintro ⟨u,h⟩
    exact ⟨dispIn u,(meetsLimitIff t d one u).mpr h⟩
theorem relax {x y : ℝ} {d : D} (h : x ≤ y) (hx : AtLimit x d) : AtLimit y d := by
  refine ⟨hx.1,fun one => ?_⟩
  obtain ⟨v,e,s,dsp⟩ := hx.2 one
  exact ⟨v,e,s,fun j hj hk => (dsp j hj hk).trans h⟩
end Tower
