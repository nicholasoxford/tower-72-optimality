import Work
import Bounds

open Finset
namespace Tower

/-! Each free node has a post and two diagonals from the preceding
    level. Order the three translations at each node as z, x, y.
    A triangular 48-row subsystem then suffices for rigidity. -/
namespace Pivots

def rank (j : J) : Nat := 3*(j.val/3) + (j.val+1)%3

def group (j : J) : G := ⟨3*(3-j.val/12),by omega⟩

def bar (j : J) : Bar :=
  ⟨4*((j.val+1)%3) + (j.val/3)%4,by omega⟩

theorem triangular : ∀ j : J,
    bar j ∈ bars (group j) ∧ row (group j) (bar j) j ≠ 0 ∧
    ∀ k : J, k ≠ j → row (group j) (bar j) k ≠ 0 → rank k < rank j := by
  native_decide
end Pivots

theorem rigidity {u : J → ℝ} (hu : ∀ g : G, ∀ b ∈ bars g, strain g b u = 0) :
    u = 0 := by
  suffices aux : ∀ n : Nat, ∀ j : J, Pivots.rank j = n → u j = 0 from
    funext fun j => aux _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    obtain ⟨hm,hp,ht⟩ := Pivots.triangular j
    have hz := hu _ _ hm
    unfold strain at hz
    rw [sum_eq_single j] at hz
    · exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hp)
    · intro k _ hk
      by_cases he : row (Pivots.group j) (Pivots.bar j) k = 0
      · simp [he]
      · have hlt : Pivots.rank k < n := hj ▸ ht k hk he
        rw [ih _ hlt k rfl, mul_zero]
    · simp

-- The difference of two equilibrium solutions has zero strain energy.
theorem equilibrium_unique {d : D} {one : Bool} {u v : J → ℝ}
    (hd : ∀ g, d g ∈ dom g)
    (hu : Equilibrium d one u) (hv : Equilibrium d one v) : u = v := by
  have pos (g : G) (b : Bar) (hb : b ∈ bars g) :
      0 < K (d g) b * (T : ℝ) := by
    apply mul_pos
    · exact lt_of_lt_of_le (by exact_mod_cast posEntry (hd g) hb) (stiffnessBounds _ _).1
    · norm_num [T]
  have diff (g : G) (b : Bar) :
      strain g b (u-v) = strain g b u - strain g b v := by
    simp only [strain,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hz : (∑ g : G, ∑ b ∈ bars g, K (d g) b * (T : ℝ) * strain g b (u-v)^2) = 0 := by
    have e := sub_eq_zero.mpr ((fromEquilibrium hu (u-v)).trans (fromEquilibrium hv (u-v)).symm)
    simp only [← sum_sub_distrib] at e
    refine Eq.trans ?_ e
    apply sum_congr rfl
    intro g _
    apply sum_congr rfl
    intro b _
    rw [diff]
    simp only [K,internal,extension_s]
    ring
  have nn (g : G) (b : Bar) (hb : b ∈ bars g) :=
    mul_nonneg (pos g b hb).le (sq_nonneg (strain g b (u-v)))
  have hz' := (sum_eq_zero_iff_of_nonneg (fun g _ => sum_nonneg (nn g))).mp hz
  apply sub_eq_zero.mp
  apply rigidity
  intro g b hb
  have zeroTerm := (sum_eq_zero_iff_of_nonneg (nn g)).mp (hz' g (mem_univ g)) b hb
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp zeroTerm).resolve_left (pos g b hb).ne')

#print axioms rigidity
#print axioms equilibrium_unique
end Tower
