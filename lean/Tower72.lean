import Optimal
import Mass
import Cardinality
import Rigidity

/-!
Global optimality in physical units. See Units.lean for the explicit
joint equations and weight sum, and Model.lean for the geometry,
catalogue, constraints and the three designs.
-/
namespace Tower

theorem lightest (d : D) (hd : Physical d) :
    (130200 + 102288 * Real.sqrt 5 + 21504 * Real.sqrt 2) / 1000 ≤ weight d := by
  rw [weight_eq]
  exact no_lighter d ((physical_iff d).mp hd)

theorem equality (d : D) :
    Physical d ∧ weight d = optimum ↔ d = win 1 ∨ d = win 2 ∨ d = win 3 := by
  rw [physical_iff, weight_eq]
  exact exactly_three d

theorem minimum : IsLeast {x : ℝ | ∃ d : D, Physical d ∧ weight d = x} optimum := by
  constructor
  · exact ⟨win 1, (equality (win 1)).mpr (Or.inl rfl)⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact lightest d hd

theorem classification :
    (win 1 ≠ win 2 ∧ win 1 ≠ win 3 ∧ win 2 ≠ win 3) ∧
    ∀ d : D, Physical d ∧ weight d = optimum ↔ d = win 1 ∨ d = win 2 ∨ d = win 3 :=
  ⟨distinct, equality⟩

theorem optimal_design_count :
    ∃ s : Finset D, s.card = 3 ∧ ∀ d, d ∈ s ↔ Physical d ∧ weight d = optimum := by
  classical
  refine ⟨{win 1, win 2, win 3},?_,?_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := distinct
    simp [h₁,h₂,h₃]
  · intro d
    simp [equality]

theorem unique_response {d : D} (hd : Physical d) (one : Bool) :
    ∃! v, Meets d one v := by
  obtain ⟨u,hu⟩ := ((physical_iff d).mp hd).2 one
  refine ⟨dispIn u, (meetsIff d one u).mpr hu, ?_⟩
  intro v hv
  let w := fun j => (100/3:ℝ)*v j
  have h : dispIn w = v := by funext j; unfold dispIn w; ring
  have hw := (meetsIff d one w).mp (h.symm ▸ hv)
  exact h.symm.trans (congrArg dispIn (equilibrium_unique hd.1 hw.1 hu.1))

-- The eight-place display value denotes a rounded figure.
theorem decimal_bounds :
    (3893341697277 / 10000000000 : ℝ) < optimum ∧
    optimum < (3893341697278 / 10000000000 : ℝ) := by
  have br (a lo hi : ℝ) (h : 0 ≤ a) (hl : lo^2 < a) (hh : a < hi^2) (p : 0 < hi) :
      lo < Real.sqrt a ∧ Real.sqrt a < hi := by
    have hs := Real.sq_sqrt h
    have hn := Real.sqrt_nonneg a
    constructor
    · by_contra! hf
      nlinarith only [hs, hl, mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ lo + Real.sqrt a by linarith)]
    · by_contra! hf
      nlinarith only [hs, hh, mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ Real.sqrt a + hi by linarith)]
  have h2 := br 2 (14142135623730950/10^16) (14142135623730951/10^16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := br 5 (22360679774997896/10^16) (22360679774997897/10^16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold optimum
  constructor <;> linarith [h2.1,h2.2,h5.1,h5.2]

#check Tower.lightest
#check Tower.minimum
#check Tower.classification
#check Tower.optimal_design_count
#check Tower.unique_response
#check Tower.design_count
#check Tower.decimal_bounds
#print axioms lightest
#print axioms minimum
#print axioms classification
#print axioms optimal_design_count
#print axioms unique_response
#print axioms decimal_bounds
end Tower
