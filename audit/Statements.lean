import Results

/- Downstream re-statement. No search hypothesis, certificate validity
   premise, numerical tolerance, or external mechanics oracle. -/
open Tower
namespace Paper

-- State the physical predicate with the two loads and roof coordinates
-- spelled out independently of the normalized search and the gauge.
def admissible (x : ℝ) (d : D) : Prop :=
  (∀ g, d g ∈ dom g) ∧ ∀ one : Bool, ∃ v : J → ℝ,
    (∀ j : J, (∑ g : G, ∑ b ∈ bars g, nodalForce (d g) g b v j) =
      5 * (force one j : ℝ)) ∧
    (∀ g, ∀ b ∈ bars g, |stress g b v| ≤ 25) ∧
    (∀ j : J, 36 ≤ j.val → j.val % 3 ≠ 2 → |v j| ≤ x)

theorem interpretation (x : ℝ) (d : D) :
    admissible x d ↔ AtLimit x d := Iff.rfl

theorem loads : ∀ j : J,
    force true j = (if j = 36 ∨ j = 37 then 1 else if j = 38 then -1 else 0) ∧
    force false j = (if j = 38 ∨ j = 41 ∨ j = 44 ∨ j = 47 then -1 else 0) := by
  decide +kernel

noncomputable def m : ℝ := (130200 + 102288 * Real.sqrt 5 + 21504 * Real.sqrt 2) / 1000
noncomputable def r : ℝ := (129000 + 102288 * Real.sqrt 5 + 22440 * Real.sqrt 2) / 1000
noncomputable def t : ℝ := (129936 + 102288 * Real.sqrt 5 + 21504 * Real.sqrt 2) / 1000
def masses (x : ℝ) := {y : ℝ | ∃ d : D, admissible x d ∧ weight d = y}

theorem firstTwo :
    IsLeast (masses (1/4)) m ∧
    IsLeast {y : ℝ | m < y ∧ y ∈ masses (1/4)} r ∧
    (win 1 ≠ win 2 ∧ win 1 ≠ win 3 ∧ win 2 ≠ win 3) ∧
    (runner 1 ≠ runner 2 ∧ runner 1 ≠ runner 3 ∧ runner 2 ≠ runner 3) ∧
    (∀ d, admissible (1/4) d ∧ weight d = m ↔ d = win 1 ∨ d = win 2 ∨ d = win 3) ∧
    (∀ d, admissible (1/4) d ∧ weight d = r ↔ d = runner 1 ∨ d = runner 2 ∨ d = runner 3) :=
  ⟨Tower.minimum, second_minimum, classification.1, runner_distinct, classification.2, second_iff⟩

theorem transition :
    (2500093498682694 / 10^16 : ℝ) < Tower.switch ∧
    Tower.switch < 2500093498682695 / 10^16 ∧
    m - t = 264 / 1000 ∧
    (∀ x : ℝ, (∃ d, admissible x d ∧ weight d < m) ↔ Tower.switch ≤ x) ∧
    (∀ x : ℝ, 1/4 ≤ x → x < Tower.switch → IsLeast (masses x) m ∧
      ∀ d, admissible x d ∧ weight d = m ↔ d = win 1 ∨ d = win 2 ∨ d = win 3) ∧
    (∀ x : ℝ, Tower.switch ≤ x → x ≤ 250010/1000000 → IsLeast (masses x) t ∧
      ∀ d, admissible x d ∧ weight d = t ↔ d = challenger) :=
  ⟨switch_bounds.1, switch_bounds.2, mass_drop, first_change,
    fun _ a b => before_change a b, fun _ a b => after_change a b⟩

#print axioms Paper.firstTwo
#print axioms Paper.transition
#print axioms Paper.loads
end Paper
