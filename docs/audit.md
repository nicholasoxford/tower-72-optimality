# From the benchmark to the theorems

The check has three parts. Read the [eight-page argument](../paper/Tower-72-Preprint.pdf), inspect the [physical predicate](../lean/Units.lean) and compare the [downstream statements](../audit/Statements.lean). All project declarations below are in namespace `Tower`.

## 1. What is quantified?

The domain contains 16 independently chosen sections from one 64-element catalog. Each story contributes one pair of post and brace areas, one edge area and one diagonal area. [Cardinality](../lean/Cardinality.lean) proves the cardinality of a finite set of distinct assignments, including the encoding constraint on unused entries. It gives 64¹⁶ = 2⁹⁶. This is the size of the design space before exclusions.

[Model](../lean/Model.lean) numbers four corners per level, counterclockwise from (−1,−1). A fixed base and four free levels give 48 translations. Each story has 4 posts, 8 face braces, 4 edges and 2 diagonals. The roof starts at coordinate 36. Case I has forces (5,5,−5) kip at that corner. Case II has −5 kip at each roof z component. Both loads are required. The stress limit is ±25 ksi for all 72 members, and each roof x and y component is bounded separately in absolute value.

Scaling the displacement by 0.03 in and the row by 60 in gives stress 5 times the normalized projection divided by the squared grid length. This yields the stress test in `Admissible`. The four stiffness multipliers for integer codes are 800, 32√5, 100 and 25√2. [Units](../lean/Units.lean) and [Limit](../lean/Limit.lean) prove both directions of the conversion. [Mass](../lean/Mass.lean) identifies the objective with the sum of density times section times length. The two-load predicate varies only the roof limit. It becomes the original predicate at 1/4 in.

## 2. Can pruning remove a feasible assignment?

With a balanced dual field, expansion of the square in Eq. (8) cancels the trial energy and dual energy. The mixed terms use equilibrium and twice the dual force balance. The remaining expression is exactly the measured output. Dropping the squares gives a lower bound. [Algebra](../lean/Algebra.lean) proves the scalar form with a positive stiffness lower bound. The penalty uses the upper stiffness on the trial term and a ceiling on the dual term. Both weaken the exclusion test in the safe direction.

[Work](../lean/Work.lean) proves the locality of the trial correction. Above the corrected story its displacement difference is orthogonal to the member direction, below it the displacement is zero. The total inequality therefore splits into per-group scores. [Gauge](../lean/Gauge.lean) bounds the two measured responses. [Sound](../lean/Sound.lean) and [WindowSearch](../lean/WindowSearch.lean) give the necessary inequalities for the nominal and enlarged windows. Nonnegative combination and flooring preserve necessity, including for negative scores.

[Search](../lean/Search.lean) normalizes against each domain minimum, so every residual cost is nonnegative. A passing continuation survives both the initial trim and each budget subtraction. The theorem `completeWithTrim` supplies this direction. [Fast](../lean/Fast.lean) proves the optimized score is equal to the defining score. [FastReplay](../lean/FastReplay.lean) and [WindowReplay](../lean/WindowReplay.lean) use native evaluation to bound the survivors. Inclusion alone would not prove that any listed design is attainable.

## 3. Are the listed designs feasible?

The exact vectors have coefficients in ℚ(√2,√5). [PrimalCore](../lean/PrimalCore.lean) and [WindowRad](../lean/WindowRad.lean) turn coefficient tests and directed bounds into real equations and inequalities. [Rigidity](../lean/Rigidity.lean) uses positivity and a triangular 48-row subsystem to rule out another response. [WindowPrimal](../lean/WindowPrimal.lean) defines the threshold from the loaded x coordinate and proves it is necessary and sufficient for T.

The seven-design equivalence holds for mass at most 389.458 lbm and limit 0.250010 in. T fails the nominal test. Removing it leaves precisely the three W and three R assignments in that mass range. Any improvement below the switch would lie in that window and would have to be T. At and above the switch T witnesses an improvement by monotonicity. Its uniqueness as minimizer is asserted only through 0.250010 in. See [Results](../lean/Results.lean).

A separate [substitution check](../scripts/physical.py) constructs the members from node pairs in inches, uses the Table 2 designs, and tests unnormalized nodal forces, stresses and displacements using rational arithmetic with directed radical bounds. It imports no generator or project module. It checks attainment and mass, while the Lean proof establishes coverage.

## Limits of this audit

The downstream statements reuse the project’s physical primitives and designs. They check exact theorem types, without proving equivalence to an independently formalized engineering specification. Comparing the model to the [published benchmark](sources.md) remains an interpretive step. This AI-assisted technical audit is distinct from human peer review. Native evaluation trusts Lean’s compiler. Results concern a mathematical benchmark with no Euler buckling, self-weight, geometric nonlinearity or numerical feasibility allowance. They do not certify a structure for construction.
