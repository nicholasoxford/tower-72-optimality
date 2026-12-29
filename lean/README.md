# Global optimality of the discrete 72-bar tower

Nicholas Oxford · 29 December 2026 · Research manuscript for independent review

Read `paper/Tower-72-Preprint.pdf` for the mathematical argument, member grouping, exact catalog, design vectors and bibliography. The full formal statements are in `Tower72.lean` and `Results.lean`. All theorem names below are in namespace `Tower`.

## Claims

| Claim | Lean declaration |
| --- | --- |
| There are 79,228,162,514,264,337,593,543,950,336 distinct legal assignments | `design_count`, `catalog_power`, `assignment_iff` |
| Every feasible tower weighs at least (130200 + 102288√5 + 21504√2)/1000 lbm | `lightest` |
| This is a minimum, attained by exactly W1, W2 and W3 | `minimum`, `classification`, `optimal_design_count` |
| The nominal mass rounds to 389.33416973 lbm | `decimal_bounds` |
| The equilibrium displacement for a given feasible tower and load is unique | `equilibrium_unique`, `unique_response` |
| The next distinct feasible weight is (129000 + 102288√5 + 22440√2)/1000 lbm | `second_minimum`, `runner_mass_bounds` |
| Its complete set of minimizers is R1, R2 and R3 | `second_iff`, `runner_distinct` |
| At the wider cutoff of 389.458 lbm and 0.250010 in, the feasible designs are W1–3, R1–3 and T | `seven_iff` |
| T exceeds the nominal displacement limit | `challenger_fails`, `switch_bounds` |
| For any real roof limit x, a design below the original minimum exists iff x ≥ switch | `first_change` |
| From 0.25 in to just below switch, W1–3 remain the only minimizers | `before_change` |
| From switch through 0.250010 in, T alone wins and saves exactly 0.264 lbm | `after_change`, `mass_drop` |

The exact threshold `switch` is a real algebraic number defined in `WindowPrimal.lean` using the physical displacement at the loaded corner of T. Lean encloses it strictly between 0.2500093498682694 and 0.2500093498682695 inches. The original problem has no numerical feasibility tolerance. No uniqueness result above 0.250010 inches is asserted.

## Reproduction

Use a fresh extraction, Lean 4.24.0 with Lake, mathlib v4.24.0 and Python 3.10 or later. With elan, Git and a POSIX shell installed, run the following from this directory. Dependency downloads require network access. The first command is an optional integrity check on Linux. On macOS use `shasum -a 256 -c SHA256SUMS`.

```sh
sha256sum -c SHA256SUMS
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Data.Real.Sqrt Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination \
  Mathlib.Algebra.BigOperators.Ring.Finset
lake env python3 rebuild.py
```

The last command deletes local project .olean outputs and invokes Lean on every project module in dependency order. It rejects missing or unexpected main axiom reports and checks compiler exit codes. Success ends with `31 modules checked.` The same sources are registered as roots in `lakefile.toml`. Use a fresh build when changing any of the four text inputs, which enter the source through `include_str`.

The archived run and a second clean extraction used the release Lean binary on x86-64 Linux and locally cached mathlib dependencies via LEAN_PATH, running `python3 rebuild.py` in the extracted source directory. The Lake configuration was parsed separately. A fresh online dependency download was not part of that run. No project binaries are supplied. The compiler version, theorem statements and axiom output are in `logs/lean.txt`. See `logs/lean-recheck.txt` for the second local build. Both use the same toolchain and cached dependencies.

### Additional checks

```sh
sh reproduce.sh
lake env python3 test_rejection.py
```

The first command needs only Python and standard shell utilities. It regenerates the four text files in a temporary directory, compares the bytes and runs a separate implementation of the integer search. The second command runs after the Lean build. It adds one unit to a force and to a displacement numerator in disposable copies. Lean must reject both altered certificates. See `logs/python.txt` and `logs/rejection.txt`. The Python scripts produce evidence for inspection. The Lean proofs read the integer data directly and check their required mathematical properties.

To rebuild the paper, run `tectonic Tower-72-Preprint.tex` in `paper/`.

## Audit guide

1. **Model.** Read `Model.lean` for the 20 nodes, fixed base, signed rows, two applied loads, catalog and W designs. `Units.lean` defines `Physical` and `weight` from inches, kips, ksi and lbm. `Mass.lean` proves the explicit density–area–length sum equals the grouped objective. `Cardinality.lean` counts a finite set of distinct assignments. `Rigidity.lean` proves uniqueness by a triangular subsystem and strain energy.
2. **Necessary inequalities.** `Cuts.lean` defines integer certificates, the trial fields, scores and caps. `Bounds`, `Gauge`, `Algebra`, `Work`, `Combine` and `Sound` prove their validity. The key implication is `necessary`. The two selected response bounds serve only for exclusion. The final validation checks every physical constraint for each winning design.
3. **Coverage.** `Search.lean` proves that every passing assignment survives trimming and traversal. `Fast.lean` proves equality of the optimized score to the mathematical one. `Data` and `Validate` load and validate the 16 rows. `FastReplay`, `FinishDFS` and `Optimal` connect the finite result to a global lower bound. An empty output could never prove attainment on its own.
4. **Attainment.** `PrimalRad`, `PrimalCore` and `Primal` verify exact displacements in the basis 1, √2, √5, √10. `Tower72` combines both directions. `minimum` asserts membership and a lower bound over the actual set of feasible masses.
5. **Extension.** `Window` and `Limit` vary only the displacement limit, with `atQuarter` restoring the original model. `WindowSearch` proves the wider inequalities and `WindowReplay` checks the 17-row traversal. `WindowMass`, `WindowRad` and `WindowPrimal` verify R1–3 and T. `Results` proves the second mass and first transition using the seven-design classification and monotonicity.

### Certificate encoding

- Design entries run **roof to base** in groups of three per story, encoded as (A,B), (C,0), (D,0). The paper lists the same areas **base to roof**. Codes are in thousandths of a square inch. W1 has the thinner side braces on the lowest story.
- `cuts.txt` holds 16 rows. `extra_cut.txt` adds the last row for the expanded search. Each row contains three nonnegative weights, followed by two blocks of 128 signed integers. Each block has 72 balanced force quantities, 48 trial translations and eight coefficients for local corrections. Force blocks start at the base. The reference designs in `create_cuts.py` only suggest trial fields.
- `witnesses.txt` contains six lines for W1–3 and `extra_vectors.txt` has eight for R1–3 and T. Each design uses Case I followed by Case II. A row gives a positive common denominator and 48 quadruples. The coordinates run from the lowest free level upward, with corners (−,−), (+,−), (+,+), (−,+) and axes x, y, z. Multiply the resulting normalized vector by 3/100 for inches.
- The Python search reports 16,486 internal nodes and 3 survivors for the nominal cutoff, then 19,996 internal nodes and 7 survivors for the wider cutoff. These are operational statistics of the supplemental search. The earlier 118,071 complete assignments referred to a different pruning method.

## Trust and scope

The formal model uses ideal linear axial bars, the 64-section grouped catalog, the two specified load cases, ±25 ksi stresses and bounds on both horizontal components at all four roof nodes. It excludes Euler buckling, geometric changes, additional loads and altered material assumptions. The comparison with the published specification is a human-auditable modeling step. This is a benchmark theorem, with no construction safety certification.

There are no placeholders or new project axioms. The finite checks use `native_decide`. The reported dependencies for the main results are `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. This means Lean's native compiler and evaluation machinery are part of the trusted base. The project does not claim kernel-only reduction of all computations. The data generators and Python replay are outside this trusted base.

AI tools assisted the research, implementation and drafting. The manuscript awaits independent review. Its bibliography links the published benchmark and earlier designs.
