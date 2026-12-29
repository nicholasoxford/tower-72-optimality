# A Lean proof of global optimality for the discrete 72-bar tower

**[Nicholas Oxford](https://orcid.org/0009-0002-1234-468X)** · [Hexagon preprint](https://hexagonmath.org/2612.11581v1) · Lean 4.24.0 · [Release v1.0.0](https://github.com/nicholasoxford/tower-72-optimality/releases/tag/v1.0.0) · [DOI 10.5281/zenodo.25769677](https://doi.org/10.5281/zenodo.25769677)

[Preprint (PDF)](paper/Tower-72-Preprint.pdf) · [LaTeX](paper/Tower-72-Preprint.tex) · [Proof audit](docs/audit.md) · [Verification](docs/verification.md) · [Cite](CITATION.cff)

How light can a 72-bar tower be if every member must come from a fixed catalog? For the two-load, 64-section benchmark without Euler buckling, **exactly three assignments attain 389.33416973 lbm**. Earlier researchers reported these designs. The contribution here is the proof over all $64^{16}=2^{96}$ assignments, the complete classification at the first two masses, and the exact threshold at which a lighter design becomes feasible.

| Horizontal roof limit | Result | Attaining designs |
| --- | --- | --- |
| 0.25 in | Minimum of 389.33416973 lbm | W₁, W₂, W₃ |
| 0.25 in | Next distinct feasible mass of 389.45787362 lbm | R₁, R₂, R₃ |
| From the exact switch through 0.250010 in, inclusive | Minimum of 389.07016973 lbm | T alone |

Masses in the table are rounded. The exact first two values are

$$
M_* = (130200 + 102288\sqrt{5} + 21504\sqrt{2})/1000, \qquad
M_R = (129000 + 102288\sqrt{5} + 22440\sqrt{2})/1000.
$$

The three W designs differ only in which of the lowest three stories has the thinner side braces. The competing design T saves exactly 0.264 lbm. Its two loaded-corner horizontal components exceed the nominal limit by about **0.23749 micrometres**. Rounding the displacement to four decimal places would hide the violation.

The exact switch $d_*$ is the Case I loaded-corner x displacement of T. In inches,

$$
0.2500093498682694 < d_* < 0.2500093498682695.
$$

A design lighter than $M_*$ exists **if and only if** the limit is at least $d_*$. The three W designs remain the only minimizers from 0.25 in up to, but excluding, the switch. No classification above 0.250010 in is claimed.

## Read the proof

| Question | Lean entry points in namespace `Tower` |
| --- | --- |
| Which designs, loads and constraints count? | [Model](lean/Model.lean), [Physical](lean/Units.lean), [AtLimit](lean/Limit.lean), [design_count](lean/Cardinality.lean) |
| Why does the search retain every feasible contender? | [necessary](lean/Sound.lean), [windowNecessary](lean/WindowSearch.lean), [completeWithTrim](lean/Search.lean), [fastScore_eq](lean/Fast.lean) |
| Is the minimum attained and who ties? | [minimum, classification, optimal_design_count](lean/Tower72.lean) |
| What is the second mass and who attains it? | [second_minimum, second_iff, seven_iff](lean/Results.lean), [runner_distinct](lean/WindowMass.lean) |
| When does the optimum change? | [switch, switch_bounds](lean/WindowPrimal.lean), [first_change, before_change, after_change](lean/Results.lean) |

Virtual work gives a necessary inequality whose terms depend on individual groups of members. Integer bounds allow entire branches to be excluded. Exact algebraic displacements establish attainment. The [audit](docs/audit.md) explains the proof and the [prior work](docs/sources.md) identifies the published assignments and the benchmark. No historical priority is claimed.

## Reproduce

Download the [complete distribution](https://github.com/nicholasoxford/tower-72-optimality/releases/download/v1.0.0/tower-72-optimality-1.0.0.zip) or use a fresh checkout of [the tagged commit](https://github.com/nicholasoxford/tower-72-optimality/tree/8441a4a03ea771e6602eed33ae021848e0bf0146). With Git, Bash, Python 3.10+ and [elan](https://github.com/leanprover/elan) installed, run these commands in the project root.

```sh
python3 scripts/integrity.py  # Original files and checksums
python3 scripts/physical.py   # Separate exact check of all seven designs
bash scripts/verify.sh        # Full build and both certificate rejection tests
bash scripts/paper.sh         # Optional pdfLaTeX build
```

The [macOS](evidence/lean.log) and [Linux](evidence/linux-lean.log) builds each compiled all 31 modules, matched all 26 original axiom reports and passed [three downstream checks](evidence/statements.log). Both rejected the two intentionally corrupted certificates. See the [Lean run](https://github.com/nicholasoxford/tower-72-optimality/actions/runs/52617137244) and [source and manuscript run](https://github.com/nicholasoxford/tower-72-optimality/actions/runs/52617137470) for v1.0.0.

The [supplemental search check](docs/verification.md#additional-search-check-on-the-default-branch) on this branch uses a different traversal and the full integer inequalities. It recovered the same three and seven candidates from the release inputs.

**Trust and scope.** The finite checks use `native_decide`, so Lean’s native compiler and evaluator are trusted. The main proofs use `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. There are no added project axioms or unfinished proofs. The model assumes linear elasticity, ideal pins and fixed geometry. It excludes buckling and self-weight loads. It offers no construction safety certification.

**Research status.** OpenAI’s ChatGPT and Codex assisted extensively with the mathematics, formalization, computation, audit and manuscript. The author checked parts of the mathematics and Lean code. Independent human peer review is invited. [Apache 2.0](LICENSE) covers the code, certificates and documentation. The [paper and TeX](paper/LICENSE.md) are CC BY 4.0. See [NOTICE](NOTICE) and the [original files](archive/).
