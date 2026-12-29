# Benchmark and attribution

The paper studies the two-load, **no Euler buckling** instance. Related truss examples use different catalogs, displacement tests or buckling constraints. A weight in a results table alone cannot establish that two problems coincide.

## What earlier work establishes

1. [Shahabsafa et al. (2018)](https://doi.org/10.1007/s00158-018-2099-8). The [Michigan manuscript](https://websites.umich.edu/mdolaboratory/pdf/Shahabsafa2018a.pdf) provides the material constants in Table 2, the two loading cases and horizontal component bounds in §5.1.2, the geometry in Fig. 2, the no-buckling comparison in §5.4.2 and Table 11, and the 64 areas in the appendix. All 64 entries agree on multiplying by 1,000. The 32.61% gap after 120 hours refers to that full-MILO run. It measures neither the quality of every earlier solution nor the separation of the first two masses.
2. [Pham, Nguyen Dang and Nguyen (2024), Table 10](https://onlinelibrary.wiley.com/doi/10.1155/2024/4216718). Comparing all 16 entries per column in base-to-roof order gives the mapping below. It credits reported assignments without asserting who first found them.
3. [Nguyen et al. (2026)](https://www.techscience.com/CMES/v147n1/67157/html) flag the 389.070 lb CETDE result as violating constraints in their 52-bar and 72-bar comparison. The exact switch and the proof excluding *every* lighter assignment below it are separate questions.

| Table 10 column labels | Design in this paper | Story with 0.442 in² side braces |
|---|---|---|
| IMBA, hGMO | W₁ | 1 |
| aeDE, MOCA | W₂ | 2 |
| MGA | W₃ | 3 |
| CETDE | T | 2 |

The Shahabsafa comparison counts groups from the roof. The Pham table and the paper’s Table 2 start at the base. In the Lean data a story is encoded as three pairs in roof-to-base order. The solution vectors, by contrast, start at the lowest free level.

## Method references

4. [Stolpe (2016)](https://doi.org/10.1007/s00158-015-1333-x) surveys discrete truss optimization.
5. [Rasmussen and Stolpe (2008)](https://doi.org/10.1016/j.compstruc.2007.05.019) describe parallel cut-and-branch for topology design. The [DTU record](https://orbit.dtu.dk/en/publications/global-optimization-of-discrete-truss-topology-design-problems-us/) gives the full first author name, Marie-Louise Højlund Rasmussen, explaining the difference between the manuscript initials and Crossref’s abbreviated M.H.
6. [Brütting, Senatore and Fivet (2022)](https://doi.org/10.1007/s00158-022-03325-7) benchmark mixed-integer formulations for sizing and topology. The [publisher’s correction](https://doi.org/10.1007/s00158-022-03452-1) records production corrections incorporated into the original article. The proof uses no numerical results from it.
7. [Fakhimi et al. (2022)](https://doi.org/10.1007/s11081-021-09672-6) analyze multi-load sizing and extend the neighborhood search.
8. [Parés et al. (2006)](https://doi.org/10.1016/j.cma.2004.10.013) study bounds on linear functionals for elasticity. The finite-dimensional square identity used here is derived in the paper.

The eight DOI records were compared with the bibliography on 29 December 2026. The names of Pham’s coauthor follow the full publisher byline here. The targeted source check does not establish historical priority. The repository makes no claim of discovering the original winning designs, a first-ever result, or independent human peer review.
