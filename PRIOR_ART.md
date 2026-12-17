# What the result contributes

The contribution is a reproducible, candidate-specific test. It gives an explicit full-period lower bound from exact local agreement on either one of two spatial regions. It also gives a necessary correction size in an existing Lean certificate interface. It makes no priority claim for the individual methods.

## Comparison with earlier work

| Source | Connection | Scope of the result here |
| --- | --- | --- |
| [Chae and Wolf, Theorem 1.3](https://arxiv.org/pdf/1610.09464#page=3) | A nonexistence result for backward discretely self-similar Navier–Stokes solutions with a bound and a scaling factor sufficiently close to one. | We prescribe the field on an open spatial region at all times and estimate a residual even for inexact fields. There is no exclusion of general discretely self-similar solutions. |
| [Gauger, Linke and Schroeder](https://arxiv.org/pdf/1808.10711#page=10) | The Helmholtz decomposition separates gradient forces from their divergence-free component. | The test field is explicitly supported in the prescribed region. Integration by parts removes the pressure term for each phase. |
| [Rummler and Thäter](https://arxiv.org/abs/2408.06948) | Toroidal and poloidal fields on balls and annuli are standard tools for the Stokes eigenvalue problem. | The specific degree-19 polynomial is multiplied by a radial factor with a logarithmic phase. The proof deals with the nonlinear similarity residual. |
| [Turton, Tuckerman and Barkley](https://arxiv.org/pdf/1501.06968#page=8) | Monochromatic oscillations in systems with quadratic nonlinearities have a special fundamental-frequency balance. | Opposite phases cancel transport. A second pair shifted by a quarter period yields a spatial lower bound independent of the starting phase. |
| [Pauly and Repin](https://arxiv.org/abs/1810.12555) | Functional a posteriori estimates for the stationary Stokes problem include computable error estimates. | We lower-bound an unsteady momentum residual. We make no estimate of distance to an exact flow. |
| [Alpöge and Buckmaster](https://github.com/tristanbuckmaster/navier-stokes/tree/ad53419de079eb8f95f60313473374624a348546) and [BlowupZoo](https://github.com/lean-dojo/BlowupZoo) | The former supplies the operator and the conditional certificate formalization. The latter describes a port of that formalization. | The test uses an independently chosen analytic trial. We have no evidence that the authors' profile agrees with this trial on either open region. |
| [Petrillo and Glimm](https://arxiv.org/abs/2609.23868) | A proposed search for blow-up via anomalous dissipation and energy flux. | Their energy defect and our squared residual of a candidate are different quantities. |

## Search limits

The comparison on 17 December 2026 covered research papers and public repositories. Search terms combined backward discrete self-similarity, periodic Leray equations, pressure-robust estimates, toroidal harmonics, monochromatic quadratic flows and quantitative residual bounds. Lean code searches included `SimilarityResidual` and `CellSystemCondition`. GitHub code search has incomplete coverage, including of the upstream development itself.

I found no earlier publication or public Lean proof of the same field, two alternative regions, explicit constants and certificate implication in combination. That is a limited search result. Comparable arguments may exist with different terminology or constants. This is a research artifact with machine-checked statements, without a claim of independent mathematical peer review.
