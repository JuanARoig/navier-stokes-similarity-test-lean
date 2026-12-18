# Angular transfer and residual tests for Navier–Stokes similarity profiles

This Lean 4 project studies explicit trials for the unforced three-dimensional similarity equations. **The general existence and blow-up questions remain open in this project.**

[Angular study](PAIRS.md) · [Lean range theorem](SimilarityObstruction/ZonalRange.lean) · [Prior work](PRIOR_ART.md#angular-interactions-and-radial-range) · [Verification log](verification.log) · [Apache 2.0](LICENSE)

## Shell rigidity and a necessary certificate bound

Can an arbitrarily strong steady flow cancel the momentum error of a single standing wave? [The shell theorem](audit/SteadyBackground.lean) rules out exact cancellation for the degree-19 angular field below, with any smooth stationary background and any regular sign-reversing radial envelope nonzero somewhere on the shell. This extends the class of fields while giving a qualitative conclusion.

For approximate profiles, [a separate theorem](audit/CellTest.lean) proves that a valid cell system must have one parameter where **all** admissible weak residual tests meet an explicit bound. To reject a family by this test, every parameter must fail at least one test. The verification covers the implication. Applying it still requires certified integral bounds.

[Theorems and separate verification commands](audit/README.md) · [Shell replay](audit/steady.log) · [Certificate test replay](audit/moving.log) · [Earlier results in the literature](PRIOR_ART.md#shell-rigidity-and-the-common-parameter-test)

## Angular transfer on a shell

Which changes can two zonal poloidal modes make to a prescribed degree-19 toroidal component? In the reduced latitude calculation, the interaction with primary radial amplitude $f$ has the form

$$
\frac{A(r)(f(r)+r f'(r)) + T(r) f(r)}{r}.
$$

The [exact angular integrals](SimilarityObstruction/PolarPair.lean) for degrees 6 and 10 give an invertible pair of coefficient rows. On $0<L\le R$, prescribe differentiable $A$ with $A(L)=A(R)=0$ and continuous $T$. The [range theorem](SimilarityObstruction/ZonalRange.lean) proves that differentiable radial amplitudes for degrees 6 and 10, zero at each endpoint, can realize the two coefficients exactly if and only if

$$
\int_L^R rT(r)\,dr=0.
$$

The proof reconstructs both radial amplitudes. This is a result about the stated latitude kernels and the poloidal divergence relation. The endpoint condition is on the radial amplitudes alone. Smooth gluing, the full Cartesian projection and the other momentum components require additional work.

A second [calculation](SimilarityObstruction/PairMomentum.lean) proves an even quartic formula for the squared momentum residual of perturbations in one nontrivial rotation character, under explicit transformation hypotheses. The [cost bounds](SimilarityObstruction/PairCost.lean) connect it to a signed adjoint test.

In our [numerical study](PAIRS.md), the two zonal corrections separately interact with the degree-19 field. A half step from the refined background lowers the full squared shell residual from 231.910857 to 231.908652. The real normalized transport changes from about −0.000002002 to −0.000002535, far from the cancellation target of −1. The [reproduction scripts](PAIRS.md#reproduce) use our own fits. Lean checks the identities and implications, while the coefficient searches and quadrature are floating-point experiments.

## Pressure-independent test on a ball or shell

A separate result excludes a particular analytic trial for the three-dimensional unforced Navier–Stokes equations in similarity variables. **Prescribing the velocity on just one ball or one spherical shell forces a nonzero error over a full period**, even when the velocity elsewhere and the spatially smooth pressure are free.

The result concerns the field below. The general existence and blow-up questions are outside this theorem. There is no assertion that Alpöge and Buckmaster's numerical profile agrees with this field.

[Main estimate](SimilarityObstruction/Period.lean) · [Exclusions](SimilarityObstruction/Exclusion.lean) · [Examples](Tests.lean) · [Literature comparison](PRIOR_ART.md) · [Verification log](verification.log)

### The field and the estimate

For $x=(x_1,x_2,z)$, let $w=x_1+i x_2$, $\rho=|x|^2$ and $k=2\pi/P$ for a positive period $P$. Define

$$
A(x)=(z\,\mathrm{Im}(w^{18}),\,z\,\mathrm{Re}(w^{18}),\,-\mathrm{Im}(w^{19})),
\qquad
U(s,x)=\frac{\cos(k(s-\log(1+\rho)))}{(1+\rho)^{10}} A(x).
$$

The [polynomial](SimilarityObstruction/Angular.lean) is homogeneous of degree 19, harmonic, divergence-free and tangent to spheres. Let $W$ agree with $U$ for every time on **either** $|x|<3$ **or** $64<|x|<80$. The [residual](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/Defs.lean#L47-L49) is

$$
R(W,p)=\partial_s W+\tfrac12 W+\tfrac12(x\cdot\nabla)W-\Delta W+(W\cdot\nabla)W+\nabla p.
$$

For $k\ge 17$, any pressure smooth in space at each time and a jointly measurable residual, the proof gives

$$
\int_0^1\int_{\mathbb R^3}\|R(W,p)(P\sigma,x)\|^2\,dx\,d\sigma \ \ge\ 0.0000072.
$$

The integral uses normalized time and full spatial volume. All displayed numerical thresholds in the theorems are exact rationals. The theorem assumes exact agreement on an open region for all times. Matching finitely many samples cannot establish that hypothesis.

### Four regional conclusions

All four statements below are in `IndependentAudit.Tail.Mode`.

| Declaration | Meaning |
|---|---|
| [`raw_period_floor`](SimilarityObstruction/Period.lean) | The full-period squared residual has the lower bound above. |
| [`no_exact_zone`](SimilarityObstruction/Exclusion.lean) | At $P=0.36$, agreement on either region excludes an exact solution, for every spatially smooth pressure. |
| [`cell_correction_floor`](SimilarityObstruction/Corrected.lean) | Under the pinned cell-system condition, retaining a region forces a large correction at any admissible parameter meeting the hypotheses. |
| [`reject_small_correction`](SimilarityObstruction/Exclusion.lean) | A small combined correction excludes such an instance at parameter zero for $P=0.36$. |

The last two statements need the specified measurability assumptions. The cell certificate controls a **corrected** defect $D=R+C$. Here $C$ combines the discrepancies in second derivatives and pressure gradients with the actuator terms. The [bridge](SimilarityObstruction/Bridge.lean) keeps these terms explicit. The [certificate bound](SimilarityObstruction/Bounds.lean) requires $\int\|D\|^2 < (0.00044892)^2$. Completing a square gives

$$
\|R\|^2 \le 6\|D\|^2+1.2\|C\|^2.
$$

Consequently any such instance would need $\int\|C\|^2>(0.00223)^2$. This says nothing about the size of the correction in a general certificate. No certificate data are supplied or verified.

### Proof outline

1. [Pair opposite phases](SimilarityObstruction/Projection.lean). On the selected region the velocity changes sign after half a period. The quadratic transport term stays the same and cancels in the difference of the two residuals.
2. Multiply the linear part by a smooth radial cutoff supported in the region. The resulting test field is compactly supported and divergence-free. Integration by parts removes the pressure from its spatial pairing with the residual.
3. [Repeat a quarter period later](SimilarityObstruction/Bulk.lean). The linear coefficient has the form $\alpha\cos\theta+\beta\sin\theta$. Squaring and adding the two shifted coefficients gives $\alpha^2+\beta^2$. Each of the following test balls independently forces a lower bound of $0.0000288$ on the sum of four spatial integrals.

   | Prescribed region | Test ball center | Radius | Lower bound on $\alpha\|A\|$ inside |
   |---|---|---:|---:|
   | Core | $(0,2,1/2)$ | $1/10$ | $0.06$ |
   | Shell | $(0,70,16)$ | $6$ | $0.00013$ |

4. [Integrate the starting time](SimilarityObstruction/Period.lean) over one quarter of a normalized period. The four translated intervals cover the entire period. The two regions give alternative tests, with no addition of their bounds.

A separate [circle calculation](SimilarityObstruction/Meridian.lean) proves a pointwise obstruction. The full-volume proof above does not rely on inferring volume from a circle.

## Reproduce

For the shell rigidity and common-parameter proofs use the [separate audit instructions](audit/README.md#reproduce). The commands below cover the angular transfer and pressure-independent tests in the root library.

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. From the repository root run

```sh
lake exe cache get
lake build SimilarityObstruction
python3 verify.py
```

Lake resolves the pinned dependencies. The first command retrieves the Mathlib build cache. The project uses Lean 4.33.1. The verifier checks dependency revisions and clean dependency checkouts, runs [four examples](Tests.lean), checks all 286 local theorem axiom reports, and replays the imported proof declarations beyond Mathlib with Lean's own kernel. The trusted base includes Lean and the pinned Mathlib environment. The [driver](Replay.lean) uses Lean's internal replay API and is separate from the proof library. It reports any compiler-generated unsafe or partial helpers excluded from replay.

## Sources and license

The [pinned upstream repository](https://github.com/tristanbuckmaster/navier-stokes/tree/ad53419de079eb8f95f60313473374624a348546) supplies the Cartesian definitions, pressure integration lemma and certificate interface. The package imports them as a separate Lake dependency. The [literature comparison](PRIOR_ART.md) identifies prior methods and the limits of the search. This project was developed with assistance from OpenAI Codex.

See the [angular study](PAIRS.md#reproduce) for the optional NumPy checks. The original files here are licensed under [Apache 2.0](LICENSE). External dependencies retain their own terms. See [NOTICE](NOTICE).
