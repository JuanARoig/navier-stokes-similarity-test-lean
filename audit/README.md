# Two tests for unforced similarity profiles

[Shell proof](SteadyBackground.lean) · [Certificate test](CellTest.lean) · [Comparison with prior work](../PRIOR_ART.md#shell-rigidity-and-the-common-parameter-test) · [Reproduction](#reproduce)

The first test rules out an exact velocity on an open shell. The second gives a necessary inequality for a family of approximate profiles in a specific certificate framework. Each test has its own hypotheses. Neither proves existence or blow-up for general data.

## A sign-reversing wave on a steady background

Let $r=|x|^2$ be **squared radius**, $w=x_1+i x_2$ and $z=x_3$. Write

$$
A(x)=(z\,\mathrm{Im}(w^{18}),z\,\mathrm{Re}(w^{18}),-\mathrm{Im}(w^{19})).
$$

On the region $r\in I$ for an open set $I$, suppose that at every time

$$
W(s,x)=V(x)+F(s,r)A(x),\qquad F(s+H,r)=-F(s,r).
$$

Here $V$ is any smooth stationary vector field. The shift $H$ is fixed and the sign identity holds for all real $s,r$. [RegularEnvelope](RadialPlane.lean) requires smoothness in squared radius and differentiability in time at every nonnegative squared radius. Each pressure slice must be spatially $C^2$.

**If $F$ is nonzero at any time and any positive squared radius in $I$, the similarity momentum residual is nonzero somewhere in this region.** The theorem [`steady_shell_exclusion`](SteadyBackground.lean) imposes no constraint on $W$ outside the region. The background can be large and need not have any rotational symmetry. When $V$ is divergence-free, `withSteady_div` proves incompressibility of the sum.

To see why steady transport cannot solve the equation, assume the residual vanishes. Add the equations at $s$ and $s+H$, then subtract the corresponding sum starting at $t$. The mixed transport cancels in each pair, and the subtraction removes the steady terms. On the meridian $(a,0,b)$ the first and third components of the linear wave terms vanish. For $G(r)=2(F(s,r)^2-F(t,r)^2)$, equality of mixed pressure derivatives [forces](RadialRigidity.lean)

$$
720G(r)+(36b^2+38a^2)G'(r)=0,\qquad r=a^2+b^2,\quad ab\ne0.
$$

Evaluate at $(a,b)=(u,2u)$ and $(2u,u)$ with $u=\sqrt{r/5}$. The coefficients of $G'$ differ, so both $G'$ and $G$ vanish at $r$. Thus $F^2$ is constant in time there. Continuity and the sign change force $F$ through zero.

For $V=0$, [`radial_rigidity`](RadialRigidity.lean) dispenses with the sign change. The results give no uniform positive tolerance for approximate solutions. Independent time-dependent angular components lie outside this argument.

## A single parameter must pass every test

[`viable_cell`](CellTest.lean) assumes the upstream `CellSystemCondition` at the [pinned revision](https://github.com/tristanbuckmaster/navier-stokes/tree/ad53419de079eb8f95f60313473374624a348546/lean). It produces **one** parameter $q_\ast$ at which the following bound holds for **every** admissible test and its bounds $b,\rho$. Write $P,W$ for that member's period and profile.

$$
|S(W,P;\phi)|\le 0.016944(\rho+b)+0.000077.
$$

* $S$ is [`raw`](WeakCorrection.lean), the weak similarity residual of the original approximate velocity, without pressure or actuator terms.
* The test $\phi$ is smooth, compactly supported in space and time, and divergence-free. Its time periodization $\zeta$ must satisfy the adjoint field and curl potential assumptions in [`Probe`](CellTest.lean), with $\|\zeta\|_2\le1$ and $\|\nabla\zeta\|_2\le b$ on one normalized period and all of space.
* The number $\rho$ must satisfy either the plain or the azimuthal [transport bound](CellTest.lean) for the [adjoint transport](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/CertCell/StatementDefs.lean#L2723-L2727)

$$
-P^{-1}\partial_\sigma\zeta-\zeta-\tfrac12(y\cdot\nabla)\zeta+
(\nabla W)^\top\zeta-(W\cdot\nabla)\zeta.
$$

Weak integration by parts fixes the diffusion pairing, and pressure drops out. At the [selected parameter](HeldPoint.lean) the original and perturbation multipliers sum to zero. Each may be nonzero. [The perturbation estimates](ForceLimit.lean) bound the linear contribution using the gradient budget $0.016944$ and the quadratic contribution by $0.000077$.

For example, when $\rho+b\le76$, the right side is at most $1.287821$. If **every** parameter admits a test within that budget with $|S|\ge1.29$, [`family_exclusion`](CellTest.lean) rules out the certificate instance. The test may change with the parameter. One failing member of a larger family is insufficient.

[MovingPacket](MovingPacket.lean) constructs tests with variable annulus, logarithmic pitch, phase and angular coefficients. [MovingScreen](MovingScreen.lean) gives a sufficient condition using diagonal dominance of a three-by-three matrix and a one-sided error bound. A numerical application still needs rigorous integral bounds, the comparison with the actual weak residual, and coverage of the entire parameter set. **No numerical family is excluded here.**

## Reproduce

Use Git, Elan, Python 3.10 or later and a POSIX shell. Run from the repository root. The audit uses the upstream project's Lean 4.33.1 toolchain and its Mathlib pin. A first build of the larger suite can take substantial time and disk space.

```sh
ab=$(mktemp -d)
git init -q "$ab"
git -C "$ab" fetch --depth=1 https://github.com/tristanbuckmaster/navier-stokes.git ad53419de079eb8f95f60313473374624a348546
git -C "$ab" checkout --detach FETCH_HEAD
(cd "$ab/lean" && lake exe cache get)
python3 audit/check.py "$ab" steady
python3 audit/check.py "$ab" moving
```

[The checker](check.py) builds the required upstream modules, checks Git revisions, compiles each local suite in a temporary directory with warnings treated as errors, checks the theorem axiom reports, and runs [Lean's kernel replay](../Replay.lean) over the pinned Mathlib environment. Use `--built` to reuse a previously built upstream checkout and `--compile-only` to skip the second kernel pass. Run the suites separately from the [root library](../README.md#reproduce). They share some declarations under different module paths, so importing both into a single Lean environment causes name collisions.

| Suite | Local theorem reports | Declarations replayed beyond Mathlib | Excluded upstream helpers |
|---|---:|---:|---:|
| [steady](steady.log) | 146 | 398 | 0 |
| [moving](moving.log) | 208 | 46,550 | 8 |

The two suites share 85 theorem names. The reports use only `propext`, `Classical.choice` and `Quot.sound`. The moving replay includes 13 alternate proofs and lists eight unsafe or partial compiler-generated helpers skipped by the replay API. Lean and the pinned Mathlib environment are trusted.

For this release the steady replay was repeated in full. The moving suite was recompiled and its reports matched the archived full replay for identical Lean sources and replay driver. These checks concern the mathematical implications. No numerical witness was checked.

Original files are distributed under [Apache 2.0](../LICENSE). See [NOTICE](../NOTICE) for attribution and dependency scope.
