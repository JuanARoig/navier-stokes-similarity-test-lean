# Which angular interactions improve the full momentum residual?

December 17, 2026 · [Exact range theorem](SimilarityObstruction/ZonalRange.lean) · [Verification log](verification.log) · [Prior work](PRIOR_ART.md#angular-interactions-and-radial-range) · [Saved companion trials](experiments/companion_fit.json) · [Direct checks](experiments/results/companion_check.log)

**The most useful tested correction couples the existing degree-19 field separately to axisymmetric degrees 6 and 10.** It improves signed transfer, reduces the unwanted imaginary component and can reduce the complete squared momentum residual with the background held fixed. Its effect is small. The trial still fails the momentum equation.

## Comparison with fixed boundary data

The [two reference fields](experiments/results/reference_check.log) have period $9/25$ and agree with the strain $10^{-5}(x_1,x_2,-2x_3)$ inside radius 22 and our [order-10 exterior expansion](experiments/poloidal.py) beyond 40. This trial is separate from the exact-agreement tests in version 0.1.0. Its numerical coefficients are our own. For the similarity residual $E=\partial_s W+(W+x\cdot\nabla W)/2-\Delta W+(W\cdot\nabla)W+\nabla p$, the objective $J$ integrates $|E|^2$ over the shell $22<r<40$ and averages over time. It includes all three components and all generated harmonics. Write $M=M_N/B$ for the [complex adjoint moment](#signed-test) of advection divided by the boundary moment. Cancellation requires $M$ near $-1+0i$. In particular the stated projection and boundary hypotheses imply $|1+\operatorname{Re} M|<0.000054$ if the projected radial residual integral is at most $10^{-6}$. The projected radial integral and the full shell objective have different normalizations.

| Field | Full $J$ | $10^6\operatorname{Re} M$ | $10^6\operatorname{Im} M$ |
|---|---:|---:|---:|
| [Previous fit](experiments/joint_fit.json) | 231.924620 | −2.001948 | −11.486461 |
| Previous fit plus degrees 6 and 10 | 231.922620 | −2.692901 | −10.580926 |
| Refined radial profile alone | 231.910857 | −2.001531 | −11.486261 |
| Refined plus orders 20 and 39 at amplitude 0.115 | 231.924082 | −2.083774 | −11.486257 |
| Refined plus degrees 6 and 10 at half amplitude | **231.908652** | **−2.534934** | **−10.874374** |
| Same direction at full amplitude | 231.921857 | −3.068338 | −10.262487 |
| Refined plus zonal degree 10 and order 38 | 231.921858 | −3.674581 | −33.563982 |
| Same two modes fitted with zero imaginary change | 231.921857 | −2.559289 | −11.486261 |

The first two rows use the same 48-term radial law. The others replace only the primary radial correction with a 64-term linear least-squares fit and narrow the smoothing width from 0.001 to 0.0002. That replacement explains most of the savings. Both backgrounds were tested with a separate fit of degrees 6 and 10. On the refined background, the half step gives the lowest measured cost **in the table**. The order-38 option gives stronger signed transfer but a larger imaginary mismatch. The half step still leaves about 231.7092 in the degree-19 first time harmonic alone.

## Signed test

For the degree-19 toroidal coefficient in the first time harmonic let $F$ denote the velocity amplitude, $E_{19}$ the residual amplitude and $N$ the advective amplitude. Represent a cosine and sine pair $(f,g)$ by $f-ig$ and take $k=50\pi/9$. Set $L=22$, $R=40$. The projected equation and the adjoint used in this test are

$$
r^2(E_{19}-N)=-r^2F''+(r^3/2-2r)F'+(r^2/2+380+ikr^2)F,
\quad
r^2Z''+(2r+r^3/2)Z'+((1-ik)r^2-380)Z=0.
$$

Use $B=[r^2(Z'F-ZF')+r^3 ZF/2]_L^R$, $M_N=\int_L^R r^2 ZN\,dr$ and $D_Z=\int_L^R r^2|Z|^2\,dr$. [The Green identity](SimilarityObstruction/Adjoint.lean) and [signed test](SimilarityObstruction/Direction.lean) give

$$
|B+M_N|^2\le D_Z \int_L^R r^2|E_{19}|^2\,dr.
$$

The signed threshold above assumes $D_Z>0$ and $|B|^2/D_Z\ge351.108$. The [numerical check](experiments/reference_check.py) gives about 351.108535 for both backgrounds. It uses the regular adjoint branch, the moving phase converted to a fixed time phase, and the [Taylor integrator](experiments/dual_check.py). The analytic implication is checked in Lean. The projection hypotheses and the numerical bound are separate obligations. The computed $J$ is an unweighted squared residual on this shell. It is distinct from the certificate norms in the external development.

## Interactions with the existing order 19

A rotation by $\pi/19$ reverses the primary field in a rotating frame and preserves the new orders 0 and 38. Thus the part of advection which changes sign under this rotation varies exactly linearly in their amplitude. The two new axisymmetric modes cannot generate order 19 with one another. Each acts through the existing order 19. [Companion.lean](SimilarityObstruction/Companion.lean) proves this sign decomposition, the Cartesian advection formula in a frame, the full squared cost expansion and the optimum of a linear functional on a translated Hilbert ball.

### Exact angular coefficients

Let $x=\cos\theta$, $h=\sin\theta$, $\alpha=19\phi$ and $A=(0,h^{18}\sin\alpha,xh^{18}\cos\alpha)$ in the radial, polar and azimuthal frame. Use $fA$ and a zonal poloidal field $(vP,-h uP',0)$ with $P=P_\ell(x)$, $D=r\partial_r$ at fixed time and $u=(2v+Dv)/[\ell(\ell+1)]$. Put $a=v(Df+f)$ and $b=uf$. In the projection onto $A$, the two cross terms of advection give $(I_\ell a+T_\ell b)/r$.

To see the contraction, remove $h^{36}$ and the factor $1/r$. The radial and frame contributions are $aP(\sin^2\alpha+x^2\cos^2\alpha)$. Transport of $A$ in the polar direction adds $-bP'[18x\sin^2\alpha+x(18x^2-h^2)\cos^2\alpha]$. Transport of the zonal tangent contributes $b[(h^2P''-xP')\sin^2\alpha-x^3 P'\cos^2\alpha]$. The azimuthal averages of the two squared trigonometric functions are both $1/2$, also present in the normalization. This gives

$$
I_\ell a+T_\ell b =
\frac{\int_{-1}^{1}(1-x^2)^{18}
 [a(1+x^2)P+b((1-x^2)P''-(18x+20x^3)P')]\,dx}
{\int_{-1}^{1}(1-x^2)^{18}(1+x^2)\,dx}.
$$

| Degree | $I_\ell$ | $T_\ell$ |
|---|---:|---:|
| 6 | $-6103/35260$ | $6783/1763$ |
| 10 | $-29835/580027$ | $1918620/580027$ |

[PolarPair.lean](SimilarityObstruction/PolarPair.lean) verifies the polynomial contraction, derivatives, integral identities, positive denominator and signs. It uses primitives $(1-x^2)^{19}Q(x)$ that vanish at both endpoints. The translation from the Cartesian fields to the displayed spherical expressions is a written calculation. The signs alone do not determine the final change because the time phases and the radial derivatives matter.

[Independent radial evaluation](experiments/polar_check.py) uses these rational coefficients with the fitted radial laws. In the refined full step, degree 6 contributes $-1.109543\times10^{-6}$ to the real change and degree 10 contributes $+0.042736\times10^{-6}$. Degree 10 raises the real moment slightly. Its inclusion allows a larger degree-6 change at the same linearized cost. Their summed complex change [agrees](experiments/results/polar_check.log) with the grid prediction within $8\times10^{-20}$ for both backgrounds.

### Exactly which radial changes are possible?

[The range theorem](SimilarityObstruction/ZonalRange.lean) treats the reduced latitude integrals above. Write $v,w$ for the two zonal radial amplitudes and form

$$
\begin{pmatrix}A\\B_0\end{pmatrix} =
\begin{pmatrix}
-6103/35260 & -29835/580027 \\
323/3526 & 17442/580027
\end{pmatrix}
\begin{pmatrix}v\\w\end{pmatrix}.
$$

The first row gives the radial coupling. The second row divides the tangential integrals by $6\cdot7$ and $10\cdot11$ to enforce the divergence relation. The determinant is $-2520369/5112938005$. The theorem `zonal_projection` identifies the sum of the latitude integrals with the positive normalization times $A(f+rf')+Tf$, where $T=2B_0+rB_0'$. Here $A$ denotes the scalar coefficient of the radial term.

Fix $0<L\le R$, differentiable $A$ vanishing at both endpoints, and continuous $T$, all defined on the real line. Then **there exist radial amplitudes differentiable on the shell with zero radial values at both endpoints and the two prescribed coefficients if and only if**

$$
\int_L^R r T(r)\,dr = 0.
$$

Necessity follows by integrating $(r^2 B_0)'=rT$. For sufficiency set $B_0(r)=r^{-2}\int_L^r sT(s)\,ds$ and apply the inverse matrix. The [example](Tests.lean) excludes $T=1$ on the trial shell. This condition concerns the radial amplitudes. It does not enforce endpoint values of the tangential velocities, matching of higher derivatives, a small momentum residual, or a full solution. In particular, testing $T$ by itself cannot exclude cancellation by the other term $A(f+rf')$.

### Optimization and its limits

[The companion search](experiments/companion.py) first screened 16 degree and order choices, then used eight radial functions per component on selected single modes and pairs. For each degree, the radial, toroidal and pressure amplitudes use Legendre polynomials times the smooth window $\chi(1-\chi)$. The poloidal tangent is determined by the divergence equation. The zonal columns have time indices 0 and 2 with real and imaginary parts for 2. Order 38 uses complex columns with indices 0 and $\pm2$. The base frequency is $k=50\pi/9$ and the moving phase is $\tau=k(s-2\log r)$.

The [solver](experiments/results/companion.log) minimizes the real moment increment $K_R x$ under the linearized bound $2b^\top x+x^\top Hx\le\delta$ with $H$ the Gram matrix of the full first variation. We chose $\delta=-0.002$ on the previous field and $0.011$ on the refined one. Completing the square centers the feasible ball at $-H^{-1}b$. Where indicated we also constrained the imaginary change to be nonnegative. [Validation](experiments/companion_check.py) evaluates the nonlinear cost independently. Along the refined degree-6 and degree-10 direction it found

$$
J(t) \simeq 231.9108574413 -0.0198231518t +0.0308231414t^2
 +2.67506\,10^{-8}t^3 +1.27741\,10^{-12}t^4 .
$$

The half-step comparison and an all-amplitude floor are Lean theorems **conditional on coefficient bounds**. For $J(t)=J_0+at+ct^2+dt^3+et^4$, if $|a|\le0.03$, $c\ge0.02$, $|d|\le4\times10^{-8}$ and $e\ge10^{-12}$, then $J(t)\ge J_0-0.012+0.0005t^2$. If the initial signed moment is at least $-0.000003$ and its slope has magnitude at most $0.000002$, the signed target requires $|t|>499970$. The numbers measured on this line meet the premises in floating point. A rigorous exclusion of the continuum trial would still require enclosures. Simply amplifying this direction is a poor strategy.

## Pairs outside the original rotational symmetry

[Search](experiments/pairs.py) · [Rankings](experiments/results/pairs.log) · [Coefficients](experiments/pair_fit.json) · [Direct 19-sector check](experiments/results/pair_check.log)

The background is invariant under rotation by $2\pi/19$. Choose two azimuthal orders $m,m+19$ with $19\nmid m$ and time frequencies differing by one. A complex perturbation at both orders acquires the same multiplier $w=u^j$ at rotation $j$, with $u^{19}=1$, $u\ne1$. Use the real part as velocity and pressure. In a rotating frame the full residual is

$$
F+t\operatorname{Re}(wH)+t^2(S+\operatorname{Re}(w^2 Q)).
$$

Here $H$ includes the pressure gradient, the linear operator and both cross terms with the background. For the complex velocity $U$, $S=\operatorname{Re}((\overline U\cdot\nabla)U)/2$ and $Q=(U\cdot\nabla)U/2$. Averaging the square over all 19 rotations gives

$$
J(t)=J_0+t^2 c+t^4 d,\quad
c=\int (|H|^2/2+2F\cdot S),\quad d=\int (|S|^2+|Q|^2/2).
$$

These integrals use the same spatial and temporal weights as $J$. The target increment is $t^2K$, obtained from $S$. [PairSymmetry](SimilarityObstruction/PairSymmetry.lean) and [PairOrbit](SimilarityObstruction/PairOrbit.lean) prove the rotation cancellations and the exact orbit identity. [PairMomentum](SimilarityObstruction/PairMomentum.lean) applies it to the original similarity operator assuming the stated transformation rules for the fields and derivatives. [PairCost](SimilarityObstruction/PairCost.lean) sums weighted samples and proves that when $d>0$ there is a descending amplitude exactly when $c<0$. It also bounds the necessary cost increase if $-\operatorname{Re} K\le\eta c$.

* The screen tested 360 combinations with three consecutive degrees per order, four radial polynomials, both polarizations and pressure. The orders start at $m=-18,\ldots,-10$, $1,\ldots,18$ and $20,\ldots,37$. Both time indices lie between −2 and 2. The scaled matrices of $c$ were positive definite numerically. Their smallest observed eigenvalue was 0.00248. This is evidence only for those finite trial spaces and quadrature rules.
* Maximizing $-\operatorname{Re} K/c$ by a generalized eigenvalue solve first favored orders 21 and 40. We then tested 63 choices with both time signs on the first order and a static second order, refining 12 nearby choices using four degrees and eight radial polynomials. The highest refined ratio was $6.21877\times10^{-6}$ for $(20,-1),(20,1),(39,0)$. Keeping only one time sign gave $4.46831\times10^{-6}$. This criterion measures local efficiency at small cost.
* [Direct summation](experiments/pair_check.py) reconstructed all longitudes at amplitude 0.115. Its full cost agreed with the orbit formula within $3\times10^{-12}$. The normalized direction has $c\simeq1$ and $d\simeq9.07513\times10^{-8}$. Scaling to cancel the real moment alone would give a predicted cost above 163,000. The pair increases the full cost from the refined baseline.

## Validation and what remains

The companion checks used 80 and 96 polar nodes, 9 and 11 longitude and time samples per sector and 226 and 328 radial nodes for the refined profile. The highest angular frequencies in the squared residual are at most eight in both periodic variables for those companion trials. The 20/39 real-field check used 19 sectors with nine longitude samples each. [Independent Cartesian differences](experiments/pair_cartesian.py) differentiated the perturbation potentials, velocity and pressure at eight points per trial family. The [largest relative linear momentum discrepancy](experiments/results/pair_cartesian.log) was below $1.4\times10^{-10}$. These checks do not bound continuum errors.

[The verification log](verification.log) covers the Lean library. The floating-point fits, quadrature errors, spectral signs and full spherical-to-Cartesian derivation remain outside the formal proof. The exterior is approximate. No unforced blow-up certificate or general regularity proof follows.

## Reproduce

For Lean see the [package instructions](README.md#reproduce). For the experiments use a Python environment with NumPy. These checks read the saved coefficients and can run from the repository root. The recorded configuration used Python 3.12.14, NumPy 2.3.5 and a single Accelerate thread. Run with Python assertions enabled.

~~~sh
export VECLIB_MAXIMUM_THREADS=1
python3 -B experiments/reference_check.py
python3 -B experiments/pair_check.py
python3 -B experiments/companion_check.py
python3 -B experiments/polar_check.py
python3 -B experiments/pair_cartesian.py
~~~

To regenerate the coefficients, run the following in a disposable copy. Each command overwrites its corresponding JSON file. Eigenvectors can differ by phase across numerical libraries. Compare the reported costs and moments.

~~~sh
python3 -B experiments/joint.py
python3 -B experiments/pairs.py
python3 -B experiments/companion.py
~~~
