# Anytime last-iterate lower bounds for gradient-norm minimization

Lean 4 formalization by David I. Goldstick, based on Pierre Vernimmen and François Glineur,
[Can Acceleration in Gradient-Norm Minimization Be Anytime? Sharp Last-Iterate Limits in Smooth Convex Optimization](https://arxiv.org/abs/2609.05710v1).

## The question

Fix $L>0$. A method starts at $x_0$ and computes each new point from previously observed gradients.
All coefficients are fixed in advance, with no knowledge of the stopping horizon.

$$
x_k = x_0 - \frac{1}{L}\sum_{i<k}\beta_{i,k}\nabla f(x_i).
$$

For convex differentiable functions with an $L$-Lipschitz gradient and a minimizer,
let $\mathcal G_N$ be the supremum of
$\|\nabla f(x_N)\|^2 / (L(f(x_0)-f_\star))$ over all positive dimensions,
admissible objectives and starting points with positive initial gap.
Can the method make this ratio decay faster than $1/N$ at every sufficiently late stopping time?

**Theorem 4** gives a negative answer, even if the supremum is restricted to the real line.

$$
\limsup_{N\to\infty} N\mathcal G_N \ge \frac12.
$$

**Corollary 5** quantifies the cost of doing especially well on a subsequence.
If the limsup is finite and equals $\gamma$, then

$$
\liminf_{N\to\infty} N\mathcal G_N \ge
\frac{2}{2+\gamma+\sqrt{\gamma^2+4\gamma}}>0.
$$

**Theorem 4 is sharp.** For the RGP stepsizes, the worst-case value at each $N\ge1$
is exactly $2-h_{N-1}$. One objective, $f(x)=Lx^2/2$ started at $1$, realizes all
those worst cases. The scaled sequence tends to $1/2$. For any table attaining
this optimal limsup, Corollary 10 forces the largest row sum through $N$ divided
by $N$ to tend to two, with the mean absolute deviation of its increments from
two tending to zero.

**What changes if we choose the horizons?** One table achieves
$\mathcal G_n\le 16/(n+3)^2$ at every $n=2^{j+1}-1$ for $j\ge0$, with scaled
liminf zero and infinite limsup. Theorem 6 goes further. For any nondecreasing
$\omega\ge1$ tending to infinity, there is a table and a set of positive horizons
of lower density one on which $\mathcal G_N\le\omega(N)/N^2$.
Proposition 7 gives a different guarantee. There is a table with a predetermined
selector $p(N)\le N$ for which
$\mathcal G_N^{\mathrm{best}}\le\mathcal G_{p(N)}\le64/(N+1)^2$ for every $N\ge1$.

**Where do the large values occur?** For $L>0$, `logarithmic_restarts` gives one
table and a density-one set of positive horizons. At every $n$ in that set,
$\mathcal G_n\le(1+\log n)/n^2$ and $B_n=B_{n-1}$, where $B_n$ is the largest row sum through horizon $n$. The scaled performance
$n\mathcal G_n$ tends to zero on the set. For the same table,
$\mathcal G_{2^k}\ge 1/2$ for every $k\ge 0$, so the scaled performance
tends to infinity along the powers of two.

The explicit logarithmic table in `ogmg_log` starts an OGM-G block at each power
of two and repeats the endpoint row for the rest of the epoch.

**Improving the selector bound.** The Section 4 footnote says that chaining blocks
of non-dyadic lengths can improve 64. In `chained_selector` one table and one selector give the bound
$36/(N+1)^2$ for every $L>0$ and $N\ge1$. The proof chains blocks of Fibonacci
lengths with a modified initial coefficient. For $L>0$ and $N\ge1$, the supporting
lemma [`OG.best45`](AccelerationGradientNorm/Lemmas/Chain.lean) gives
$45/(N+1)^2$ for the best iterate of chained, unmodified OGM-G blocks
on the same schedule, without specifying a selector.
The optimal constant remains undetermined here.

<details>
<summary>Why chaining improves the predetermined selector</summary>

Let $F_1=F_2=1$ be the first two positive Fibonacci numbers. Complete block $j$
at $s_j=F_{j+2}-1$, starting from the preceding endpoint, with $s_0=0$.
At horizon $N\ge1$, select the last completed endpoint $s_j$.
Write $t_j$ for `OG.seqT (F_j - 1)` and $g_i=\nabla f(x_i)$.

For $L>0$ and $j\ge1$, the modified block gives the following estimate by [`Carry.energy`](AccelerationGradientNorm/Lemmas/Carry.lean).

$$
(2t_j^2-\tfrac12)\|g_{s_j}\|^2
\le L(f(x_{s_{j-1}})-f(x_{s_j}))
 + (\tfrac12 t_j^2-\tfrac12)\|g_{s_{j-1}}\|^2.
$$

The coefficient of the squared initial gradient in this inequality vanishes for $j=1$. For $j>1$,
$t_j\le2t_{j-1}$ lets the preceding terminal term absorb the new initial term.
Summing and using $\|g_{s_j}\|^2/2\le L(f(x_{s_j})-f_\star)$ gives a normalized
ratio at most $1/(2t_j^2)$. Finally,
[`Carry.cap`](AccelerationGradientNorm/Lemmas/Selected.lean) gives
$(N+1)^2\le36\cdot2t_j^2$ throughout $s_j\le N<s_{j+1}$.
The selector depends only on $N$.

</details>

**Why the hypotheses differ.** [`separation`](Solution.lean) compares the
hypotheses of Proposition 3 and Corollary 5 for $L>0$. Pausing RGP at the
positive square horizons destroys regular growth while preserving the optimal scaled
limsup. Gradient descent with normalized step two has regular growth and
infinite scaled limsup. With constant normalized step one, both hypotheses hold, but the bound
from regularity is stronger.

## Reading the Lean code

[Challenge.lean](Challenge.lean) states the 38 targets with deliberate proof placeholders.
[Solution.lean](Solution.lean) proves all 38. The [coverage table](#coverage) also identifies supporting results.

| File | Argument |
| --- | --- |
| [Defs](AccelerationGradientNorm/Defs.lean) | Realized ratios, worst-case performance, records and the fixed point |
| [Basic](AccelerationGradientNorm/Basic.lean) | A quadratic example with a positive initial gap and a separate admissible weight |
| [Huber](AccelerationGradientNorm/Lemmas/Huber.lean) | Lemmas 1 and 2. The plateau lower bound depends on the largest row sum so far. The crossing lower bound also uses the size of a new record jump. |
| [Growth](AccelerationGradientNorm/Lemmas/Growth.lean) | Lemma 8. Scalar growth for a nonnegative nondecreasing sequence under the square-root increment bound with γ > 0. |
| [Limits](AccelerationGradientNorm/Lemmas/Limits.lean) | Theorem 4 and Corollary 5 |
| [Rigidity](AccelerationGradientNorm/Lemmas/Rigidity.lean) | Regular growth, convergence at the optimal limsup and Corollary 10 |
| [Smooth](AccelerationGradientNorm/Lemmas/Smooth.lean) | Smooth convex interpolation and the gradient bound from an objective gap |
| [RGP](AccelerationGradientNorm/Lemmas/RGP.lean) | Stepsize recurrence, potential inequality and the common quadratic |
| [Endpoint](AccelerationGradientNorm/Lemmas/Endpoint.lean) | A finite table built from a backward scalar recurrence and a telescoping potential |
| [Embedding](AccelerationGradientNorm/Lemmas/Embedding.lean) | Dyadic restarts and repeated endpoint rows |
| [Density](AccelerationGradientNorm/Lemmas/Density.lean) | Counts of positive horizons in the suffixes of dyadic epochs |
| [Selector](AccelerationGradientNorm/Lemmas/Selector.lean) and [Transfer](AccelerationGradientNorm/Lemmas/Transfer.lean) | Theorem 11 under its finite-horizon premise for positive L, C and p |
| [Restart](AccelerationGradientNorm/Lemmas/Restart.lean) | The logarithmic example with explicit spikes and stationary records |
| [Slopes](AccelerationGradientNorm/Lemmas/Slopes.lean) | Slope-dependent bounds, zero slope and a sufficient condition on the record alone |
| [Methods](AccelerationGradientNorm/Lemmas/Methods.lean) | Positive-step GD, concentration at optimal limsup and the Heavy Ball coefficient recurrence |
| [Identities](AccelerationGradientNorm/Lemmas/Identities.lean) | One-step optimality, block displacement and the RGP product and limits |
| [Identify](AccelerationGradientNorm/Lemmas/Identify.lean) and [Equivalence](AccelerationGradientNorm/Lemmas/Equivalence.lean) | Two-sequence OGM-G updates and equality of realized ratios |
| [Blocks](AccelerationGradientNorm/Lemmas/Blocks.lean) | Explicit OGM-G schedules |
| [Delay](AccelerationGradientNorm/Lemmas/Delay.lean), [Regular](AccelerationGradientNorm/Lemmas/Regular.lean) and [Separation](AccelerationGradientNorm/Lemmas/Separation.lean) | Examples separating the regularity and finite limsup hypotheses |
| [Carry](AccelerationGradientNorm/Lemmas/Carry.lean), [Chain](AccelerationGradientNorm/Lemmas/Chain.lean) and [Selected](AccelerationGradientNorm/Lemmas/Selected.lean) | Chaining and the selector bound of 36 |
| [Applications](AccelerationGradientNorm/Lemmas/Applications.lean) | Theorem 6, Proposition 7 and the sparse counterexample |

The boolean argument selects all dimensions with `false` and the real line alone with `true`.
Extended nonnegative reals allow an infinite limsup.

## Coverage

The table maps results of the main paper to Lean declarations. The development also proves the two supporting bounds used here directly.

- [Kim and Fessler, Theorem 6.1](https://arxiv.org/abs/1803.06600v4) supplies the finite-horizon rate used in Appendix E. The Lean statements specify the coefficients, identify the efficient OGM-G updates and include the sharper normalized bound $2/\theta_0^2$.
- [Rotaru, Glineur and Patrinos, Corollary 2.19](https://arxiv.org/abs/2406.17506v2) supplies the upper bound in Appendix D.1. The Lean proof gets the matching lower bound from the main paper’s quadratic example.

The table does not inventory unrelated results of these two supporting papers.
The 38 names in [comparator.json](comparator.json) are the compared targets. Other named results in the table are supporting Lean declarations.

<!-- results-table:begin -->
| In the paper | Lean declaration | Status | Note |
|---|---|---|---|
| arXiv:2609.05710v1, Abstract, Introduction and Table 1, infimum of limsups equals 1/2 | `AccelerationGradientNorm.rgp_attainment` | proved | For L > 0 the infimum of the scaled limsups over all signed coefficient tables equals 1/2 for both dimension choices. |
| arXiv:2609.05710v1, Abstract, Introduction, Section 3 and Appendix D.1, attainment by RGP | `AccelerationGradientNorm.rgp_attainment` | proved | For L > 0 the full scaled sequence for the RGP table tends to 1/2, including on the real line. The separate theorem rgp_identities states N(2 − h_{N−1}) → 1/2 directly. |
| arXiv:2609.05710v1, Introduction, infimum of liminfs equals zero | `AccelerationGradientNorm.sparse_acceleration` | proved | For L > 0 the infimum of scaled liminfs is zero, realized by a single table. |
| arXiv:2609.05710v1, Abstract, Introduction and Section 4, disproof of the pointwise conjecture | `AccelerationGradientNorm.sparse_acceleration` | proved | For L > 0 a single table has zero liminf and infinite limsup for scaled performance. |
| arXiv:2609.05710v1, Abstract, Introduction, Sections 3 and 4, Appendix C, fast subsequence (zero liminf) forces infinite limsup | `AccelerationGradientNorm.tradeoff` | proved | For L > 0, a zero liminf of N times the performance forces an infinite limsup because the finite branch gives a positive liminf. No separate subsequence extraction theorem is claimed. |
| arXiv:2609.05710v1, Section 2, Huber derivative, plateau, convexity, smoothness and positions | `AccelerationGradientNorm.huber_deriv`<br>`AccelerationGradientNorm.huber_shape`<br>`AccelerationGradientNorm.plateau_position`<br>`AccelerationGradientNorm.plateau_displacement` | proved | Supporting declarations outside the compared targets. The private derivative and shape lemmas give derivative min(x,δ), convexity and 1-smoothness. With L > 0, start 1 and earlier points on the plateau, the position is one minus δ times the row sum. Under those conditions through horizon N with δ > 0 the greatest displacement through N is δ times the record. |
| arXiv:2609.05710v1, Section 2 and Appendix A, Lemma 1 (plateau), also rescaled by N in Section 3 | `AccelerationGradientNorm.plateau` | proved | For L > 0, the bound holds for both dimension choices at each N ≥ 1. Multiplying by N gives the Section 3 form. Convexity, smoothness and the plateau trajectory are verified inside the proof. |
| arXiv:2609.05710v1, Section 2 and Appendix A, Lemma 2 (threshold crossing) | `AccelerationGradientNorm.crossing` | proved | For L > 0 the crossing bound applies when the record strictly increases at n+1. |
| arXiv:2609.05710v1, Section 2 and Section 4, positive GD steps and record growth | `AccelerationGradientNorm.gd_records` | proved | For positive normalized GD steps the record is their partial sum and every increment equals the corresponding step, hence is positive. |
| arXiv:2609.05710v1, Section 2, GD specialization of the Huber bounds | `AccelerationGradientNorm.gd_huber` | proved | The supporting lemma gives both Huber inequalities for positive normalized GD steps, L > 0, positive horizons and either dimension choice. |
| arXiv:2609.05710v1, Section 3, Table 1 and Appendix B, Proposition 3 (regular growth) | `AccelerationGradientNorm.regular_growth` | proved | For L > 0, if the record divided by N and its increments tend to the same nonnegative slope, the liminf of N times the performance is at least 1/2 for both dimension choices. |
| arXiv:2609.05710v1, Section 3, slope-dependent bound and equality at two | `AccelerationGradientNorm.slope_bound` | proved | For L > 0 and record averages and increments tending to a common a > 0, the scaled liminf is at least max(1/a,(a−1)²/a). This maximum is at least 1/2 with equality exactly at two. |
| arXiv:2609.05710v1, Section 3, zero slope | `AccelerationGradientNorm.zero_slope` | proved | For L > 0, if the record divided by the horizon tends to zero, scaled performance tends to infinity without a condition on increments. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Sections 3 and 4 and Appendix C, Theorem 4 | `AccelerationGradientNorm.anytime` | proved | For L > 0 the limsup of N times the performance is at least 1/2 for every table, even on the real line alone. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 3 and Appendix C, Corollary 5 | `AccelerationGradientNorm.tradeoff` | proved | For L > 0 the finite-limsup branch gives strict positivity and the explicit reciprocal bound. The proof uses continuity of the root. |
| arXiv:2609.05710v1, Section 3 and Appendix C, optimal limsup forces convergence | `AccelerationGradientNorm.optimal_convergence` | proved | For L > 0, if the limsup of N times the performance equals 1/2, the full scaled sequence converges to 1/2. This also holds on the real line alone. |
| arXiv:2609.05710v1, Section 3 and Appendix C, value of the fixed point at 1/2 | `AccelerationGradientNorm.root_half` | proved | The private supporting lemma root_half gives a_{1/2} = 2. It is outside the compared theorems. |
| arXiv:2609.05710v1, Appendix C and Section 3, continuity, monotonicity, comparison with 1/γ and recovery of Theorem 4 | `AccelerationGradientNorm.root_comparison`<br>`AccelerationGradientNorm.lower_from_tradeoff` | proved | The fixed point is continuous and strictly increasing on nonnegative inputs. For 0 < γ < 1/2 it is below 1/γ. For L > 0 the supporting proof derives Theorem 4 from the tradeoff. |
| arXiv:2609.05710v1, Section 3 and Appendix D.1, exact RGP rate and common worst-case quadratic (upper bound from Rotaru, Glineur and Patrinos 2026, Corollary 2.19, arXiv:2406.17506v2) | `AccelerationGradientNorm.rgp_exact`<br>`AccelerationGradientNorm.rgp_quadratic` | proved | For L > 0 and objectives with a minimizer, the RGP performance at each N ≥ 1 equals 2 − h_{N−1} for both dimension choices. The quadratic Lx²/2 started at 1 attains this value at every such horizon. |
| arXiv:2609.05710v1, Section 4, dyadic concatenation and sparse accelerated endpoints | `AccelerationGradientNorm.ogmg_sparse` | proved | For L > 0 the dyadic OGM-G table achieves performance at most 16/(n+3)² at every n = 2^(j+1) − 1, with zero liminf and infinite limsup of scaled performance. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 4 and Appendix E, Theorem 6 | `AccelerationGradientNorm.density_one` | proved | For L > 0 and any nondecreasing weight ω ≥ 1 tending to infinity, a single table achieves the bound ω(n)/n² at every horizon in a set of lower density one. |
| arXiv:2609.05710v1, Section 4 and Appendix E, logarithmic example, record stalling and explicit spikes | `AccelerationGradientNorm.ogmg_log`<br>`AccelerationGradientNorm.logarithmic_restarts` | proved | For L > 0 the logarithmic OGM-G blocks give performance at most (1+log n)/n² and unchanged record on a density-one set of positive horizons. Scaled performance tends to zero there and to infinity along the powers of two, where performance is at least 1/2. The second declaration gives the existence version. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 4 and Appendix E, Proposition 7 | `AccelerationGradientNorm.best_so_far` | proved | For L > 0 there exist a table and a predetermined selector with sel n ≤ n. At every n ≥ 1 the best performance is at most the selected performance, which is at most 64/(n+1)². |
| arXiv:2609.05710v1, Section 4 and Appendix E, comparison of best and selected performance | `AccelerationGradientNorm.best_le_selected` | proved | For L > 0 and any j ≤ N the best performance through N is at most performance at j. This supporting theorem is outside the compared theorems. |
| this formalization, improvement of 64 suggested in arXiv:2609.05710v1, Section 4 footnote | `AccelerationGradientNorm.chained_selector` | proved | One table and one predetermined selector with sel n ≤ n work for all L > 0 and n ≥ 1. Best performance is at most the selected performance, bounded by 36/(n+1)². This gives a concrete improvement without claiming optimality. |
| arXiv:2609.05710v1, Appendix B, GD with convergent positive steps | `AccelerationGradientNorm.gd_records` | proved | When positive steps converge, record averages tend to the same limit and increments equal the steps. |
| arXiv:2609.05710v1, Appendix B, Heavy Ball after fixed initialization | `AccelerationGradientNorm.heavy_ball_records` | proved | For positive α and \|μ\| < 1, the eventual Heavy Ball coefficient recurrence gives eventual equality of record and row sum. Record averages and increments tend to α/(1−μ). |
| arXiv:2609.05710v1, Appendix B, weaker sufficient condition | `AccelerationGradientNorm.small_record` | proved | For L > 0 an eventual upper bound by every real a > 2 on the record divided by the horizon suffices for a scaled liminf of at least 1/2. |
| arXiv:2609.05710v1, Appendix B, comparison of Proposition 3 and Corollary 5 | `AccelerationGradientNorm.separation` | proved | For L > 0 and both dimension choices neither regular growth nor finite scaled limsup implies the other. An irregular table attains both scaled limits 1/2. A regular table has scaled limsup 1, where the reciprocal fixed point is strictly weaker than the regular lower bound 1/2. |
| arXiv:2609.05710v1, Section 3 and Appendix B, periodic restarts need not preserve regular growth | `AccelerationGradientNorm.pairTable`<br>`AccelerationGradientNorm.periodic_restart` | proved | For unit steps with momentum 1/2 on every second step and zero on the others, the coefficient rows have average record slope tending to 5/4. Record increments alternate between 1 and 3/2 and have no limit. |
| arXiv:2609.05710v1, Appendices B and D.1, RGP regular growth, shifted mean and sharpness of Proposition 3 | `AccelerationGradientNorm.rgp_steps`<br>`AccelerationGradientNorm.gd_records`<br>`AccelerationGradientNorm.rgp_identities`<br>`AccelerationGradientNorm.rgp_attainment` | proved | The RGP steps and shifted mean tend to two. Applying the GD identities gives regular growth. For L > 0 the scaled RGP performance tends to 1/2. |
| arXiv:2609.05710v1, Appendix C, Lemma 8 (scalar growth) | `AccelerationGradientNorm.scalar_growth` | proved | For nonnegative nondecreasing B and γ > 0 under the eventual increment bound, (B n + 1/2)/n is eventually at most each a > root γ. |
| arXiv:2609.05710v1, Appendix C, Remark 9 (attainment at 1/2) | `AccelerationGradientNorm.rgp_attainment` | proved | For L > 0 the scaled performance of the RGP table tends to 1/2. Sharpness for larger limsups is open in the source. |
| arXiv:2609.05710v1, Appendix D.1, stepsize bounds, telescope and limit of the stepsizes | `AccelerationGradientNorm.rgp_steps` | proved | Index zero represents h_{−1}. The subsequent steps lie strictly between one and two and tend to two. |
| arXiv:2609.05710v1, Appendix D.1, quadratic product and scaled last step gap | `AccelerationGradientNorm.rgp_identities`<br>`AccelerationGradientNorm.rgp_quadratic`<br>`AccelerationGradientNorm.rgp_exact` | proved | For RGP the squared multiplier product times two equals the last step gap, whose product with the horizon tends to 1/2. For L > 0 at positive horizons the common quadratic realizes this gap as the exact RGP performance. |
| arXiv:2609.05710v1, Section 3 and Appendix D.2, Corollary 10 | `AccelerationGradientNorm.rigidity` | proved | For L > 0, if the limsup of N times the performance is 1/2, the record divided by N tends to two and the mean absolute deviation of its increments from two tends to zero. |
| arXiv:2609.05710v1, Appendix D.2, concentration of positive GD steps near two | `AccelerationGradientNorm.gd_concentration` | proved | For L > 0 and positive GD steps attaining scaled limsup 1/2, the fraction of steps at distance at least ε from two tends to zero for every ε > 0. |
| arXiv:2609.05710v1, Section 4 and Appendix E, dyadic row embedding and endpoint reuse | `AccelerationGradientNorm.epoch_realization`<br>`AccelerationGradientNorm.embed_epochs`<br>`AccelerationGradientNorm.embed_restarts` | proved | For L,C,p > 0 under the finite endpoint premise and lengths between one and the epoch length, dyadic blocks transfer the endpoint bounds. The private realization lemma epoch_realization recovers the local ratio. Later copies have unchanged record. The restart performance dominates that of a one-step table. |
| arXiv:2609.05710v1, Appendix E, arbitrary placements and repeated endpoint | `AccelerationGradientNorm.trajectory_exists`<br>`AccelerationGradientNorm.placedRow`<br>`AccelerationGradientNorm.placement_sum`<br>`AccelerationGradientNorm.place_run` | proved | Keep the starting point at index zero and later local rows at strictly increasing horizons. For trajectories starting together under the same gradient map and L > 0, the copied rows reproduce the whole finite run. A later copy of the endpoint row reproduces its position. |
| arXiv:2609.05710v1, Appendix E, accelerated subsequence | `AccelerationGradientNorm.sparse_acceleration` | proved | For L > 0 one table achieves performance at most 16/(n+3)² at every horizon n = 2^(j+1) − 1. The existence claim leaves the finite method unspecified. |
| arXiv:2609.05710v1, Appendix E, Theorem 11 (i), (ii) and (iii) | `AccelerationGradientNorm.transfer_best`<br>`AccelerationGradientNorm.transfer_fixed`<br>`AccelerationGradientNorm.transfer_one` | proved | Assume L,C,p > 0 and a finite endpoint bound C/(m+1)^p for each m ≥ 1. Part (i) gives a predetermined selector with bound C·4^p/(n+1)^p for n ≥ 1. For 0 < r < 1, part (ii) bounds the limsup of n^p times performance on a set of lower density r by C·2^p·((1+r)/(1−r))^p. For nondecreasing ω ≥ 1 tending to infinity, part (iii) gives performance at most ω(n)/n^p on a density-one set of positive horizons. |
| arXiv:2609.05710v1, Appendix E, finite endpoint existence implied by Kim and Fessler 2021, Theorem 6.1 (arXiv:1803.06600v4) | `AccelerationGradientNorm.finite_acceleration` | proved | For L > 0 and each positive m, some table has normalized performance at most 4/(m+1)² at m. This declaration states the existence consequence. |
| arXiv:2609.05710v1, Appendix E, application to OGM-G | `AccelerationGradientNorm.ogmg_best`<br>`AccelerationGradientNorm.ogmg_fixed`<br>`AccelerationGradientNorm.ogmg_spikes` | proved | For L > 0 dyadic OGM-G gives the predetermined selector bound 64/(n+1)² for n ≥ 1. For 0 < r < 1 the indicated block lengths give scaled limsup at most 16((1+r)/(1−r))² on a set of lower density r, with scaling n². For nondecreasing ω ≥ 1 tending to infinity the weight-dependent blocks give the density-one bound ω(n)/n². |
| arXiv:2609.05710v1, Appendix E, fixed-density specialization | `AccelerationGradientNorm.fixed_acceleration` | proved | For L > 0 and 0 < r < 1 the supporting theorem specializes Theorem 11(ii) to C = 4 and p = 2. The scaled limsup on the set of lower density r is bounded by 16 times ((1+r)/(1−r))², with scaling n². |
| arXiv:2609.05710v1, Appendix E, restart spikes for general admissible weights | `AccelerationGradientNorm.ogmg_spikes` | proved | For L > 0 and nondecreasing ω ≥ 1 tending to infinity, the specified OGM-G blocks give performance at most ω(n)/n² and unchanged record on a density-one set of positive horizons. Performance is at least 1/2 at every 2^k and scaled performance tends to infinity along those horizons. |
| arXiv:2609.05710v1, Appendix E, sharp one-step bound | `AccelerationGradientNorm.one_step` | proved | For L > 0 every one-step table has performance at least 1/2 and the first RGP step attains equality, also on the real line alone. |
| arXiv:2609.05710v1, Appendix E, block displacement | `AccelerationGradientNorm.displacement` | proved | For L, C, p > 0 and m ≥ 1 a bound C/(m+1)^p on performance forces record at least (m+1)^p/C − 1/2. For C = 4 and p = 2 this gives (m+1)²/4 − 1/2. |
| arXiv:2609.05710v1, Appendix E, within-epoch reproduction fraction | `AccelerationGradientNorm.reproduced_fraction` | proved | For 0 < r < 1 the fraction of slots after the prescribed endpoint in a dyadic epoch tends to 2r/(1+r). The fraction counts the epoch length minus the rounded block length, divided by the epoch length. |
| arXiv:2609.05710v1, Appendix D.1, recurrence for successive step gaps | `AccelerationGradientNorm.step_data` | proved | The supporting theorem gives the multiplier identity in product form, avoiding division by the squared multiplier. |
| this formalization, equivalence with the efficient OGM-G updates of arXiv:1803.06600v4 (compare the proposition labelled prop:ogmg) | `AccelerationGradientNorm.ogmg_iff` | proved | For L > 0 at N = m+1 the realized ratios of the finite table on a complete real inner product space are exactly those of the two-sequence OGM-G updates in the same objective class. |
| arXiv:1803.06600v4, Theorem 6.1, normalized OGM-G rates | `AccelerationGradientNorm.ogmg_rate` | proved | For L > 0, an attained minimum and positive initial gap, OGM-G at N = m+1 has normalized performance at most 2/θ₀² and at most 4/(N+1)². |
| this formalization, unmodified OGM-G blocks chained for the Section 4 footnote of arXiv:2609.05710v1 | `AccelerationGradientNorm.OG.best45` | proved | For L > 0 and N ≥ 1 the Fibonacci chain of OGM-G blocks has best performance at most 45/(N+1)². This supporting declaration gives no predetermined selector. |
<!-- results-table:end -->

## Local checks

Run these commands from the repository root with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
./scripts/check-statements.sh
./scripts/check-lemma.sh Solution
```

A build alone accepts proof placeholders. The last command checks dependencies of the 38
solution declarations for disallowed axioms, including those introduced by unfinished proofs.

## Credits

The source results are due to Vernimmen and Glineur and the two supporting works cited above.
The constants 36 and 45 are concrete bounds developed here for the Section 4 footnote. The formalization uses Mathlib and the
[TheoremRadar template](https://github.com/theoremradar/palomar-agent-template).
OpenAI GPT-6.3 Astra assisted with design and Lean development. Claude Opus 5.5
independently audited all 38 statements against the source. This automated check is separate
from human peer review.
