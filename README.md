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

The worst-case objective can vary with the horizon. These results leave open the possibility
of fast convergence at selected horizons. The expansion targets exact attainment,
record rigidity, accelerated subsequences and best-so-far guarantees.

## Reading the Lean code

[Challenge.lean](Challenge.lean) states the 19 targets with deliberate placeholders.
[Solution.lean](Solution.lean) currently proves the original five. **The coverage table
is the planned submission scope. The 14 additional proofs are in progress.** See
[formalization.yaml](formalization.yaml) for coverage by source result.

| File | Argument |
| --- | --- |
| [Defs](AccelerationGradientNorm/Defs.lean) | Realized ratios, worst-case performance, records and the fixed point |
| [Basic](AccelerationGradientNorm/Basic.lean) | A quadratic example with a positive initial gap |
| [Huber](AccelerationGradientNorm/Lemmas/Huber.lean) | Lemmas 1 and 2. The plateau lower bound depends on the largest row sum so far. The crossing lower bound also uses the size of a new record jump. |
| [Growth](AccelerationGradientNorm/Lemmas/Growth.lean) | Lemma 8. Scalar growth for a nonnegative nondecreasing sequence under the square-root increment bound with γ > 0. |
| [Limits](AccelerationGradientNorm/Lemmas/Limits.lean) | Theorem 4 and Corollary 5 |

The boolean argument selects all dimensions with `false` and the real line alone with `true`.
Extended nonnegative reals allow an infinite limsup.

## Coverage

The table covers the main paper. Two supporting bounds are also targets of direct proofs.

- [Kim and Fessler, Theorem 6.1](https://arxiv.org/abs/1803.06600v4) supplies the finite-horizon rate used in Appendix E. The Lean target asks for a table achieving the rate and leaves its coefficients unspecified.
- [Rotaru, Glineur and Patrinos, Corollary 2.19](https://arxiv.org/abs/2406.17506v2) supplies the upper bound in Appendix D.1. The matching lower bound comes from the main paper.

The table does not inventory unrelated results of these two supporting papers.

<!-- results-table:begin -->
| In the paper | Lean declaration | Status | Note |
|---|---|---|---|
| arXiv:2609.05710v1, Abstract, Introduction and Table 1, infimum of limsups equals 1/2 | `AccelerationGradientNorm.rgp_attainment` | proved | For L > 0 the infimum of the scaled limsups over all signed coefficient tables equals 1/2 for both dimension choices. |
| arXiv:2609.05710v1, Abstract, Introduction, Section 3 and Appendix D.1, attainment by RGP | `AccelerationGradientNorm.rgp_attainment` | proved | For L > 0 the full scaled sequence for the RGP table tends to 1/2, including on the real line. |
| arXiv:2609.05710v1, Introduction, infimum of liminfs equals zero | `AccelerationGradientNorm.sparse_acceleration` | proved | For L > 0 a single table realizes zero liminf of N times the performance. |
| arXiv:2609.05710v1, Abstract, Introduction and Section 4, disproof of the pointwise conjecture | `AccelerationGradientNorm.sparse_acceleration` | proved | For L > 0 a single table has zero liminf and infinite limsup for scaled performance. |
| arXiv:2609.05710v1, Abstract, Introduction, Sections 3 and 4, Appendix C, fast subsequence (zero liminf) forces infinite limsup | `AccelerationGradientNorm.tradeoff` | proved | For L > 0, a zero liminf of N times the performance forces an infinite limsup because the finite branch gives a positive liminf. No separate subsequence extraction theorem is claimed. |
| arXiv:2609.05710v1, Section 2, display (Huber) and discussion of the derivative, plateau, convexity, smoothness and positions | `AccelerationGradientNorm.huber_deriv` | partial | The private supporting lemma huber_deriv is outside the compared theorems. It gives the derivative min{x, δ} for all real x and δ, hence δ for x ≥ δ. Convexity, L-smoothness and the plateau positions for the scaled examples with L > 0 are checked inside the proof of huber_bound, without separate declarations. |
| arXiv:2609.05710v1, Section 2 and Appendix A, Lemma 1 (plateau), also rescaled by N in Section 3 | `AccelerationGradientNorm.plateau` | proved | For L > 0, the bound holds for both dimension choices at each N ≥ 1. Multiplying by N gives the Section 3 form. Convexity, smoothness and the plateau trajectory are verified inside the proof. |
| arXiv:2609.05710v1, Section 2 and Appendix A, Lemma 2 (threshold crossing) | `AccelerationGradientNorm.crossing` | proved | For L > 0 the crossing bound applies when the record strictly increases at n+1. |
| arXiv:2609.05710v1, Section 2, displacement interpretation of the record, GD row sums, positive steps and the Huber bounds for GD | none | not formalized | No separate displacement interpretation or GD specialization. |
| arXiv:2609.05710v1, Section 3, Table 1 and Appendix B, Proposition 3 (regular growth) | `AccelerationGradientNorm.regular_growth` | proved | For L > 0, if the record divided by N and its increments tend to the same nonnegative slope, the liminf of N times the performance is at least 1/2 for both dimension choices. |
| arXiv:2609.05710v1, Section 3, maximum bound with equality at two, divergence at zero slope, GD, Heavy Ball and restart examples | none | not formalized | The target is the proposition itself, without these refinements or examples. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Sections 3 and 4 and Appendix C, Theorem 4 | `AccelerationGradientNorm.anytime` | proved | For L > 0 the limsup lower bound includes the real line alone. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 3 and Appendix C, Corollary 5 | `AccelerationGradientNorm.tradeoff` | proved | For L > 0 the finite-limsup branch gives strict positivity and the explicit reciprocal bound. The proof uses continuity of the root. |
| arXiv:2609.05710v1, Section 3 and Appendix C, optimal limsup forces convergence | `AccelerationGradientNorm.optimal_convergence` | proved | For L > 0, if the limsup of N times the performance equals 1/2, the full scaled sequence converges to 1/2. This also holds on the real line alone. |
| arXiv:2609.05710v1, Appendix C and Section 3, recovery of Theorem 4 from Corollary 5, the root at 1/2, monotonicity of the root and comparison with 1/γ for 0 < γ < 1/2 | none | not formalized | No separate statements for these proof observations. |
| arXiv:2609.05710v1, Section 3 and Appendix D.1, exact RGP rate and common worst-case quadratic (upper bound from Rotaru, Glineur and Patrinos 2026, Corollary 2.19, arXiv:2406.17506v2) | `AccelerationGradientNorm.rgp_exact`<br>`AccelerationGradientNorm.rgp_quadratic` | proved | For L > 0 the RGP performance at each N ≥ 1 equals 2 − h_{N−1} for both dimension choices. The quadratic Lx²/2 started at 1 attains this value at every such horizon. |
| arXiv:2609.05710v1, Section 4, dyadic concatenation and sparse accelerated endpoints | `AccelerationGradientNorm.sparse_acceleration` | partial | For L > 0 a single table achieves performance at most 16/(n+3)² at every n = 2^(j+1) − 1, with zero liminf and infinite limsup of scaled performance. The theorem does not specify the dyadic concatenation of OGM-G runs. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 4 and Appendix E, Theorem 6 | `AccelerationGradientNorm.density_one` | proved | For L > 0 and any nondecreasing weight ω ≥ 1 tending to infinity, a single table achieves the bound ω(n)/n² at every horizon in a set of lower density one. |
| arXiv:2609.05710v1, Section 4, logarithmic example, explicit restart spikes, stalling, positive-step contrast and padding recipe | none | not formalized | These details of the construction are outside the existential conclusion. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 4 and Appendix E, Proposition 7 | `AccelerationGradientNorm.best_so_far` | proved | For L > 0 there exist a table and a predetermined selector with sel n ≤ n. At every n ≥ 1 the best performance is at most the selected performance, which is at most 64/(n+1)². |
| arXiv:2609.05710v1, Section 4, possible improvement of 64 | none | not formalized | No optimization of block lengths. |
| arXiv:2609.05710v1, Appendix B, GD and Heavy Ball examples, weaker sufficient condition, comparison of bounds and periodic restarts | none | not formalized | No separate general examples or comparison theorem. |
| arXiv:2609.05710v1, Appendices B and D.1, RGP stepsize limit, shifted mean step tending to two and sharpness of Proposition 3 | `AccelerationGradientNorm.rgp_steps`<br>`AccelerationGradientNorm.rgp_attainment` | partial | For L > 0 the RGP steps tend to two and scaled performance tends to 1/2. The shifted average and regularity of this table are not separately stated. |
| arXiv:2609.05710v1, Appendix C, Lemma 8 (scalar growth) | `AccelerationGradientNorm.scalar_growth` | proved | For nonnegative nondecreasing B and γ > 0 under the eventual increment bound, (B n + 1/2)/n is eventually at most each a > root γ. |
| arXiv:2609.05710v1, Appendix C, Remark 9 (attainment at 1/2) | `AccelerationGradientNorm.rgp_attainment` | proved | For L > 0 the scaled performance of the RGP table tends to 1/2. Sharpness for larger limsups is open in the source. |
| arXiv:2609.05710v1, Appendix D.1, stepsize recurrence, telescope and limit of the stepsizes | `AccelerationGradientNorm.rgp_steps` | proved | The recursive definition starts with the paper’s h_{-1} at index zero. |
| arXiv:2609.05710v1, Appendix D.1, quadratic product calculation | `AccelerationGradientNorm.rgp_quadratic` | partial | The conclusion for the common RGP quadratic is stated for L > 0, without a separate identity for the product. |
| arXiv:2609.05710v1, Section 3 and Appendix D.2, Corollary 10 | `AccelerationGradientNorm.rigidity` | proved | For L > 0, if the limsup of N times the performance is 1/2, the record divided by N tends to two and the mean absolute deviation of its increments from two tends to zero. |
| arXiv:2609.05710v1, Appendix D.2, concentration of positive GD steps near two | none | not formalized | No separate positive-step specialization. |
| arXiv:2609.05710v1, Appendix E, row embedding, endpoint reproduction and accelerated subsequence | `AccelerationGradientNorm.sparse_acceleration` | partial | For L > 0 a single table achieves performance at most 16/(n+3)² at all n = 2^(j+1) − 1. The statement does not give the general embedding or reproduction identities. |
| arXiv:2609.05710v1, Appendix E, Theorem 11 (i), (ii) and (iii) | `AccelerationGradientNorm.transfer_best`<br>`AccelerationGradientNorm.transfer_fixed`<br>`AccelerationGradientNorm.transfer_one` | proved | For L, C and p positive, the finite endpoint premise is exactly the assumption of Theorem 11. Part (i) also supplies a selector fixed in advance. |
| arXiv:2609.05710v1, Appendix E, finite endpoint existence implied by Kim and Fessler 2021, Theorem 6.1 (arXiv:1803.06600v4) | `AccelerationGradientNorm.finite_acceleration` | proved | For L > 0 and each positive m, some table has normalized performance at most 4/(m+1)² at m. This is the existence consequence only. Neither the OGM-G coefficients nor the sharper θ₀ bound are asserted. |
| arXiv:2609.05710v1, Appendix E, application to OGM-G and fixed-density refinement | `AccelerationGradientNorm.density_one`<br>`AccelerationGradientNorm.best_so_far`<br>`AccelerationGradientNorm.transfer_fixed`<br>`AccelerationGradientNorm.finite_acceleration` | partial | For L > 0 the two unconditional rates are stated. The fixed-density application follows by specialization. No equivalence to OGM-G or separate specialized fixed-density theorem is stated. |
| arXiv:2609.05710v1, Appendix E, within-epoch reproduction fraction, one-step bound, explicit spikes and block displacement | none | not formalized | Further block estimates outside the transfer statements. |
<!-- results-table:end -->

## Local checks

Run these commands from the repository root with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
./scripts/check-statements.sh
./scripts/check-lemma.sh Solution
```

A build alone accepts proof placeholders. The last command checks dependencies of the 19
solution declarations for disallowed axioms, including those introduced by unfinished proofs.

## Credits

The mathematics is due to Vernimmen and Glineur. The formalization uses Mathlib and the
[TheoremRadar template](https://github.com/theoremradar/palomar-agent-template).
OpenAI GPT-6.3 Astra assisted with design and Lean development. Claude Opus 5.5
independently audited all 19 statements against the source. This automated check is separate
from human peer review.
