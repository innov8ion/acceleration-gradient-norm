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
of fast convergence at selected horizons. The matching upper bound, record rigidity,
density-one constructions and best-so-far guarantees are outside this project.

## Reading the Lean code

[Challenge.lean](Challenge.lean) states the five results with deliberate proof placeholders.
[Solution.lean](Solution.lean) proves them using the library. See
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

<!-- results-table:begin -->
| In the paper | Lean declaration | Status | Note |
|---|---|---|---|
| arXiv:2609.05710v1, Abstract, Introduction and Table 1, infimum of limsups equals 1/2 | `AccelerationGradientNorm.anytime` | partial | Only the universal lower bound. The matching construction is omitted. |
| arXiv:2609.05710v1, Abstract, Introduction, Section 3 and Appendix D.1, attainment by RGP | none | not formalized | Requires the external upper bound of Rotaru et al. |
| arXiv:2609.05710v1, Introduction, infimum of liminfs equals zero | none | not formalized | Depends on the accelerated construction. |
| arXiv:2609.05710v1, Abstract, Introduction and Section 4, disproof of the pointwise conjecture | none | not formalized | The sparse and density-one counterexamples are outside scope. |
| arXiv:2609.05710v1, Abstract, Introduction, Sections 3 and 4, Appendix C, fast subsequence (zero liminf) forces infinite limsup | `AccelerationGradientNorm.tradeoff` | proved | For L > 0, a zero liminf of N times the performance forces an infinite limsup because the finite branch gives a positive liminf. No separate subsequence extraction theorem is claimed. |
| arXiv:2609.05710v1, Section 2, display (Huber) and discussion of the derivative, plateau, convexity, smoothness and positions | `AccelerationGradientNorm.huber_deriv` | partial | The private supporting lemma huber_deriv is outside the five compared theorems. It gives the derivative min{x, δ} for all real x and δ, hence δ for x ≥ δ. Convexity, L-smoothness and the plateau positions for the scaled examples with L > 0 are checked inside the proof of huber_bound, without separate declarations. |
| arXiv:2609.05710v1, Section 2 and Appendix A, Lemma 1 (plateau), also rescaled by N in Section 3 | `AccelerationGradientNorm.plateau` | proved | For L > 0, the bound holds for both dimension choices at each N ≥ 1. Multiplying by N gives the Section 3 form. Convexity, smoothness and the plateau trajectory are verified inside the proof. |
| arXiv:2609.05710v1, Section 2 and Appendix A, Lemma 2 (threshold crossing) | `AccelerationGradientNorm.crossing` | proved | The new record is indexed by n+1. |
| arXiv:2609.05710v1, Section 2, displacement interpretation of the record, GD row sums, positive steps and the Huber bounds for GD | none | not formalized | No separate displacement interpretation or GD specialization. |
| arXiv:2609.05710v1, Section 3, Table 1 and Appendix B, Proposition 3 (regular growth), maximum bound with equality at two, divergence at zero slope, GD, Heavy Ball and restart examples | none | not formalized | Separate liminf bound requiring record regularity. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Sections 3 and 4 and Appendix C, Theorem 4 | `AccelerationGradientNorm.anytime` | proved | The limsup lower bound includes the real line alone. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 3 and Appendix C, Corollary 5 | `AccelerationGradientNorm.tradeoff` | proved | Includes strict positivity and the explicit reciprocal bound for finite limsup. The proof uses continuity of the root. |
| arXiv:2609.05710v1, Section 3 and Appendix C, optimal limsup forces convergence, recovery of Theorem 4 from the corollary, monotonicity of the root and its comparison with 1/γ for 0 < γ < 1/2 | none | not formalized | These observations are not separate targets. |
| arXiv:2609.05710v1, Section 3 and Appendix D.1, exact RGP rate and common worst-case quadratic | none | not formalized | No matching upper bound or witness for equality. |
| arXiv:2609.05710v1, Section 4, dyadic concatenation and sparse accelerated endpoints | none | not formalized | No finite-horizon algorithm is embedded. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 4 and Appendix E, Theorem 6 and padded density-one construction | none | not formalized | Accelerated last iterates on a density-one set are outside scope. |
| arXiv:2609.05710v1, Section 4, logarithmic example, restart spikes, stalling, positive-step contrast and endpoint reuse | none | not formalized | No restart analysis. |
| arXiv:2609.05710v1, Abstract, Introduction, Table 1, Section 4 and Appendix E, Proposition 7 and geometric best-so-far selector and possible improvement of 64 | none | not formalized | Only last-iterate performance is modeled. |
| arXiv:2609.05710v1, Appendix B, GD and Heavy Ball examples, RGP limit and sharpness of Proposition 3, weaker sufficient condition, comparison of bounds and periodic restarts | none | not formalized | Regular record growth and related comparisons are outside scope. |
| arXiv:2609.05710v1, Appendix C, Lemma 8 (scalar growth) | `AccelerationGradientNorm.scalar_growth` | proved | Eventual bounds for all strict majorants express the limsup bound. |
| arXiv:2609.05710v1, Appendix C, Remark 9 (attainment at 1/2) | none | not formalized | The sharpness question beyond 1/2 remains open in the source. |
| arXiv:2609.05710v1, Appendix D.1, stepsize recurrence, telescope, asymptotics and quadratic product | none | not formalized | Part of the omitted attainment argument. |
| arXiv:2609.05710v1, Section 3 and Appendix D.2, Corollary 10 | none | not formalized | Record-growth rigidity is outside scope. |
| arXiv:2609.05710v1, Appendix D.2, concentration of positive GD steps near two | none | not formalized | Consequence of omitted rigidity. |
| arXiv:2609.05710v1, Appendix E, row embedding, endpoint reproduction and accelerated subsequence | none | not formalized | No block constructions. |
| arXiv:2609.05710v1, Appendix E, Theorem 11 (i), (ii) and (iii) | none | not formalized | Best-so-far, fixed-density and density-one transfers are outside scope. |
| arXiv:2609.05710v1, Appendix E, OGM-G application, fixed-density refinement, within-epoch reproduction fraction, one-step bound, explicit spikes and block displacement | none | not formalized | No OGM-G, restart or accelerated block specializations. |
<!-- results-table:end -->

## Local checks

Run these commands from the repository root with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
./scripts/check-statements.sh
./scripts/check-lemma.sh Solution
```

A build alone accepts proof placeholders. The last command checks dependencies of the five
solution declarations for disallowed axioms, including those introduced by unfinished proofs.

## Credits

The mathematics is due to Vernimmen and Glineur. The formalization uses Mathlib and the
[TheoremRadar template](https://github.com/theoremradar/palomar-agent-template).
OpenAI GPT-6.3 Astra assisted with design and Lean development. Claude Opus 5.5
independently audited the statements against the source. This automated check is separate
from human peer review.
