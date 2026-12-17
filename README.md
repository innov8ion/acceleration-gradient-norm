# Anytime last-iterate lower bounds for gradient-norm minimization

Lean 4 formalization in progress by David I. Goldstick, based on Pierre Vernimmen and François Glineur,
[Can Acceleration in Gradient-Norm Minimization Be Anytime? Sharp Last-Iterate Limits in Smooth Convex Optimization](https://arxiv.org/abs/2609.05710v1).

## The question

A method starts at $x_0$ and computes each new point from previously observed gradients.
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

[Challenge.lean](Challenge.lean) states the five targets with deliberate proof placeholders.
[Solution.lean](Solution.lean) connects them to the library. See
[formalization.yaml](formalization.yaml) for coverage by source result.

| File | Argument |
| --- | --- |
| [Defs](AccelerationGradientNorm/Defs.lean) | Realized ratios, worst-case performance, records and the fixed point |
| [Basic](AccelerationGradientNorm/Basic.lean) | A quadratic example with a positive initial gap |
| [Huber](AccelerationGradientNorm/Lemmas/Huber.lean) | Lemmas 1 and 2. A flat gradient penalizes slow progress, and crossing the threshold penalizes a large step. |
| [Growth](AccelerationGradientNorm/Lemmas/Growth.lean) | Lemma 8. An eventual cap on record increments bounds the asymptotic record slope. |
| [Limits](AccelerationGradientNorm/Lemmas/Limits.lean) | Theorem 4 and Corollary 5 |

The boolean argument selects all dimensions with `false` and the real line alone with `true`.
Extended nonnegative reals allow an infinite limsup.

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
