# Theory Map

The `Projected_Gradient_Descent` session inherits `HOL-Analysis`. For an external client, use `imports "Projected_Gradient_Descent.Main_Results"` and name `Projected_Gradient_Descent` as the parent session in the client's `ROOT`. `Main_Results` exposes `first_order_methods_public_api` and `first_order_methods_citation_surface`. [Official session and theory sources](https://isa-afp.org/entries/Projected_Gradient_Descent.html)

## Direct theory imports

Each row reproduces the theory header's immediate imports. The arrows point from a theory to its dependencies. Isabelle loads the transitive dependencies automatically.

| Theory | Direct imports | Role |
| --- | --- | --- |
| `Gradient_Preliminaries` | → `HOL-Analysis.Convex_Euclidean_Space`, `HOL-Analysis.Lipschitz` | Gradient predicates, derivative rules, affine lines, inner-product identities. |
| `Convex_Differentiable` | → `Gradient_Preliminaries` | Convex differentiability, supporting inequalities, first-order conditions, global minima. |
| `Smooth_Convex` | → `Convex_Differentiable` | Quadratic smooth upper bounds, the smooth-convex predicate, the Lipschitz-gradient predicate, gradient step estimates. |
| `Abstract_Descent` | → `HOL-Analysis.Analysis` | Algorithm-independent telescoping, averaging, and linear-rate iteration lemmas. |
| `Gradient_Descent` | → `Smooth_Convex` | Gradient iterates, feasible-iterate predicate, one-step and monotonicity results. |
| `Gradient_Descent_Rates` | → `Gradient_Descent`, `Abstract_Descent` | Summed and finite-horizon gradient residual bounds. |
| `Gradient_Descent_Convergence` | → `Gradient_Descent_Rates` | Distance inequalities and sublinear function-value convergence. |
| `Projection_Geometry` | → `HOL-Analysis.Analysis` | Metric-projection variational inequality and the three-point identity. |
| `Projection_Optimization` | → `Gradient_Descent_Convergence`, `Projection_Geometry` | Projected steps, feasibility, the projected iteration predicate, one-step distance bounds. |
| `Projected_Gradient_Descent_Convergence` | → `Projection_Optimization` | Objective monotonicity, telescoping, sublinear function-value bounds. |
| `Projected_Gradient_Mapping` | → `Projected_Gradient_Descent_Convergence` | Scaled projection displacement, fixed points, and constrained first-order optimality. |
| `Projected_Gradient_Mapping_Rates` | → `Projected_Gradient_Mapping` | Per-step progress, sums and averages of squared mappings, existence bounds over a finite horizon. |
| `Projected_Gradient_Descent_Residual_Convergence` | → `Projected_Gradient_Mapping_Rates` | Residual norm and squared residual, epsilon-stationarity, zero-residual certificates. |
| `Strong_Convex` | → `Projected_Gradient_Mapping` | Strong lower bounds, distance-gap inequalities, and uniqueness. |
| `Projected_Gradient_Descent_Linear_Rate` | → `Strong_Convex`, `Abstract_Descent` | Contraction factor and linear rates for squared distance and objective gap. |
| `Lipschitz_Smoothness` | → `Projected_Gradient_Descent_Linear_Rate` | Line-descent certificates and the mean-value bridge from Lipschitz gradients. |
| `Examples_Quadratic` | → `Lipschitz_Smoothness` | The real quadratic $x^2/2$, its analytic certificates, and rate applications. |
| `Examples_Projected_Quadratic` | → `Examples_Quadratic`, `Projected_Gradient_Descent_Residual_Convergence` | The nonnegative half-line and bounded intervals containing zero, with function-gap and residual applications. |
| `Main_Results` | → `Lipschitz_Smoothness`, `Examples_Projected_Quadratic` | Recommended public import. Collects the stable citation aliases and named theorem groups. |
| `Examples_Using_Main_Results` | → `Main_Results` | In-session example of importing the public theorem bundles. |
| `Projected_Gradient_Descent` | → `Main_Results` | Umbrella theory in the published session. |

## Reading paths

- **Gradient and objective convergence.** Start with `Gradient_Preliminaries`, `Convex_Differentiable`, and `Smooth_Convex`. Read `Abstract_Descent` for the common telescoping tools, then use the gradient-descent or projected-gradient convergence group in `Main_Results`.
- **Constrained optimality and stationarity.** Read projection geometry and the projected step definition before the mapping theory. Mapping and residual rate results bound progress along a sequence. The zero-mapping and zero-residual certificates apply at individual feasible points.
- **Strong convexity and Lipschitz assumptions.** The strong-convexity branch starts at `Projected_Gradient_Mapping`. `Lipschitz_Smoothness` imports the linear-rate theory directly, while conceptually its certificates provide an input to the smooth upper-bound interface.
- **Examples.** The bundled projected quadratic examples use sets that contain the unconstrained minimizer of $x^2/2$. The [independent client](../examples/downstream-client/README.md) uses a shifted quadratic with an active constraint and its own session. See the [Theorem Index](THEOREM_INDEX.md) for the facts used in each proof layer.
