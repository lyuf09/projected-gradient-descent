# Theorem Index

This index covers all 14 aliases in `first_order_methods_citation_surface` and all 13 top-level groups in `first_order_methods_public_api`. Import `"Projected_Gradient_Descent.Main_Results"` to access both. Use `thm alias_name` to inspect the original Isabelle proposition and `thm group_name` to expand a theorem group. The alias and underlying proposition were checked with Isabelle against both the official AFP snapshot and the standalone source. [Official public theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Main_Results.html) · [Machine-readable index](theorem-index.json)

## Notation and hypotheses

- `norm` is the norm of the ambient space. A type shown as `real_inner, heine_borel` requires both Isabelle classes. `x N` denotes the iterate at the natural index `N`. A finite-horizon existence result with `n < N` quantifies over indices `0, …, N - 1`.
- `global_min_on C f xstar` means `xstar` is feasible and minimizes `f` over `C`. Bounds that assume such a minimizer use it as input.
- `smooth_upper_bound_on L S f G` asserts `0 <= L` and `f y <= f x + inner (G x) (y - x) + (L / 2) * norm (y - x)^2` for all `x,y` in `S`. `smooth_convex_on` also requires convex differentiability with the gradient field `G`. The Lipschitz-gradient predicate is separate.
- For positive `alpha`, `M x` denotes `projected_gradient_mapping C alpha G x`, the displacement from the projected step divided by `alpha`. `R x = norm (M x)` denotes `projected_gradient_residual C alpha G x`.
- A strong lower bound adds `(mu / 2) * norm (y - x)^2` to the affine first-order lower bound for all feasible `x,y`, with `mu >= 0`. `strongly_smooth_convex_on` combines that bound with `smooth_convex_on`. The strict geometric decay uses `mu > 0`.

See the [Theory Map](THEORY_MAP.md) for direct imports. The descriptions below summarize the checked propositions in mathematical notation.

## Gradient and first-order convexity

- `main_first_order_infrastructure`. Gradients at points and on sets, algebraic gradient rules, global-minimum and first-order predicates, and supporting inequalities for convex differentiable functions.

## Smooth upper bounds and Lipschitz-gradient bridges

- `main_smooth_descent_infrastructure`. Quadratic upper bounds, smooth convexity, gradient steps and one-step decrease, and abstract telescoping, averaging, and one-step linear-rate iteration.
- `lipschitz_smoothness_interface`. Line-descent certificate, its equivalence with the quadratic upper bound, and introduction and elimination rules for Lipschitz smoothness.
- `lipschitz_mean_value_bridge_interface`. Segment mean-value certificate and the bridge to smoothness with constant 2 * L.
- `lipschitz_mean_value_algorithmic_results`. Projected-gradient objective gap from the mean-value route.
- `main_lipschitz_bridge_theorems`. High-level smooth-convex bridge and the resulting projected objective-gap bound.

The line-descent certificate is equivalent to the quadratic smooth upper bound with the same constant. The line mean-value argument from a Lipschitz gradient uses the doubled constant. See the [bridge theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Lipschitz_Smoothness.html).

### `lipschitz_mean_value_smooth_convex_bridge`

Convert a Lipschitz-gradient certificate to the quadratic smoothness interface. Original theorem `line_mean_value_and_lipschitz_gradient_imp_smooth_convex_on_twice` in `Lipschitz_Smoothness`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Lipschitz_Smoothness.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Lipschitz_Smoothness.thy#L744)

- **Assumptions.** Space `real_inner`.
  - convex_on S f, has_gradient_on f S G, and convex S.
  - lipschitz_gradient_on L S G (L >= 0 and the Lipschitz bound on S).
  - line_mean_value_gradient_on S f G. For each x,y in S there is t in [0,1] with f y - f x = inner (G (x + t *R (y - x))) (y - x).
- **Conclusion.** smooth_convex_on (2 * L) S f G, with upper-bound constant 2 * L.
- **Use.** Feed the resulting smooth-convex certificate to the descent theorems using the doubled constant.

### `lipschitz_mean_value_projected_gradient_descent_sublinear_complexity`

Apply the projected last-iterate objective bound directly from a Lipschitz gradient and a segment certificate. Original theorem `line_mean_value_lipschitz_projected_gradient_descent_function_value_gap_bound` in `Lipschitz_Smoothness`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Lipschitz_Smoothness.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Lipschitz_Smoothness.thy#L847)

- **Assumptions.** Space `real_inner, heine_borel`.
  - convex_on C f, has_gradient_on f C G, lipschitz_gradient_on L C G, and line_mean_value_gradient_on C f G.
  - C is closed and convex. The sequence satisfies projected_gradient_descent_iterates C alpha G x and x 0 is in C.
  - 0 < alpha and alpha * (2 * L) <= 1.
  - global_min_on C f xstar (a specified global minimizer in C).
  - N is a positive natural number.
- **Conclusion.** f (x N) - f xstar <= norm (x 0 - xstar)^2 / (2 * alpha * real N).
- **Use.** Use this route when the smoothness proof starts from Lipschitz-gradient and mean-value assumptions. Choose the step size for 2 * L.

## Abstract descent and telescoping

- `main_smooth_descent_infrastructure`. Quadratic upper bounds, smooth convexity, gradient steps and one-step decrease, and abstract telescoping, averaging, and one-step linear-rate iteration.

Within `main_smooth_descent_infrastructure`, inspect `abstract_descent_results` for telescoping from a one-step progress inequality, averaging over a positive finite horizon, and iterating a one-step contraction. [Abstract descent theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Abstract_Descent.html)

## Gradient descent convergence

- `main_gradient_descent_theorems`. Objective gap, sums and averages of squared gradient norms, and existence of a small squared gradient norm.

### `gradient_descent_sublinear_complexity`

Bound the objective gap at the last iterate of gradient descent. Original theorem `gradient_descent_function_value_gap_bound` in `Gradient_Descent_Convergence`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Gradient_Descent_Convergence.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Gradient_Descent_Convergence.thy#L421)

- **Assumptions.** Space `real_inner`.
  - smooth_convex_on L S f G.
  - Gradient descent iterates satisfy gradient_descent_iterates alpha G x. All iterates are feasible in S (feasible_iterates S x).
  - 0 < alpha and alpha * L <= 1.
  - global_min_on S f xstar.
  - N is a positive natural number.
- **Conclusion.** f (x N) - f xstar <= norm (x 0 - xstar)^2 / (2 * alpha * real N).
- **Use.** Use when all gradient iterates are known to stay in S and a minimizer on S is available.

### `gradient_descent_gradient_residual_complexity`

Find an iterate with a small squared gradient norm over a finite horizon. Original theorem `gradient_descent_exists_small_gradient_norm_sq` in `Gradient_Descent_Rates`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Gradient_Descent_Rates.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Gradient_Descent_Rates.thy#L231)

- **Assumptions.** Space `real_inner`.
  - smooth_upper_bound_on L S f G. The bound also applies to nonconvex objectives satisfying this upper-bound predicate.
  - Gradient descent iterates satisfy gradient_descent_iterates alpha G x. All iterates are feasible in S (feasible_iterates S x).
  - 0 < alpha and alpha * L <= 1.
  - N is a positive natural number.
- **Conclusion.** There exists a natural n < N with norm (G (x n))^2 <= (2 / (alpha * real N)) * (f (x 0) - f (x N)).
- **Use.** Use for an existence certificate based on observed objective decrease. When G is the gradient, this is a squared-gradient certificate. The guarantee concerns one of x 0 through x (N - 1).

## Projection geometry

- `main_projection_infrastructure`. Closest-point variational inequality, the three-point identity, feasible projected steps, and the one-step distance bound.

Inspect `projection_geometry_results` for the closest-point variational inequality and three-point identity. The step interface applies that geometry after the gradient step. [Projection geometry](https://isa-afp.org/thys/Projected_Gradient_Descent/Projection_Geometry.html) · [Projected step definitions](https://isa-afp.org/thys/Projected_Gradient_Descent/Projection_Optimization.html)

## Projected gradient descent convergence

- `lipschitz_mean_value_algorithmic_results`. Projected-gradient objective gap from the mean-value route.
- `main_projected_gradient_descent_theorems`. Projected objective gap, sum and last-iterate horizon bounds, and objective monotonicity.
- `main_lipschitz_bridge_theorems`. High-level smooth-convex bridge and the resulting projected objective-gap bound.

### `projected_gradient_descent_sublinear_complexity`

Bound the projected-gradient objective gap at the last iterate. Original theorem `projected_gradient_descent_function_value_gap_bound` in `Projected_Gradient_Descent_Convergence`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Descent_Convergence.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Descent_Convergence.thy#L266)

- **Assumptions.** Space `real_inner, heine_borel`.
  - smooth_convex_on L C f G (a convex differentiable objective with a quadratic smooth upper bound).
  - C is closed and convex. The sequence satisfies projected_gradient_descent_iterates C alpha G x and x 0 is in C.
  - 0 < alpha and alpha * L <= 1.
  - global_min_on C f xstar (a specified global minimizer in C).
  - N is a positive natural number.
- **Conclusion.** f (x N) - f xstar <= norm (x 0 - xstar)^2 / (2 * alpha * real N).
- **Use.** Apply to a closed convex constraint set once x 0 is known feasible. The projection rules supply feasibility for the later iterates.

## Projected-gradient mappings, residuals, and stationarity

- `main_projected_gradient_mapping_theorems`. Fixed-point and optimality equivalences, global-minimum certificate, and sum, average, and existence bounds for squared mappings.
- `main_epsilon_stationarity_theorems`. Zero-residual certificates, squared residual existence, and residual-norm epsilon-stationarity bounds.

### `projected_gradient_descent_mapping_residual_complexity`

Find an iterate with small squared projected-gradient mapping. Original theorem `projected_gradient_descent_exists_small_mapping_norm_sq_to_minimizer` in `Projected_Gradient_Mapping_Rates`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Mapping_Rates.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Mapping_Rates.thy#L783)

- **Assumptions.** Space `real_inner, heine_borel`.
  - smooth_convex_on L C f G (a convex differentiable objective with a quadratic smooth upper bound).
  - C is closed and convex. The sequence satisfies projected_gradient_descent_iterates C alpha G x and x 0 is in C.
  - 0 < alpha and alpha * L <= 1.
  - global_min_on C f xstar (a specified global minimizer in C).
  - N is a positive natural number.
- **Conclusion.** There exists a natural n < N with norm (M (x n))^2 <= (2 / (alpha * real N)) * (f (x 0) - f xstar).
- **Use.** Use the initial optimality gap as an upper bound for a finite-horizon squared stationarity certificate. The unsquared norm bound is the square root of this bound.

### `projected_gradient_descent_epsilon_stationarity_complexity`

Obtain a prescribed tolerance for the projected residual norm. Original theorem `projected_gradient_descent_exists_epsilon_residual_to_minimizer_product` in `Projected_Gradient_Descent_Residual_Convergence`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Descent_Residual_Convergence.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Descent_Residual_Convergence.thy#L557)

- **Assumptions.** Space `real_inner, heine_borel`.
  - smooth_convex_on L C f G (a convex differentiable objective with a quadratic smooth upper bound).
  - C is closed and convex. The sequence satisfies projected_gradient_descent_iterates C alpha G x and x 0 is in C.
  - 0 < alpha and alpha * L <= 1.
  - global_min_on C f xstar (a specified global minimizer in C).
  - N is a positive natural number.
  - eps > 0 and 2 * (f (x 0) - f xstar) <= alpha * real N * eps^2.
- **Conclusion.** There exists a natural n < N with R (x n) <= eps.
- **Use.** Choose a positive horizon satisfying the product inequality to certify a candidate within the first N iterates.

### `projected_gradient_mapping_optimality_certificate`

Equate zero projected-gradient mapping with the first-order condition. Original theorem `projected_gradient_mapping_zero_iff_first_order_condition` in `Projected_Gradient_Mapping`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Mapping.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Mapping.thy#L485)

- **Assumptions.** Space `real_inner, heine_borel`.
  - C is closed and convex, x is in C, and 0 < alpha.
- **Conclusion.** M x = 0 if and only if first_order_condition_at C (G x) x, i.e. x is feasible and inner (G x) (y - x) >= 0 for every y in C.
- **Use.** Prove projected optimality at a feasible boundary point via the variational inequality, including when the direction G x is nonzero.

### `projected_gradient_mapping_global_min_certificate`

Promote a zero projected-gradient mapping to global minimization. Original theorem `projected_gradient_mapping_zero_imp_global_min_on` in `Projected_Gradient_Mapping`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Mapping.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Mapping.thy#L534)

- **Assumptions.** Space `real_inner, heine_borel`.
  - smooth_convex_on L C f G (a convex differentiable objective with a quadratic smooth upper bound).
  - C is closed and convex, x is in C, and 0 < alpha.
  - M x = 0.
- **Conclusion.** global_min_on C f x.
- **Use.** Use after proving a projected fixed-point or zero-mapping certificate for a smooth convex objective.

### `projected_gradient_residual_optimality_certificate`

Express first-order optimality with a scalar residual. Original theorem `projected_gradient_residual_zero_iff_first_order_condition` in `Projected_Gradient_Descent_Residual_Convergence`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Descent_Residual_Convergence.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Descent_Residual_Convergence.thy#L612)

- **Assumptions.** Space `real_inner, heine_borel`.
  - C is closed and convex, x is in C, and 0 < alpha.
- **Conclusion.** R x = 0 if and only if first_order_condition_at C (G x) x, i.e. x is feasible and inner (G x) (y - x) >= 0 for every y in C.
- **Use.** Use when an external analysis expresses stationarity in terms of residual norms.

### `projected_gradient_residual_global_min_certificate`

Promote a zero residual norm to global minimization. Original theorem `projected_gradient_residual_zero_imp_global_min_on` in `Projected_Gradient_Descent_Residual_Convergence`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Descent_Residual_Convergence.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Descent_Residual_Convergence.thy#L627)

- **Assumptions.** Space `real_inner, heine_borel`.
  - smooth_convex_on L C f G (a convex differentiable objective with a quadratic smooth upper bound).
  - C is closed and convex, x is in C, and 0 < alpha.
  - R x = 0.
- **Conclusion.** global_min_on C f x.
- **Use.** Use after proving the scalar residual vanishes for a feasible point of a smooth convex problem.

## Strong convexity and linear convergence

- `main_strong_convexity_and_linear_rate_theorems`. Distance-gap and uniqueness results, squared-distance and objective-gap linear rates, and the strict rate factor.

### `strongly_convex_distance_gap_certificate`

Control squared distance to a minimizer by the function-value gap. Original theorem `strongly_smooth_convex_global_min_distance_gap` in `Strong_Convex`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Strong_Convex.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Strong_Convex.thy#L487)

- **Assumptions.** Space `real_inner`.
  - strongly_smooth_convex_on L mu S f G (in particular mu >= 0).
  - global_min_on S f xstar and x is in S.
- **Conclusion.** (mu / 2) * norm (x - xstar)^2 <= f x - f xstar.
- **Use.** For mu > 0, convert an objective-gap bound into a squared-distance bound by multiplying by 2 / mu.

### `projected_gradient_descent_linear_distance_complexity`

Bound the squared iterate distance geometrically. Original theorem `projected_gradient_descent_distance_sq_linear_rate` in `Projected_Gradient_Descent_Linear_Rate`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Descent_Linear_Rate.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Descent_Linear_Rate.thy#L345)

- **Assumptions.** Space `real_inner, heine_borel`.
  - strongly_smooth_convex_on L mu C f G (smooth convexity and the strong lower bound with mu >= 0).
  - C is closed and convex. The sequence satisfies projected_gradient_descent_iterates C alpha G x and x 0 is in C.
  - 0 < alpha and alpha * L <= 1.
  - global_min_on C f xstar (a specified global minimizer in C).
- **Conclusion.** For every natural N, including N = 0, norm (x N - xstar)^2 <= q^N * norm (x 0 - xstar)^2. Here q = 1 / (1 + alpha * mu), strictly below 1 when mu > 0.
- **Use.** Use for an iterate-distance guarantee. Taking square roots gives a factor of q^(N/2) for the norm.

### `projected_gradient_descent_linear_function_value_complexity`

Bound the last iterate objective gap geometrically from N = 1 onward. Original theorem `projected_gradient_descent_function_value_linear_rate` in `Projected_Gradient_Descent_Linear_Rate`. [AFP theory](https://isa-afp.org/thys/Projected_Gradient_Descent/Projected_Gradient_Descent_Linear_Rate.html) · [Source declaration](https://github.com/lyuf09/projected-gradient-descent/blob/1e443e5d9b7210322ce488f29a62e584c500fcb2/Projected_Gradient_Descent_Linear_Rate.thy#L503)

- **Assumptions.** Space `real_inner, heine_borel`.
  - strongly_smooth_convex_on L mu C f G (smooth convexity and the strong lower bound with mu >= 0).
  - C is closed and convex. The sequence satisfies projected_gradient_descent_iterates C alpha G x and x 0 is in C.
  - 0 < alpha and alpha * L <= 1.
  - global_min_on C f xstar (a specified global minimizer in C).
  - N is a positive natural number.
- **Conclusion.** f (x N) - f xstar <= q^(N - 1) * norm (x 0 - xstar)^2 / (2 * alpha). Here q = 1 / (1 + alpha * mu), strictly below 1 when mu > 0.
- **Use.** Use for objective accuracy when strong convexity is available. The exponent is N - 1, as the first objective estimate uses one step.

## Concrete examples

- `main_example_theorems`. Smooth and strongly convex real quadratic, its minimum, and projected objective-gap, epsilon-residual and zero-residual results on the half-line and bounded intervals.

The bundled theory uses $f(x)=x^2/2$. Its half-line and bounded-interval examples contain the unconstrained minimizer $0$. The separate client uses a shifted objective to show constrained stationarity at a point with a nonzero gradient. [Real quadratic](https://isa-afp.org/thys/Projected_Gradient_Descent/Examples_Quadratic.html) · [Projected quadratics](https://isa-afp.org/thys/Projected_Gradient_Descent/Examples_Projected_Quadratic.html) · [Independent client](../examples/downstream-client/README.md)

## Machine-readable schema

[theorem-index.json](theorem-index.json) uses schema version `1.0.0`. Its fields are:

| Field | Contents |
| --- | --- |
| `publication` | Article title, authors and ORCID, journal, ISO publication date, ISSN, AFP and DBLP URLs. |
| `source` | Repository URL, verified Git revision, dated AFP archive, Isabelle version, session name, qualified public import, and its AFP theory URL. |
| `categories` | Stable topic IDs and display names. |
| `citation_surface` | Exact aggregate binding and its theorem aliases in source order. |
| `public_api` | Exact aggregate binding and principal groups in source order. Each group lists its exact direct members, topic IDs, summary, and a pinned source URL. |
| `theorems` | One record per alias, keyed by the unique `alias` string. It includes the original `theorem` and `theory`, `alias_theory`, topic, search keywords, Isabelle type classes, direct containing `api_groups`, and source links. |

In each theorem record, `assumptions`, `conclusion`, `purpose`, and `typical_use` are summaries. Their short expressions use the notation documented above. `isabelle_proposition` is the Isabelle-rendered proposition with presentation markup removed. It uses Isabelle symbol escapes, schematic variables, and contextual syntax. The `type_classes` field records the ambient space's class constraints. For structured proof input, use the named fact through `Main_Results`.

The index records the 2026-08-12 AFP entry archive checked with Isabelle2025-2 and the standalone source revision used for comparison. Each alias resolves to the same proposition as its underlying declaration in both builds. Theorem group membership was checked in each build as well.
