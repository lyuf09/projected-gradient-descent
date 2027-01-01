# Independent client · Boundary-constrained quadratic

This example minimizes $f(x)=(x-2)^2/2$ over $C=[0,1]$. The unique constrained minimizer $x^*=1$ has ordinary derivative $f'(1)=-1$. Its projected-gradient mapping is zero for every positive step size. The unconstrained gradient step at $1$ points to the right, and projection onto $C$ sends it back to $1$.

[Boundary_Constrained_Quadratic.thy](Boundary_Constrained_Quadratic.thy) checks the derivative, convexity, and an exact quadratic expansion, which supplies the smooth upper bound with $L=1$ and strong lower bound with $\mu=1$. The iteration starts at $x_0=0$ and uses $\alpha=1/2$.

| Client result | Imported AFP result |
| --- | --- |
| `boundary_mapping_zero` uses the first-order inequality at the endpoint. | `projected_gradient_mapping_optimality_certificate` |
| `boundary_minimum` certifies that the endpoint is a global minimizer. | `projected_gradient_mapping_global_min_certificate` |
| `boundary_unique_minimum` shows any global minimizer equals $1$. | `strongly_smooth_convex_global_min_unique` |
| `boundary_objective_gap` bounds $f(x_N)-f(1)$ by $1/N$ for $N>0$. | `projected_gradient_descent_sublinear_complexity` |
| `boundary_distance_sq` bounds the squared distance $|x_N-1|^2$ by $(2/3)^N$ for every natural $N$. | `projected_gradient_descent_linear_distance_complexity` |

The independent session `PGD_Downstream_Client` uses the parent `Projected_Gradient_Descent` and one theory import, `"Projected_Gradient_Descent.Main_Results"`. See the [theorem index](../../docs/THEOREM_INDEX.md) for the generic premises and links to the original theory declarations.

## Build with the official AFP sources

Use a compatible Isabelle and AFP pair as described in the [Quick Start](../../docs/QUICKSTART.md). Run the following from the repository root after registering AFP.

```bash
isabelle build -D examples/downstream-client
```

With the unpacked [2026-08-12 official entry archive](https://isa-afp.org/release/afp-Projected_Gradient_Descent-2026-08-12.tar.gz), set `AFP_ENTRY` to the official entry directory containing `ROOT`. Use an Isabelle configuration with a single source for the library session.

```bash
AFP_ENTRY="/absolute/path/to/unpacked/Projected_Gradient_Descent"
isabelle build -b -d "$AFP_ENTRY" Projected_Gradient_Descent
isabelle build -d "$AFP_ENTRY" -D examples/downstream-client
```

## Build with the GitHub source

In a configuration without the AFP copy of `Projected_Gradient_Descent` registered, run these commands from the repository root. `-d .` makes the repository's library session visible to the separate client.

```bash
isabelle build -b -d . Projected_Gradient_Descent
isabelle build -d . -D examples/downstream-client
```

## Verification

The library and client built successfully with Isabelle2025-2 on macOS arm64 using the official 2026-08-12 entry archive, the registered [full AFP distribution of the same date](https://isa-afp.org/release/afp-2026-08-12.tar.gz), and the standalone source at GitHub revision [1e443e5](https://github.com/lyuf09/projected-gradient-descent/tree/1e443e5d9b7210322ce488f29a62e584c500fcb2). The checks used separate Isabelle user configurations and added `-o threads=4` to each build. The 2026-10-26 entry for Isabelle2026 was compared at the source level.
