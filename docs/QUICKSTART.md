# Quick Start

Use the published Archive of Formal Proofs (AFP) session as the library dependency in your Isabelle/HOL project. The [official entry](https://isa-afp.org/entries/Projected_Gradient_Descent.html) provides downloads, browsable theories, the proof document, and the publication citation.

## 1. Select a matching Isabelle and AFP release

Install Isabelle from its [official distribution](https://isabelle.in.tum.de/installation.html). For an older version, use the [Isabelle release archive](https://isabelle.in.tum.de/website-Isabelle2025-2/). Obtain the AFP distribution for that same Isabelle release from [AFP Downloads](https://isa-afp.org/download/), or select the matching entry archive in the official entry's **Download** dialog.

The build checks used **Isabelle2025-2** with the official AFP distribution dated 2026-08-12. The entry sources are also available as a standalone archive. AFP lists a 2026-10-26 entry archive for Isabelle2026 whose unpacked entry files match the 2026-08-12 archive byte for byte. [Full AFP distribution](https://isa-afp.org/release/afp-2026-08-12.tar.gz) · [2026-08-12 entry archive](https://isa-afp.org/release/afp-Projected_Gradient_Descent-2026-08-12.tar.gz) · [2026-10-26 entry archive](https://isa-afp.org/release/afp-Projected_Gradient_Descent-2026-10-26.tar.gz)

Put the Isabelle executable on your shell path and check it.

```bash
isabelle version
```

The library session is `Projected_Gradient_Descent` and its parent is `HOL-Analysis`, which is part of Isabelle. This entry has no additional AFP session dependencies. Your own client session can use `Projected_Gradient_Descent` as its parent.

### Use a full AFP installation

Set `AFP_ROOT` to the unpacked archive directory containing `thys/ROOTS`. If the archive is already registered with your Isabelle installation, omit the registration command. [AFP component setup](https://isa-afp.org/help/)

```bash
AFP_ROOT="/absolute/path/to/afp"
isabelle components -u "$AFP_ROOT/thys"
isabelle build Projected_Gradient_Descent
```

### Use an official entry archive for a one-off build

For the verified Isabelle2025-2 combination, unpack the dated entry archive and pass its session directory to `isabelle build`. Run the extraction in the directory where you downloaded the archive.

```bash
tar -xzf afp-Projected_Gradient_Descent-2026-08-12.tar.gz
AFP_ENTRY="$PWD/Projected_Gradient_Descent"
isabelle build -d "$AFP_ENTRY" Projected_Gradient_Descent
```

If a full AFP installation is registered, use that session directly or use a separate Isabelle user configuration for the one-off build. Register one source for the session name `Projected_Gradient_Descent` in a given invocation.

## 2. Build a minimal external theory

Create a directory outside the library and put these two files in it.

**`ROOT`**

```isabelle
session PGD_Quickstart = Projected_Gradient_Descent +
  theories
    PGD_Quickstart
```

**`PGD_Quickstart.thy`**

```isabelle
theory PGD_Quickstart
  imports "Projected_Gradient_Descent.Main_Results"
begin

lemmas client_convergence = projected_gradient_descent_sublinear_complexity

thm first_order_methods_public_api
thm first_order_methods_citation_surface
thm client_convergence

end
```

From the directory containing this client `ROOT`, build with the registered AFP installation or use the explicit path to the entry archive set above.

```bash
# Registered AFP installation
isabelle build -D .

# Official entry archive supplied for this invocation
isabelle build -d "$AFP_ENTRY" -D .
```

In Isabelle/jEdit, place the cursor on a `thm` command to see the facts in the Output panel. Load the client session and its directory when starting jEdit if you want the same context as the command-line build.

```bash
# Registered AFP installation
isabelle jedit -d . -R PGD_Quickstart PGD_Quickstart.thy

# Official entry archive supplied for this invocation
isabelle jedit -d "$AFP_ENTRY" -d . -R PGD_Quickstart PGD_Quickstart.thy
```

Use `thm projected_gradient_descent_sublinear_complexity` to see the exact premises before applying the alias. The [Theorem Index](THEOREM_INDEX.md) links each stable alias to its underlying AFP theory. The [Theory Map](THEORY_MAP.md) shows where the supporting definitions and proof layers live.

## 3. Apply a convergence theorem

The [independent example](../examples/downstream-client/README.md) works through minimizing $(x-2)^2/2$ on $[0,1]$. Prove `smooth_convex_on 1 C f G` from the derivative $G(x)=x-2$, convexity, and the exact quadratic expansion. Supply closedness and convexity of $C$, the projected iteration recurrence, and $x_0 \in C$. With $\alpha=1/2$, the step-size premises become $0<\alpha$ and $\alpha L\le 1$. At $x^*=1$, the first-order condition gives a zero projected-gradient mapping and hence a global-minimum certificate, even though $G(1)=-1$.

The following application in the example uses exactly those facts and the positive integer horizon `N`. Starting at $x_0=0$ makes the library's general bound simplify to $1/N$.

```isabelle
lemma boundary_objective_gap:
  assumes "0 < N"
  shows "boundary_objective (boundary_iterates N) - boundary_objective 1 \<le> 1 / real N"
  using projected_gradient_descent_sublinear_complexity[
    OF boundary_smooth boundary_closed boundary_convex boundary_iteration
      boundary_initial_feasible boundary_step_size boundary_minimum assms]
  by simp
```

## 4. Build against a standalone GitHub checkout

The checkout defines the same session name as AFP. For a local-source check, start in the repository root with the official AFP copy of this session unregistered in the Isabelle configuration you are using. The external client keeps the same qualified import and parent session. The official archives and the GitHub checkout differ in theory prose and proof-document presentation. The session configuration, citation propositions, and public group membership agree for the sources checked. [Verified GitHub source](https://github.com/lyuf09/projected-gradient-descent/tree/1e443e5d9b7210322ce488f29a62e584c500fcb2)

```bash
isabelle build -d . Projected_Gradient_Descent
isabelle build -d . -D examples/downstream-client
```

For the minimal client in a separate directory, use `isabelle build -d "$PGD_REPO" -D .` with `PGD_REPO` set to the absolute path of the checkout.

## Troubleshooting

| Symptom | Check |
| --- | --- |
| Shell reports `isabelle: command not found` | Use the executable under your Isabelle installation's `bin/` directory or add that directory to `PATH`. Run `isabelle version` again. |
| Unknown parent session `Projected_Gradient_Descent` | Register the full AFP `thys` directory, or pass `-d` with the exact entry directory containing its `ROOT`. Run `isabelle build -n -d "$AFP_ENTRY" Projected_Gradient_Descent` to check session discovery for an entry archive. |
| Duplicate session `Projected_Gradient_Descent` | Choose one source. When using a registered AFP, omit `-d` for the standalone checkout or one-off archive. For a standalone build, use a configuration without the AFP copy registered. |
| Bad session root directory in the AFP catalog | Check the directory named in the error. If your AFP tree is incomplete, extract a fresh full archive for your Isabelle release and register its `thys` directory, or use the official entry archive with `-d` in a clean configuration. |
| Cannot load theory `Main_Results` | Use the session-qualified import `"Projected_Gradient_Descent.Main_Results"` in the external theory. Check that the client `ROOT` declares `Projected_Gradient_Descent` as its parent. |
| AFP theories fail after an Isabelle upgrade | Compare `isabelle version` with the release label in the AFP entry's download dialog. Use the archive labeled for that Isabelle release. |
| The theorem fails to apply | Inspect `thm` output and verify the type of the space, the exact smoothness predicate, the step-size restriction, feasibility, and the horizon. The [index](THEOREM_INDEX.md) distinguishes sublinear objective gaps, residual certificates, and linear distance rates. |

## Cite the library

Cite Feier Lyu's *First-Order Methods for Smooth Convex Optimization in Isabelle/HOL*, published in the *Archive of Formal Proofs* on July 2, 2026. The repository provides the official AFP BibTeX and the preferred article citation in CFF. [BibTeX](../README.md#citation) · [CITATION.cff](../CITATION.cff)
