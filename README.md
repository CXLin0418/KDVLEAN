# KDVLEAN

A Lean 4 formalization, built on Mathlib, of uniform Sobolev bounds and spatial equicontinuity for KdV orbits on the real line and on the circle, for every real $s\ge-1$.

The development is complete. Both main theorems are proved with no `sorry`, and every theorem in the library uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The library has about 30,000 lines of Lean in 242 files, under the namespace `KdV`.

## Main import

```lean
import KdVLean                 -- the whole library
import KdVLean.UnifiedOrbit    -- real-line theorem
import KdVLean.Stage5.Main     -- periodic theorem
import KdVLean.OperatorIdeals  -- operator library on its own
```

## Main theorems

### Real line: `KdV.unified_bounded_spatialEquicontinuous_orbit`

For each real $s\ge-1$ and $M\ge0$ there is $B=B(s,M)\ge0$ such that the following holds for every set $S$ of real Schwartz profiles with $\Vert q_0\Vert_{H^s}\le M$ for all $q_0\in S$, and every family of supplied KdV trajectories $q(q_0,t)$ with $q(q_0,0)=q_0$.

- $\Vert q(q_0,t)\Vert_{H^s}\le B$ for every $q_0\in S$ and $t\in\mathbb R$. The bound $B$ is chosen before $S$ and $q$.
- If $S$ is spatially equicontinuous in $H^s$, the full orbit has uniformly vanishing $H^s$ Fourier tails and is spatially equicontinuous. Each cutoff or translation radius works for all members and all times at once.
- For each $q_0\in S$, the map $t\mapsto q(q_0,t)$ is continuous into $H^s$.

A supplied trajectory satisfies `IsSchwartzSolution Set.univ`: at each time one Schwartz velocity is the time derivative in both $H^{-1}$ and $H^1$, and it equals $-q_{xxx}+6qq_x$ pointwise. Existence, uniqueness and rough initial data lie outside the theorem. The squared $H^s$ norm uses the weight $(1+\xi^2)^s$.

### Circle $\mathbb R/\mathbb Z$: `KdV.Stage5.periodic_bounded_spatialEquicontinuous_orbit`

The same three conclusions hold for supplied trajectories with smooth real periodic slices. The periodic norm includes the zero mode and uses the frequencies $2\pi j$.

### Components

- `KdV.alpha_poisson_kdv_eq_zero` and `KdV.alpha_conserved_on_domain`: the trace series $\alpha$ Poisson-commutes with $H_{\mathrm{KdV}}$, and at fixed $\kappa>0$ it is conserved along a supplied trajectory in the Hilbert–Schmidt smallness domain.
- `KdV.OperatorIdeals`: Hilbert–Schmidt and trace-class operators, traces of products of square-integrable kernels and derivatives of finite trace polynomials. This part does not depend on KdV.

[`manifest.json`](manifest.json) lists these declarations and their modules.

## Build

Install [elan](https://github.com/leanprover/elan), then from the repository root:

```sh
lake exe cache get
lake build
```

Lean 4.34.1 is pinned in `lean-toolchain` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` in `lake-manifest.json`.

The CI workflow also runs the axiom audit and replays the two main modules in Lean's kernel:

```sh
lake env lean scripts/AuditAxioms.lean
lake env leanchecker --verbose KdVLean.UnifiedOrbit
lake env leanchecker --verbose KdVLean.Stage5.Main
```

`scripts/AuditAxioms.lean` follows the compiled dependencies of every theorem in `KdVLean`. It fails unless the axioms used are exactly the three above and no dependency is unsafe.

## Repository layout

- `KdVLean/`: the Lean sources. `KdVLean/OperatorIdeals/` is the operator library and `KdVLean/Stage5/` the periodic development.
- `KdVLean.lean`: the root import.
- `scripts/AuditAxioms.lean`: the axiom audit.
- `manifest.json`: the main theorems and components.

## How it was made

The author chose the problem, divided the proof into stages, wrote the initial notes for the author-led components, and determined the target statements and proof routes. OpenAI's GPT-6 Astra model, used through ChatGPT and its coding agent Codex, helped expand the lemmas and theorems into proof targets, organize their dependencies and generate the proof scripts, which Lean then checked. The author reviewed the definitions and both formal statements on 28 November 2026 and is responsible for all mathematical claims.

Before release, these exact sources passed a full build, the axiom audit and a fresh kernel replay on macOS, and an independent statement comparison and NanoDa kernel check on Linux. A paper describing the mathematics, the method and the verification is in preparation. Those records will be released with it.

## Mathematical background

Killip, Vişan and Zhang proved uniform Sobolev bounds for $-1\le s<1$ on $\mathbb R$ and $\mathbb T$ through the trace series of a renormalized perturbation determinant. Their construction is the starting point here. On the line, Koch and Tataru constructed conserved energies for every $s\ge-1$. Killip and Vişan established $H^{-1}$ boundedness and equicontinuity of each orbit as part of global well-posedness in $H^{-1}$.

- R. Killip, M. Vişan and X. Zhang, *Low regularity conservation laws for integrable PDE*, [arXiv:1708.05362](https://arxiv.org/abs/1708.05362).
- R. Killip and M. Vişan, *KdV is wellposed in $H^{-1}$*, [arXiv:1802.04851](https://arxiv.org/abs/1802.04851).
- H. Koch and D. Tataru, *Conserved energies for the cubic NLS in 1-d*, [arXiv:1607.02534](https://arxiv.org/abs/1607.02534).

## Citation

Use [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button) and name the version you used.

## License

Copyright 2026 Xilin Chen. Licensed under the [Apache License 2.0](LICENSE).
