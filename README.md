# SendovProof

Lean 4 formalization of the analytical polar-origin incompatibility
lemma and the strict Sendov theorem for interior zeros.

## Main result

For every complex polynomial P of degree at least two, whose zeros
belong to the closed unit disk, every interior zero a admits a
critical point w satisfying |w - a| < 1.

The formalization allows arbitrary complex polynomials, including
multiple zeros and critical points.

## Principal declarations

- `SendovProof.analytical_polar_origin_incompatibility`
- `SendovProof.analytical_polar_origin_incompatibility_raw`
- `SendovProof.strict_sendov_interior`

## Reproducibility

Lean version: 4.24.0

Mathlib revision:
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`

With Lean installed through Elan, run the following commands from
the project directory:

```bash
lake exe cache get
lake build
lake lean Audit.lean
```

The dependency versions are pinned in `lean-toolchain` and
`lake-manifest.json`.

## Axiom audit

The successful audit reports precisely the standard axioms:

```
[propext, Classical.choice, Quot.sound]
```

No `sorryAx` or additional mathematical axioms are reported.
The recorded audit output is included in `Audit-result.txt`.

## Scope

The formal development establishes the strict interior Sendov bound.
The boundary case and the equality characterization are treated in
the accompanying manuscript using Rubinstein's classical theorem.

## Paper

## Paper

Jorge A. Borrego-Morell,
*An Elementary Proof of Sendov's Conjecture via the
Polar–Origin Inequalities*, 2026.

[arXiv:2611.37234 [math.CV]](https://arxiv.org/abs/2611.37234)
