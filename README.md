# Formal Proof of Altman's Planar Distinct-Distances Theorem (Erdős Problem 660, Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalization of Altman's planar distinct-distances
theorem (`Erdos660.erdos_660.variants.altman_planar`) from
[Erdős Problem 660](https://www.erdosproblems.com/660), structured as a Palomar Challenge/Solution
pair depending only on canonical Mathlib (`v4.36.0`), with definitions copied verbatim from
`google-deepmind/formal-conjectures` (`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Entry

- **Planar Altman lower bound (`Erdos660.erdos_660.variants.altman_planar`)**:
  - Challenge: `Erdos660AltmanProofs/Altman/Challenge.lean`
  - Solution: `Erdos660AltmanProofs/Altman/Solution.lean`
  - Comparator config: `Erdos660AltmanProofs/Altman/comparator.json`
  - Metadata: `Erdos660AltmanProofs/Altman/formalization.yaml`
  - Supporting modules:
    - `Erdos660AltmanProofs/ConvexOrder.lean` — `ConvexIndependent` + `affineSpan = ⊤` → `3 ≤ P.card`,
      non-collinearity, algebraic cross-product cyclic ordering around the leftmost-bottommost vertex,
      strict CCW convexity (`IsStrictCcwPolygon`), and cyclic rotation invariance.
    - `Erdos660AltmanProofs/ChordGeometry.lean` — 2D Lagrange identity, strict triangle inequality,
      strict convex quadrilateral diagonal inequality, ray-order unoriented angle additivity,
      triangle side-angle monotonicity, and 3-point/4-point chord merge inequalities on one side
      of a polygon diameter.
    - `Erdos660AltmanProofs/AltmanCore.lean` — diameter arc orientation (`n ≤ 2 * r`), strictly
      increasing minimum-span chord chain `m₁ < m₂ < ... < m_{r-1}`, and antipodal diameter
      switching for even `n`.
  - Statement: for every finite set `P ⊆ ℝ²` of cardinality `n` that is `ConvexIndependent` and
    affinely spans `ℝ²`, `n / 2 ≤ distinctDistances P` (E. Altman, 1963 / 1972).

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

All proved theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
