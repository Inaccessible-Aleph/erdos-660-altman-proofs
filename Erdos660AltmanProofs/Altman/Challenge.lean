/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Erdős Problem 660, planar Altman variant

Copied verbatim from `FormalConjectures/ErdosProblems/660.lean`,
`FormalConjecturesForMathlib/Geometry/2d.lean`, and
`FormalConjecturesForMathlib/Geometry/Metric.lean` in `google-deepmind/formal-conjectures` at
commit `e1528c85e79cbeb98f16943eeef9079c068c79e7` (The Formal Conjectures Authors, Apache-2.0).
Only `FormalConjecturesUtil` imports, attributes, and unrelated declarations are omitted. The
`sorry` marks the theorem statement to be proved.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped Finset

section Metric

variable {X : Type*} [MetricSpace X]

/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def distanceSet (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) ↦ dist pair.1 pair.2

/--
Given a finite set of points in a metric space, we define the number of distinct distances
between pairs of points.
-/
noncomputable def distinctDistances (points : Finset X) : ℕ :=
  #(distanceSet points)

end Metric

open scoped EuclideanGeometry

namespace Erdos660

/--
For the similar problem in $\mathbb{R}^2$ there are always at least $n/2$ distances, as proved by
Altman [Al63].
-/
theorem erdos_660.variants.altman_planar (n : ℕ) (P : Finset ℝ²)
    (hcard : P.card = n) (hconv : ConvexIndependent ℝ ((↑) : ↥(P : Set ℝ²) → ℝ²))
    (haff : affineSpan ℝ (P : Set ℝ²) = ⊤) :
    n / 2 ≤ distinctDistances P := by
  sorry

end Erdos660
