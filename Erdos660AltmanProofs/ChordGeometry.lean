/-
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

public import Mathlib.Geometry.Euclidean.Triangle
public import Erdos660AltmanProofs.ConvexOrder

/-!
# Elementary Chord and Angle Geometry for Strictly Convex Polygons

This module establishes the Euclidean geometry lemmas driving our modern Altman (1972) proof:
1. 2D Lagrange identity and strict triangle inequality for non-collinear vectors.
2. Strict convex quadrilateral diagonal inequality (`dist a b + dist c d < dist a c + dist b d`).
3. Ray-order unoriented angle additivity (`∠ a v c = ∠ a v b + ∠ b v c`) via `cross2 > 0` and
   `Real.injOn_cos` (requiring neither `Module.Oriented` nor `Real.Angle`).
4. Triangle larger-side-opposes-larger-angle (`dist a b ≤ dist b c → ∠ a c b ≤ ∠ c a b`).
5. Three-point and four-point chord merge inequalities on one side of a polygon diameter `A₀ Aᵣ`.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace Erdos660AltmanProofs

/-- Squared Euclidean norm in `Plane` expanded into coordinates. -/
lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Real inner product in `Plane` expanded into coordinates. -/
lemma inner_plane (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  change ∑ i : Fin 2, inner ℝ (u i) (v i) = u 0 * v 0 + u 1 * v 1
  simp [Fin.sum_univ_two, mul_comm]

/--
Lagrange's identity in `ℝ²`: `‖u‖ ^ 2 * ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + cross2 u v ^ 2`.

- **Intuition**: `(|u||v|cos θ)² + (|u||v|sin θ)² = |u|²|v|²`.
- **Necessity of hypotheses**: unconditional algebraic identity in `ℝ²`.
-/
lemma lagrange_plane (u v : Plane) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + cross2 u v ^ 2 := by
  rw [norm_sq_plane, norm_sq_plane, inner_plane, cross2]
  ring

/--
Strict 2D triangle inequality: if `cross2 u v ≠ 0`, then `‖u + v‖ < ‖u‖ + ‖v‖`.

- **Intuition**: by Lagrange's identity, `cross2 u v ≠ 0` forces `inner ℝ u v < ‖u‖ * ‖v‖`, so
  `‖u + v‖² < (‖u‖ + ‖v‖)²`.
- **Necessity of hypotheses**:
  - Without `cross2 u v ≠ 0`, parallel same-direction vectors `u = v ≠ 0` achieve equality
    `‖u + v‖ = ‖u‖ + ‖v‖`.
-/
lemma norm_add_lt_of_cross2_ne_zero {u v : Plane} (h : cross2 u v ≠ 0) :
    ‖u + v‖ < ‖u‖ + ‖v‖ := by
  have hlag := lagrange_plane u v
  have hcr : 0 < cross2 u v ^ 2 := sq_pos_of_ne_zero h
  have hinner : inner ℝ u v < ‖u‖ * ‖v‖ := by
    have hsq : (inner ℝ u v) ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by nlinarith
    have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
    nlinarith
  have hadd_sq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane, norm_sq_plane, inner_plane]
    simp only [PiLp.add_apply]
    ring
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

/--
Strict convex quadrilateral diagonal inequality: if four points `a, b, c, d` form a strictly
counter-clockwise convex quadrilateral, then the sum of a pair of opposite sides is strictly less
than the sum of the two diagonals (`dist a b + dist c d < dist a c + dist b d`).

- **Intuition**: the diagonal intersection point `o` is a strict convex combination of both `(a, c)`
  and `(b, d)`, and is non-collinear with `(a, b)` and `(c, d)`, so applying the strict triangle
  inequality to `△aob` and `△cod` and summing yields the result.
- **Necessity of hypotheses**:
  - Without strict convexity of all four triples, if `d` lies inside `△abc` (a dart quadrilateral),
    the diagonals do not intersect inside the segments and `dist a b + dist c d` can exceed
    `dist a c + dist b d`.
-/
lemma quad_diag_ineq {a b c d : Plane}
    (habc : 0 < cross a b c) (hacd : 0 < cross a c d)
    (hbcd : 0 < cross b c d) (habd : 0 < cross a b d) :
    dist a b + dist c d < dist a c + dist b d := by
  let d₁ : ℝ := cross a b c
  let d₂ : ℝ := cross a c d
  let d₃ : ℝ := cross b c d
  let d₄ : ℝ := cross a b d
  have hsum : d₁ + d₂ = d₃ + d₄ := by
    simp only [d₁, d₂, d₃, d₄, cross, cross2, PiLp.sub_apply]
    ring
  have hpos : 0 < d₁ + d₂ := by linarith
  let o : Plane := (d₂ / (d₁ + d₂)) • b + (d₁ / (d₁ + d₂)) • d
  have ho_ac : o = (d₃ / (d₁ + d₂)) • a + (d₄ / (d₁ + d₂)) • c := by
    ext i
    fin_cases i
    · change d₂ / (d₁ + d₂) * b 0 + d₁ / (d₁ + d₂) * d 0 =
        d₃ / (d₁ + d₂) * a 0 + d₄ / (d₁ + d₂) * c 0
      field_simp [hpos.ne']
      simp only [d₁, d₂, d₃, d₄, cross, cross2, PiLp.sub_apply]
      ring
    · change d₂ / (d₁ + d₂) * b 1 + d₁ / (d₁ + d₂) * d 1 =
        d₃ / (d₁ + d₂) * a 1 + d₄ / (d₁ + d₂) * c 1
      field_simp [hpos.ne']
      simp only [d₁, d₂, d₃, d₄, cross, cross2, PiLp.sub_apply]
      ring
  have hao : a - o = (d₄ / (d₁ + d₂)) • (a - c) := by
    ext i
    rw [ho_ac]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
    rw [hsum]
    ring
  have hoc : o - c = (d₃ / (d₁ + d₂)) • (a - c) := by
    ext i
    rw [ho_ac]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
    rw [hsum]
    ring
  have hbo : b - o = (d₁ / (d₁ + d₂)) • (b - d) := by
    ext i
    simp only [o, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
    ring
  have hod : o - d = (d₂ / (d₁ + d₂)) • (b - d) := by
    ext i
    simp only [o, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
    ring
  have hcr_acbd : cross2 (a - c) (b - d) = d₁ + d₂ := by
    simp only [d₁, d₂, cross, cross2, PiLp.sub_apply]
    ring
  have hcr1 : cross2 (a - o) (o - b) ≠ 0 := by
    have heq : cross2 (a - o) (o - b) = -(d₄ * d₁ / (d₁ + d₂)) := by
      have hob : o - b = -(d₁ / (d₁ + d₂)) • (b - d) := by
        rw [← neg_sub, hbo, neg_smul]
      rw [hao, hob]
      have h1 : cross2 ((d₄ / (d₁ + d₂)) • (a - c)) (-(d₁ / (d₁ + d₂)) • (b - d)) =
          -(d₄ * d₁ / (d₁ + d₂) ^ 2) * cross2 (a - c) (b - d) := by
        simp only [cross2, PiLp.smul_apply, smul_eq_mul]
        field_simp [hpos.ne']
        ring
      rw [h1, hcr_acbd]
      field_simp [hpos.ne']
    rw [heq]
    have hpos_num : 0 < d₄ * d₁ / (d₁ + d₂) := by positivity
    linarith
  have hcr2 : cross2 (c - o) (o - d) ≠ 0 := by
    have heq : cross2 (c - o) (o - d) = -(d₃ * d₂ / (d₁ + d₂)) := by
      have hco : c - o = -(d₃ / (d₁ + d₂)) • (a - c) := by
        rw [← neg_sub, hoc, neg_smul]
      rw [hco, hod]
      have h1 : cross2 (-(d₃ / (d₁ + d₂)) • (a - c)) ((d₂ / (d₁ + d₂)) • (b - d)) =
          -(d₃ * d₂ / (d₁ + d₂) ^ 2) * cross2 (a - c) (b - d) := by
        simp only [cross2, PiLp.smul_apply, smul_eq_mul]
        field_simp [hpos.ne']
        ring
      rw [h1, hcr_acbd]
      field_simp [hpos.ne']
    rw [heq]
    have hpos_num : 0 < d₃ * d₂ / (d₁ + d₂) := by positivity
    linarith
  have htri1 : dist a b < dist a o + dist o b := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsub : a - b = (a - o) + (o - b) := by abel
    rw [hsub]
    exact norm_add_lt_of_cross2_ne_zero hcr1
  have htri2 : dist c d < dist c o + dist o d := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsub : c - d = (c - o) + (o - d) := by abel
    rw [hsub]
    exact norm_add_lt_of_cross2_ne_zero hcr2
  have hac_eq : dist a o + dist c o = dist a c := by
    rw [dist_eq_norm, dist_comm c o, dist_eq_norm, dist_eq_norm, hao, hoc, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← add_mul]
    have h1 : d₄ / (d₁ + d₂) + d₃ / (d₁ + d₂) = 1 := by
      field_simp [hpos.ne']
      linarith [hsum]
    rw [h1, one_mul]
  have hbd_eq : dist o b + dist o d = dist b d := by
    rw [dist_comm o b, dist_eq_norm, dist_eq_norm, dist_eq_norm, hbo, hod, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← add_mul]
    have h1 : d₁ / (d₁ + d₂) + d₂ / (d₁ + d₂) = 1 := by
      field_simp [hpos.ne']
    rw [h1, one_mul]
  linarith

/--
Corollary of `quad_diag_ineq` for the other pair of opposite sides:
`dist b c + dist d a < dist a c + dist b d`.
-/
lemma quad_diag_ineq' {a b c d : Plane}
    (habc : 0 < cross a b c) (hacd : 0 < cross a c d)
    (hbcd : 0 < cross b c d) (habd : 0 < cross a b d) :
    dist b c + dist d a < dist a c + dist b d := by
  have h := quad_diag_ineq hbcd (by rwa [← cross_cyclic])
    (by rwa [← cross_cyclic]) (by rwa [cross_cyclic, cross_cyclic])
  rw [dist_comm c a] at h
  linarith

/--
For two vectors with `0 < cross2 u v`, `Real.sin (InnerProductGeometry.angle u v)` equals
`cross2 u v / (‖u‖ * ‖v‖)`.

- **Intuition**: `sin θ ≥ 0` on `[0, π]` and `sin² θ = 1 - cos² θ = cross2(u, v)² / (‖u‖² ‖v‖²)`.
- **Necessity of hypotheses**:
  - Without `0 < cross2 u v`, when `cross2 u v < 0`, `sin (angle u v) ≥ 0` while `cross2 u v < 0`,
    so the signs disagree.
-/
lemma sin_angle_eq_cross2_div {u v : Plane} (h : 0 < cross2 u v) :
    Real.sin (InnerProductGeometry.angle u v) = cross2 u v / (‖u‖ * ‖v‖) := by
  have hne : ‖u‖ * ‖v‖ ≠ 0 := by
    intro h0
    have hlag := lagrange_plane u v
    have : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 0 := by nlinarith
    nlinarith [sq_pos_of_pos h]
  have hpos : 0 < ‖u‖ * ‖v‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hne.symm
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    InnerProductGeometry.sin_angle_nonneg u v
  have hrhs_nn : 0 ≤ cross2 u v / (‖u‖ * ‖v‖) := div_nonneg h.le hpos.le
  have hsq : Real.sin (InnerProductGeometry.angle u v) ^ 2 = (cross2 u v / (‖u‖ * ‖v‖)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    rw [InnerProductGeometry.cos_angle] at h1
    have hlag := lagrange_plane u v
    have hpos2 : (‖u‖ * ‖v‖) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [div_pow] at h1 ⊢
    have hmul : Real.sin (InnerProductGeometry.angle u v) ^ 2 * (‖u‖ * ‖v‖) ^ 2 +
        inner ℝ u v ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
      have := congrArg (· * (‖u‖ * ‖v‖) ^ 2) h1
      rw [add_mul, div_mul_cancel₀ _ hpos2, one_mul] at this
      exact this
    have hnum : Real.sin (InnerProductGeometry.angle u v) ^ 2 * (‖u‖ * ‖v‖) ^ 2 =
        cross2 u v ^ 2 := by
      nlinarith
    rw [eq_div_iff hpos2]
    exact hnum
  nlinarith

/--
If `0 < cross2 u v`, the unoriented angle between `u` and `v` lies strictly in `(0, π)`.
-/
lemma angle_pos_and_lt_pi_of_cross2_pos {u v : Plane} (h : 0 < cross2 u v) :
    0 < InnerProductGeometry.angle u v ∧ InnerProductGeometry.angle u v < Real.pi := by
  have hne : ‖u‖ * ‖v‖ ≠ 0 := by
    intro h0
    have hlag := lagrange_plane u v
    have : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 0 := by nlinarith
    nlinarith [sq_pos_of_pos h]
  have hpos : 0 < ‖u‖ * ‖v‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hne.symm
  have hsin : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    rw [sin_angle_eq_cross2_div h]
    exact div_pos h hpos
  have h0 : 0 ≤ InnerProductGeometry.angle u v := InnerProductGeometry.angle_nonneg u v
  have hpi : InnerProductGeometry.angle u v ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  constructor
  · refine lt_of_le_of_ne h0 ?_
    intro heq
    rw [← heq, Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  · refine lt_of_le_of_ne hpi ?_
    intro heq
    rw [heq, Real.sin_pi] at hsin
    exact lt_irrefl 0 hsin

/--
Ray-order additivity of unoriented angles in `ℝ²`: if three vectors satisfy
`0 < cross2 u v`, `0 < cross2 v w`, and `0 < cross2 u w`, then
`angle u w = angle u v + angle v w`.

- **Intuition**: letting `α = angle u v`, `β = angle v w`, `γ = angle u w ∈ (0, π)`, coordinate
  identities yield `cos (α + β) = cos γ` and `sin (α + β) = sin γ > 0`, forcing `α + β ∈ (0, π)`
  and hence `α + β = γ` by `Real.injOn_cos`.
- **Necessity of hypotheses**:
  - Without `0 < cross2 u w`, three vectors spaced by `120°` have `α = β = 2π/3` and `γ = 2π/3`,
    so `α + β = 4π/3 ≠ 2π/3`.
-/
lemma angle_add_of_cross2_pos {u v w : Plane}
    (huv : 0 < cross2 u v) (hvw : 0 < cross2 v w) (huw : 0 < cross2 u w) :
    InnerProductGeometry.angle u w =
      InnerProductGeometry.angle u v + InnerProductGeometry.angle v w := by
  set α := InnerProductGeometry.angle u v
  set β := InnerProductGeometry.angle v w
  set γ := InnerProductGeometry.angle u w
  have hα := angle_pos_and_lt_pi_of_cross2_pos huv
  have hβ := angle_pos_and_lt_pi_of_cross2_pos hvw
  have hγ := angle_pos_and_lt_pi_of_cross2_pos huw
  have hnorm_pos : ∀ {x y : Plane}, 0 < cross2 x y → 0 < ‖x‖ ∧ 0 < ‖y‖ := by
    intro x y hxy
    have hlag := lagrange_plane x y
    have hsq : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by nlinarith [sq_pos_of_pos hxy]
    have hx : ‖x‖ ≠ 0 := by intro h; simp [h] at hsq
    have hy : ‖y‖ ≠ 0 := by intro h; simp [h] at hsq
    exact ⟨lt_of_le_of_ne (norm_nonneg x) hx.symm, lt_of_le_of_ne (norm_nonneg y) hy.symm⟩
  have ⟨hu, hv⟩ := hnorm_pos huv
  have ⟨_, hw⟩ := hnorm_pos hvw
  have hcos_eq : Real.cos (α + β) = Real.cos γ := by
    rw [Real.cos_add, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
      InnerProductGeometry.cos_angle, sin_angle_eq_cross2_div huv, sin_angle_eq_cross2_div hvw]
    field_simp [hu.ne', hv.ne', hw.ne']
    rw [norm_sq_plane v, inner_plane, inner_plane, inner_plane, cross2, cross2]
    ring
  have hsin_eq : Real.sin (α + β) = Real.sin γ := by
    rw [Real.sin_add, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
      sin_angle_eq_cross2_div huv, sin_angle_eq_cross2_div hvw, sin_angle_eq_cross2_div huw]
    field_simp [hu.ne', hv.ne', hw.ne']
    rw [norm_sq_plane v, inner_plane, inner_plane, cross2, cross2, cross2]
    ring
  have hsin_pos : 0 < Real.sin (α + β) := by
    rw [hsin_eq, sin_angle_eq_cross2_div huw]
    positivity
  have hab_le_pi : α + β ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hpos_sub : 0 < α + β - Real.pi := by linarith
    have hlt_pi_sub : α + β - Real.pi < Real.pi := by linarith [hα.2, hβ.2]
    have hneg : Real.sin (α + β) = -Real.sin (α + β - Real.pi) := by
      have h1 := Real.sin_add_pi (α + β - Real.pi)
      rwa [sub_add_cancel] at h1
    have hpos_sin : 0 < Real.sin (α + β - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi hpos_sub hlt_pi_sub
    linarith
  exact Real.injOn_cos ⟨hγ.1.le, hγ.2.le⟩ ⟨by linarith [hα.1, hβ.1], hab_le_pi⟩ hcos_eq.symm

/--
Vertex ray-order additivity for Euclidean angles `∠ a v c`: if `0 < cross v a b`,
`0 < cross v b c`, and `0 < cross v a c`, then `∠ a v c = ∠ a v b + ∠ b v c`.
-/
lemma eangle_add_of_cross_pos {v a b c : Plane}
    (hab : 0 < cross v a b) (hbc : 0 < cross v b c) (hac : 0 < cross v a c) :
    ∠ a v c = ∠ a v b + ∠ b v c :=
  angle_add_of_cross2_pos hab hbc hac

/--
Positivity of the Euclidean angle `∠ a v b` whenever `0 < cross v a b`.
-/
lemma eangle_pos_of_cross_pos {v a b : Plane} (hab : 0 < cross v a b) :
    0 < ∠ a v b :=
  (angle_pos_and_lt_pi_of_cross2_pos hab).1

/--
Larger side opposes larger angle in a non-degenerate triangle: if `a, b, c` are pairwise distinct
and `dist a b ≤ dist b c`, then `∠ a c b ≤ ∠ c a b`.

- **Intuition**: by the law of cosines, `cos (∠ c a b) ≤ cos (∠ a c b)` reduces to
  `dist a b ≤ dist b c` after clearing denominators, and `Real.cos` is strictly decreasing on
  `[0, π]`.
- **Necessity of hypotheses**:
  - Without `a ≠ b`, `b ≠ c`, `a ≠ c`, degenerate zero-vector angles default to `π / 2` in
    Mathlib, breaking the comparison.
-/
lemma angle_le_angle_of_dist_le {a b c : Plane}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hdist : dist a b ≤ dist b c) :
    ∠ a c b ≤ ∠ c a b := by
  set x := dist a b
  set y := dist b c
  set z := dist a c
  have hx : 0 < x := dist_pos.mpr hab
  have hy : 0 < y := dist_pos.mpr hbc
  have hz : 0 < z := dist_pos.mpr hac
  have hlaw_a : y * y = z * z + x * x - 2 * z * x * Real.cos (∠ c a b) := by
    have h :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        c a b
    simpa [x, y, z, dist_comm] using h
  have hlaw_c : x * x = z * z + y * y - 2 * z * y * Real.cos (∠ a c b) := by
    have h :=
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        a c b
    simpa [x, y, z, dist_comm] using h
  have htri : z ≤ x + y := dist_triangle a b c
  have hdiff : 2 * z * x * y * (Real.cos (∠ a c b) - Real.cos (∠ c a b)) =
      (y - x) * ((x + y) ^ 2 - z ^ 2) := by
    nlinarith [hlaw_a, hlaw_c]
  have hrhs_nn : 0 ≤ (y - x) * ((x + y) ^ 2 - z ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hcos_le : Real.cos (∠ c a b) ≤ Real.cos (∠ a c b) := by
    have hden : 0 < 2 * z * x * y := by positivity
    nlinarith
  by_contra hlt
  push Not at hlt
  have hanti := Real.strictAntiOn_cos
    ⟨EuclideanGeometry.angle_nonneg c a b, EuclideanGeometry.angle_le_pi c a b⟩
    ⟨EuclideanGeometry.angle_nonneg a c b, EuclideanGeometry.angle_le_pi a c b⟩ hlt
  linarith

/-- Helper: distinct vertices of a strictly CCW triple are pairwise distinct. -/
private lemma ne_of_cross_pos {a b c : Plane} (h : 0 < cross a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simp [cross, cross2] at h
  · rintro rfl
    simp only [cross, cross2_self] at h
    exact lt_irrefl 0 h
  · rintro rfl
    simp [cross, cross2] at h

/-- Cyclic rotation helper 1 for `IsStrictCcwPolygon`: `i < j < k → 0 < cross (A j) (A k) (A i)`. -/
private lemma ccw_rot1 {n : ℕ} {A : Fin n → Plane} (hA : IsStrictCcwPolygon A)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < cross (A j) (A k) (A i) := by
  rw [← cross_cyclic]
  exact hA hij hjk

/-- Cyclic rotation helper 2 for `IsStrictCcwPolygon`: `i < j < k → 0 < cross (A k) (A i) (A j)`. -/
private lemma ccw_rot2 {n : ℕ} {A : Fin n → Plane} (hA : IsStrictCcwPolygon A)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < cross (A k) (A i) (A j) := by
  rw [cross_cyclic]
  exact hA hij hjk

/--
Three-point chord merge lemma on one side of a diameter `A 0`–`A r`:
if `A : Fin n → Plane` is a strictly CCW convex polygon, `A 0`–`A r` is a diameter (all pairwise
distances `≤ dist (A 0) (A r)`), and `0 ≤ a < b < d ≤ r` with `¬(a = 0 ∧ d = r)`, then
`min (dist (A a) (A b)) (dist (A b) (A d)) < dist (A a) (A d)`.

- **Intuition**: in `△(A 0)(A b)(A r)`, `A 0 A r` is a longest side so `∠ (A 0) (A b) (A r) ≥ π/3`.
  By convexity and `¬(a = 0 ∧ d = r)`, `∠ (A a) (A b) (A d) > ∠ (A 0) (A b) (A r) ≥ π/3`.
  If `A a A d` were `≤` both `A a A b` and `A b A d`, then `∠ (A a) (A b) (A d)` would be the
  smallest angle of `△(A a)(A b)(A d)`, forcing `≤ π/3`, contradiction.
- **Necessity of hypotheses**:
  - Without `¬(a = 0 ∧ d = r)`, an equilateral triangle `(A 0, A 1, A 2)` of side `d₁` has
    `min (dist A₀ A₁) (dist A₁ A₂) = d₁ = dist A₀ A₂`.
-/
lemma chord_merge_three {n : ℕ} [NeZero n] {A : Fin n → Plane} (hA : IsStrictCcwPolygon A)
    {r : Fin n} (hdiam : ∀ i j : Fin n, dist (A i) (A j) ≤ dist (A 0) (A r))
    {a b d : Fin n} (hab : a < b) (hbd : b < d) (hdr : d ≤ r)
    (hne : ¬(a = 0 ∧ d = r)) :
    min (dist (A a) (A b)) (dist (A b) (A d)) < dist (A a) (A d) := by
  have h0b : (0 : Fin n) < b := lt_of_le_of_lt (Fin.zero_le a) hab
  have hbr : b < r := lt_of_lt_of_le hbd hdr
  have ⟨h0b_ne, hbr_ne, h0r_ne⟩ := ne_of_cross_pos (hA h0b hbr)
  have hge_pi3 : Real.pi / 3 ≤ ∠ (A 0) (A b) (A r) := by
    have h1 : ∠ (A b) (A 0) (A r) ≤ ∠ (A 0) (A b) (A r) := by
      have h := angle_le_angle_of_dist_le (a := A b) (b := A r) (c := A 0)
        hbr_ne h0r_ne.symm h0b_ne.symm (by simpa [dist_comm] using hdiam b r)
      simpa [EuclideanGeometry.angle_comm] using h
    have h2 : ∠ (A b) (A r) (A 0) ≤ ∠ (A 0) (A b) (A r) := by
      have h := angle_le_angle_of_dist_le (a := A b) (b := A 0) (c := A r)
        h0b_ne.symm h0r_ne hbr_ne (by simpa [dist_comm] using hdiam 0 b)
      simpa [EuclideanGeometry.angle_comm] using h
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (A r) h0b_ne.symm
    rw [EuclideanGeometry.angle_comm (A r) (A 0) (A b)] at hsum
    linarith
  have hstep1 : ∠ (A 0) (A b) (A r) ≤ ∠ (A 0) (A b) (A d) := by
    rcases eq_or_lt_of_le hdr with rfl | hdltr
    · exact le_rfl
    · have hadd : ∠ (A d) (A b) (A 0) = ∠ (A d) (A b) (A r) + ∠ (A r) (A b) (A 0) :=
        eangle_add_of_cross_pos (hA hbd hdltr) (ccw_rot1 hA h0b hbr) (ccw_rot1 hA h0b hbd)
      have hpos : 0 < ∠ (A d) (A b) (A r) := eangle_pos_of_cross_pos (hA hbd hdltr)
      rw [EuclideanGeometry.angle_comm (A 0) (A b) (A r),
        EuclideanGeometry.angle_comm (A 0) (A b) (A d)]
      linarith
  have hstrict : ∠ (A 0) (A b) (A r) < ∠ (A a) (A b) (A d) := by
    by_cases ha0 : a = 0
    · have hdltr : d < r := lt_of_le_of_ne hdr (fun h ↦ hne ⟨ha0, h⟩)
      have hadd : ∠ (A d) (A b) (A 0) = ∠ (A d) (A b) (A r) + ∠ (A r) (A b) (A 0) :=
        eangle_add_of_cross_pos (hA hbd hdltr) (ccw_rot1 hA h0b hbr) (ccw_rot1 hA h0b hbd)
      have hpos : 0 < ∠ (A d) (A b) (A r) := eangle_pos_of_cross_pos (hA hbd hdltr)
      rw [ha0, EuclideanGeometry.angle_comm (A 0) (A b) (A r),
        EuclideanGeometry.angle_comm (A 0) (A b) (A d)]
      linarith
    · have h0a : (0 : Fin n) < a := lt_of_le_of_ne (Fin.zero_le a) (Ne.symm ha0)
      have hadd : ∠ (A d) (A b) (A a) = ∠ (A d) (A b) (A 0) + ∠ (A 0) (A b) (A a) :=
        eangle_add_of_cross_pos (ccw_rot1 hA h0b hbd) (ccw_rot2 hA h0a hab)
          (ccw_rot1 hA hab hbd)
      have hpos : 0 < ∠ (A 0) (A b) (A a) := eangle_pos_of_cross_pos (ccw_rot2 hA h0a hab)
      rw [EuclideanGeometry.angle_comm (A a) (A b) (A d)]
      rw [EuclideanGeometry.angle_comm (A 0) (A b) (A d)] at hstep1
      linarith
  by_contra hle
  push Not at hle
  have hle1 : dist (A a) (A d) ≤ dist (A a) (A b) := hle.trans (min_le_left _ _)
  have hle2 : dist (A a) (A d) ≤ dist (A b) (A d) := hle.trans (min_le_right _ _)
  have ⟨hab_ne, hbd_ne, had_ne⟩ := ne_of_cross_pos (hA hab hbd)
  have hang1 : ∠ (A a) (A b) (A d) ≤ ∠ (A b) (A a) (A d) :=
    angle_le_angle_of_dist_le (a := A a) (b := A d) (c := A b)
      had_ne hbd_ne.symm hab_ne (by simpa [dist_comm] using hle2)
  have hang2 : ∠ (A a) (A b) (A d) ≤ ∠ (A b) (A d) (A a) := by
    have h := angle_le_angle_of_dist_le (a := A d) (b := A a) (c := A b)
      had_ne.symm hab_ne hbd_ne.symm (by simpa [dist_comm] using hle1)
    simpa [EuclideanGeometry.angle_comm] using h
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (A d) hab_ne.symm
  rw [EuclideanGeometry.angle_comm (A d) (A a) (A b)] at hsum
  linarith

/--
Core six-point convex hexagon angle-sum contradiction for the interior case of 4-point chord merge:
if `A 0, A a, A b, A c, A d, A r` are six points in strictly CCW convex order with
`dist (A 0) (A c) ≤ dist (A 0) (A r)` and `dist (A b) (A r) ≤ dist (A 0) (A r)`, then
`min (dist (A a) (A c)) (dist (A b) (A d)) < dist (A a) (A d)`.

- **Intuition**: combining the angle sum `2π` of the convex quadrilateral `(A 0, A a, A d, A r)`
  with the triangle angle sums of `△A₀AₐA_b` and `△A_cA_dAᵣ` gives the exact identity
  `∠ A_b A₀ Aᵣ + ∠ A₀ Aᵣ A_c = ∠ A_b Aₐ A_d + ∠ A_c A_d Aₐ + ∠ A₀ A_b Aₐ + ∠ A_d A_c Aᵣ`.
  Assuming `dist Aₐ A_d ≤ min (dist Aₐ A_c) (dist A_b A_d)` yields
  `∠ A_b Aₐ A_d > ∠ A₀ A_b Aₐ + ∠ A_b A₀ Aᵣ` and `∠ A_c A_d Aₐ > ∠ A_d A_c Aᵣ + ∠ A₀ Aᵣ A_c`,
  whose sum contradicts the identity.
- **Necessity of hypotheses**:
  - Without the outer diameter bounds `dist A₀ A_c ≤ dist A₀ Aᵣ` and `dist A_b Aᵣ ≤ dist A₀ Aᵣ`,
    a rectangle `(Aₐ, A_b, A_c, A_d)` has diagonals strictly longer than its horizontal base
    `dist Aₐ A_d`.
-/
lemma chord_merge_four_interior {n : ℕ} [NeZero n] {A : Fin n → Plane}
    (hA : IsStrictCcwPolygon A)
    {a b c d r : Fin n} (h0a : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hdr : d < r)
    (h0c : dist (A 0) (A c) ≤ dist (A 0) (A r))
    (hbr : dist (A b) (A r) ≤ dist (A 0) (A r)) :
    min (dist (A a) (A c)) (dist (A b) (A d)) < dist (A a) (A d) := by
  by_contra hle
  push Not at hle
  have hle_ac : dist (A a) (A d) ≤ dist (A a) (A c) := hle.trans (min_le_left _ _)
  have hle_bd : dist (A a) (A d) ≤ dist (A b) (A d) := hle.trans (min_le_right _ _)
  have h0b : (0 : Fin n) < b := h0a.trans hab
  have h0c_lt : (0 : Fin n) < c := h0b.trans hbc
  have h0d : (0 : Fin n) < d := h0c_lt.trans hcd
  have hac : a < c := hab.trans hbc
  have had : a < d := hac.trans hcd
  have hbd : b < d := hbc.trans hcd
  have hbr_lt : b < r := hbd.trans hdr
  have hcr_lt : c < r := hcd.trans hdr
  have ⟨h0a_ne, had_ne, h0d_ne⟩ := ne_of_cross_pos (hA h0a had)
  have ⟨_, _, h0r_ne⟩ := ne_of_cross_pos (hA h0d hdr)
  have ⟨_, hab_ne, h0b_ne⟩ := ne_of_cross_pos (hA h0a hab)
  have ⟨hcd_ne, _, hcr_ne⟩ := ne_of_cross_pos (hA hcd hdr)
  have ⟨_, hbd_ne, _⟩ := ne_of_cross_pos (hA hab hbd)
  have ⟨hac_ne, _, _⟩ := ne_of_cross_pos (hA hac hcd)
  have ⟨_, hbr_ne, _⟩ := ne_of_cross_pos (hA h0b hbr_lt)
  have ⟨h0c_ne, _, _⟩ := ne_of_cross_pos (hA h0c_lt hcr_lt)
  -- Step 1: Angle sum of quadrilateral (A 0, A a, A d, A r) = 2π
  have htri_0ad := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (A d) h0a_ne.symm
  have htri_0dr := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (A r) h0d_ne.symm
  have hquad_0 : ∠ (A a) (A 0) (A r) = ∠ (A a) (A 0) (A d) + ∠ (A d) (A 0) (A r) :=
    eangle_add_of_cross_pos (hA h0a had) (hA h0d hdr) (hA h0a (had.trans hdr))
  have hquad_d : ∠ (A r) (A d) (A a) = ∠ (A r) (A d) (A 0) + ∠ (A 0) (A d) (A a) :=
    eangle_add_of_cross_pos (ccw_rot1 hA h0d hdr) (ccw_rot2 hA h0a had) (ccw_rot1 hA had hdr)
  -- Step 2: Angle decompositions at A 0, A r, A a, A d
  have hat_0 : ∠ (A a) (A 0) (A r) = ∠ (A a) (A 0) (A b) + ∠ (A b) (A 0) (A r) :=
    eangle_add_of_cross_pos (hA h0a hab) (hA h0b hbr_lt) (hA h0a (had.trans hdr))
  have hat_r : ∠ (A 0) (A r) (A d) = ∠ (A 0) (A r) (A c) + ∠ (A c) (A r) (A d) :=
    eangle_add_of_cross_pos (ccw_rot2 hA h0c_lt hcr_lt) (ccw_rot2 hA hcd hdr)
      (ccw_rot2 hA h0d hdr)
  have hat_a : ∠ (A b) (A a) (A 0) = ∠ (A b) (A a) (A d) + ∠ (A d) (A a) (A 0) :=
    eangle_add_of_cross_pos (hA hab hbd) (ccw_rot1 hA h0a had) (ccw_rot1 hA h0a hab)
  have hat_d : ∠ (A r) (A d) (A c) = ∠ (A r) (A d) (A a) + ∠ (A a) (A d) (A c) :=
    eangle_add_of_cross_pos (ccw_rot1 hA had hdr) (ccw_rot2 hA hac hcd) (ccw_rot1 hA hcd hdr)
  -- Step 3: Triangle angle sums for △(A 0)(A a)(A b) and △(A c)(A d)(A r)
  have htri_0ab := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (A b) h0a_ne.symm
  have htri_cdr := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (A r) hcd_ne.symm
  -- Exact hexagon angle identity
  have hident :
      ∠ (A b) (A 0) (A r) + ∠ (A 0) (A r) (A c) =
        ∠ (A b) (A a) (A d) + ∠ (A c) (A d) (A a) +
          ∠ (A 0) (A b) (A a) + ∠ (A d) (A c) (A r) := by
    rw [EuclideanGeometry.angle_comm (A d) (A 0) (A a)] at htri_0ad
    rw [EuclideanGeometry.angle_comm (A r) (A 0) (A d),
      EuclideanGeometry.angle_comm (A 0) (A d) (A r),
      EuclideanGeometry.angle_comm (A d) (A r) (A 0)] at htri_0dr
    rw [EuclideanGeometry.angle_comm (A b) (A 0) (A a),
      EuclideanGeometry.angle_comm (A 0) (A a) (A b),
      EuclideanGeometry.angle_comm (A a) (A b) (A 0)] at htri_0ab
    rw [EuclideanGeometry.angle_comm (A c) (A d) (A r),
      EuclideanGeometry.angle_comm (A d) (A r) (A c),
      EuclideanGeometry.angle_comm (A r) (A c) (A d)] at htri_cdr
    rw [EuclideanGeometry.angle_comm (A a) (A d) (A c)] at hat_d
    rw [EuclideanGeometry.angle_comm (A d) (A a) (A 0)] at hat_a
    rw [EuclideanGeometry.angle_comm (A 0) (A d) (A a)] at hquad_d
    linarith
  -- Step 4: Ray-order decompositions at A b and A c
  have hat_b1 : ∠ (A d) (A b) (A a) = ∠ (A d) (A b) (A r) + ∠ (A r) (A b) (A a) :=
    eangle_add_of_cross_pos (hA hbd hdr) (ccw_rot1 hA hab hbr_lt) (ccw_rot1 hA hab hbd)
  have hat_b2 : ∠ (A r) (A b) (A a) = ∠ (A r) (A b) (A 0) + ∠ (A 0) (A b) (A a) :=
    eangle_add_of_cross_pos (ccw_rot1 hA h0b hbr_lt) (ccw_rot2 hA h0a hab)
      (ccw_rot1 hA hab hbr_lt)
  have hpos_b : 0 < ∠ (A d) (A b) (A r) := eangle_pos_of_cross_pos (hA hbd hdr)
  have hpos_0ba : 0 < ∠ (A 0) (A b) (A a) := eangle_pos_of_cross_pos (ccw_rot2 hA h0a hab)
  have hat_c1 : ∠ (A d) (A c) (A a) = ∠ (A d) (A c) (A r) + ∠ (A r) (A c) (A a) :=
    eangle_add_of_cross_pos (hA hcd hdr) (ccw_rot1 hA hac hcr_lt) (ccw_rot1 hA hac hcd)
  have hat_c2 : ∠ (A r) (A c) (A a) = ∠ (A r) (A c) (A 0) + ∠ (A 0) (A c) (A a) :=
    eangle_add_of_cross_pos (ccw_rot1 hA h0c_lt hcr_lt) (ccw_rot2 hA h0a hac)
      (ccw_rot1 hA hac hcr_lt)
  have hpos_c : 0 < ∠ (A 0) (A c) (A a) := eangle_pos_of_cross_pos (ccw_rot2 hA h0a hac)
  have hpos_dcr : 0 < ∠ (A d) (A c) (A r) := eangle_pos_of_cross_pos (hA hcd hdr)
  -- Step 5: Side-angle comparisons in △AₐA_bA_d, △A₀A_bAᵣ, △AₐA_cA_d, △A₀A_cAᵣ
  have hcomp_abd : ∠ (A d) (A b) (A a) ≤ ∠ (A b) (A a) (A d) := by
    have h := angle_le_angle_of_dist_le (a := A a) (b := A d) (c := A b)
      had_ne hbd_ne.symm hab_ne (by simpa [dist_comm] using hle_bd)
    simpa [EuclideanGeometry.angle_comm] using h
  have hcomp_0br : ∠ (A b) (A 0) (A r) ≤ ∠ (A r) (A b) (A 0) := by
    have h := angle_le_angle_of_dist_le (a := A b) (b := A r) (c := A 0)
      hbr_ne h0r_ne.symm h0b_ne.symm (by simpa [dist_comm] using hbr)
    simpa [EuclideanGeometry.angle_comm] using h
  have hcomp_acd : ∠ (A d) (A c) (A a) ≤ ∠ (A c) (A d) (A a) := by
    have h := angle_le_angle_of_dist_le (a := A d) (b := A a) (c := A c)
      had_ne.symm hac_ne hcd_ne.symm (by simpa [dist_comm] using hle_ac)
    simpa [EuclideanGeometry.angle_comm] using h
  have hcomp_0cr : ∠ (A 0) (A r) (A c) ≤ ∠ (A r) (A c) (A 0) := by
    have h := angle_le_angle_of_dist_le (a := A c) (b := A 0) (c := A r)
      h0c_ne.symm h0r_ne hcr_ne (by simpa [dist_comm] using h0c)
    simpa [EuclideanGeometry.angle_comm] using h
  linarith

/--
Four-point chord merge lemma on one side of a diameter `A 0`–`A r`:
for `0 ≤ a < b < c < d ≤ r` with `¬(a = 0 ∧ d = r)`,
`min (dist (A a) (A c)) (dist (A b) (A d)) < dist (A a) (A d)`.

- **Intuition**: if `a = 0` (hence `d < r`), `quad_diag_ineq'` on `(A 0, A b, A d, A r)` rules out
  `dist (A 0) (A d) ≤ dist (A b) (A d)`; symmetrically if `d = r` (hence `0 < a`), `quad_diag_ineq'`
  on `(A 0, A a, A c, A r)` rules out `dist (A a) (A r) ≤ dist (A a) (A c)`; if `0 < a` and
  `d < r`, `chord_merge_four_interior` applies directly.
- **Necessity of hypotheses**:
  - Without `¬(a = 0 ∧ d = r)`, if `A 0 A c` and `A b A r` are both diameters of length `d₁`
    (as in a regular pentagon), equality `min = d₁ = dist (A 0) (A r)` occurs.
-/
lemma chord_merge_four {n : ℕ} [NeZero n] {A : Fin n → Plane} (hA : IsStrictCcwPolygon A)
    {r : Fin n} (hdiam : ∀ i j : Fin n, dist (A i) (A j) ≤ dist (A 0) (A r))
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) (hdr : d ≤ r)
    (hne : ¬(a = 0 ∧ d = r)) :
    min (dist (A a) (A c)) (dist (A b) (A d)) < dist (A a) (A d) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hdltr : d < r := lt_of_le_of_ne hdr (fun h ↦ hne ⟨rfl, h⟩)
    have hbd : b < d := hbc.trans hcd
    have hq := quad_diag_ineq' (hA hab hbd) (hA (hab.trans hbd) hdltr)
      (hA hbd hdltr) (hA hab (hbd.trans hdltr))
    have hbr : dist (A b) (A r) ≤ dist (A 0) (A r) := hdiam b r
    rw [dist_comm (A r) (A 0)] at hq
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · have h0a : (0 : Fin n) < a := lt_of_le_of_ne (Fin.zero_le a) (Ne.symm ha0)
    by_cases hdr_eq : d = r
    · subst hdr_eq
      have hac : a < c := hab.trans hbc
      have hq := quad_diag_ineq' (hA h0a hac) (hA (h0a.trans hac) hcd)
        (hA hac hcd) (hA h0a (hac.trans hcd))
      have h0c : dist (A 0) (A c) ≤ dist (A 0) (A d) := hdiam 0 c
      rw [dist_comm (A d) (A 0)] at hq
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have hdltr : d < r := lt_of_le_of_ne hdr hdr_eq
      exact chord_merge_four_interior hA h0a hab hbc hcd hdltr (hdiam 0 c) (hdiam b r)

end Erdos660AltmanProofs
