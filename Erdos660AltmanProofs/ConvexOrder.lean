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

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Convex Order Bridge for Planar Convex-Independent Point Sets

This module bridges the abstract Mathlib hypotheses
`ConvexIndependent ℝ ((↑) : ↥(P : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2))`
and `affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) = ⊤` to a strictly counter-clockwise
cyclic ordering `p : Fin n → Plane` (`∀ i < j < k, 0 < cross (p i) (p j) (p k)`).

To avoid trigonometric wraparound issues around `-π / π` and `Module.Oriented` instance diamonds,
we pivot at the lexicographically leftmost-bottommost vertex `p₀ ∈ P`, sort `P.erase p₀` by the
purely algebraic cross-product order `0 < cross p₀ x y` in the half-closed right half-plane, and
deduce strict convexity of every triple `(p i, p j, p k)` via Cramer's rule and `ConvexIndependent`.
-/

@[expose] public section

namespace Erdos660AltmanProofs

/-- Shorthand for the Euclidean plane `ℝ²` used across internal proof modules. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two-dimensional determinant (signed cross product) `u₀ v₁ - u₁ v₀`. -/
def cross2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Signed twice-area of the oriented triangle `(a, b, c)`: `cross2 (b - a) (c - a)`. -/
def cross (a b c : Plane) : ℝ :=
  cross2 (b - a) (c - a)

/-- `cross2 u u = 0`. -/
lemma cross2_self (u : Plane) : cross2 u u = 0 := by
  unfold cross2
  ring

/-- Antisymmetry of `cross2`. -/
lemma cross2_anticomm (u v : Plane) : cross2 u v = -cross2 v u := by
  unfold cross2
  ring

/-- Cyclic invariance of the signed triangle area: `cross a b c = cross b c a`. -/
lemma cross_cyclic (a b c : Plane) : cross a b c = cross b c a := by
  simp only [cross, cross2, PiLp.sub_apply]
  ring

/-- Swapping the last two arguments negates `cross`. -/
lemma cross_swap23 (a b c : Plane) : cross a c b = -cross a b c := by
  simp only [cross, cross2, PiLp.sub_apply]
  ring

/--
Decomposition of `cross a b c` from any reference point `o`:
`cross a b c = cross o a b + cross o b c + cross o c a`.

- **Intuition**: the signed area of `△abc` equals the sum of signed areas of `△oab`, `△obc`,
  and `△oca`.
- **Necessity of hypotheses**: unconditional algebraic identity in `ℝ²`.
-/
lemma cross_decomp_origin (o a b c : Plane) :
    cross a b c = cross o a b + cross o b c + cross o c a := by
  simp only [cross, cross2, PiLp.sub_apply]
  ring

/--
Two-dimensional Cramer identity: for any three vectors `u, v, w : Plane`,
`cross2 u w • v = cross2 v w • u + cross2 u v • w`.

- **Intuition**: expanding `v` in the basis `(u, w)` yields coefficients proportional to the
  signed areas `cross2 v w` and `cross2 u v`.
- **Necessity of hypotheses**: unconditional algebraic identity in `ℝ²`.
-/
lemma cramer_plane (u v w : Plane) :
    cross2 u w • v = cross2 v w • u + cross2 u v • w := by
  ext i
  fin_cases i
  · change cross2 u w * v 0 = cross2 v w * u 0 + cross2 u v * w 0
    unfold cross2
    ring
  · change cross2 u w * v 1 = cross2 v w * u 1 + cross2 u v * w 1
    unfold cross2
    ring

/--
A sequence `p : Fin n → Plane` forms a strictly counter-clockwise convex polygon if every
strictly increasing triple of indices `i < j < k` is positively oriented.
-/
def IsStrictCcwPolygon {n : ℕ} (p : Fin n → Plane) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < cross (p i) (p j) (p k)

/--
A finite point set whose affine span is all of `ℝ²` has at least `3` points.

- **Intuition**: sets of cardinality `≤ 2` are collinear (their `vectorSpan` has dimension `≤ 1`),
  whereas `affineSpan = ⊤` forces `finrank = 2`.
- **Necessity of hypotheses**:
  - Without `affineSpan ℝ (P : Set Plane) = ⊤`, `P = ∅`, `{a}`, or `{a, b}` are convex independent
    yet have cardinality `< 3`.
-/
lemma card_ge_three_of_affineSpan_eq_top {P : Finset Plane}
    (haff : affineSpan ℝ (P : Set Plane) = ⊤) : 3 ≤ P.card := by
  by_contra hlt
  have hcol : Collinear ℝ (P : Set Plane) := by
    have hcases : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty]
      exact collinear_empty ℝ Plane
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.coe_singleton]
      exact collinear_singleton ℝ a
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2
      rw [Finset.coe_pair]
      exact collinear_pair ℝ a b
  have hfr : Module.finrank ℝ (vectorSpan ℝ (P : Set Plane)) ≤ 1 :=
    collinear_iff_finrank_le_one.mp hcol
  have htop : vectorSpan ℝ (P : Set Plane) = ⊤ := by
    rw [← direction_affineSpan ℝ (P : Set Plane), haff, AffineSubspace.direction_top]
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr
  omega

/--
Helper: if `z ∈ P` is a convex combination of two other points `x, y ∈ P` distinct from `z`,
this contradicts `ConvexIndependent` on `P`.
-/
private lemma false_of_mem_segment_sdiff {P : Finset Plane}
    (hconv : ConvexIndependent ℝ ((↑) : ↥(P : Set Plane) → Plane))
    {x y z : Plane} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hzx : z ≠ x) (hzy : z ≠ y) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) (hcomb : u • x + v • y = z) : False := by
  have hz_mem : z ∈ convexHull ℝ ({x, y} : Set Plane) := by
    rw [convexHull_pair]
    exact ⟨u, v, hu, hv, huv, hcomb⟩
  have hsub : ({x, y} : Set Plane) ⊆ (P : Set Plane) \ {z} := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact ⟨hx, hzx.symm⟩
    · rw [Set.mem_singleton_iff.mp hw']
      exact ⟨hy, hzy.symm⟩
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hconv z hz
    (convexHull_mono hsub hz_mem)

/--
No three distinct points in a convex-independent subset of `ℝ²` are collinear, equivalently their
signed cross product is nonzero.

- **Intuition**: if three distinct points `a, b, c ∈ P` are collinear, then on the supporting line
  one of them lies strictly between the other two, hence in their closed segment (`convexHull` of
  the other two), contradicting `ConvexIndependent`.
- **Necessity of hypotheses**:
  - Without `ConvexIndependent`, three distinct collinear points `{(0,0), (1,0), (2,0)}` have
    `cross = 0`.
  - Without pairwise distinctness, `cross a a b = 0`.
-/
lemma cross_ne_zero_of_convexIndependent {P : Finset Plane}
    (hconv : ConvexIndependent ℝ ((↑) : ↥(P : Set Plane) → Plane))
    {a b c : Plane} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cross a b c ≠ 0 := by
  intro hcross
  have hcross' : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
    simpa only [cross, cross2, PiLp.sub_apply] using hcross
  have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0
      linarith [h.1]
    · change a 1 = b 1
      linarith [h.2]
  let t : ℝ :=
    if b 0 - a 0 ≠ 0 then (c 0 - a 0) / (b 0 - a 0) else (c 1 - a 1) / (b 1 - a 1)
  have hc_coord0 : c 0 - a 0 = t * (b 0 - a 0) := by
    dsimp only [t]
    split_ifs with h0
    · field_simp [h0]
    · push Not at h0
      have h1 : b 1 - a 1 ≠ 0 := hne.resolve_left (not_not.mpr h0)
      have hc0 : c 0 - a 0 = 0 := by
        have hmul : (b 1 - a 1) * (c 0 - a 0) = 0 := by
          rw [h0, zero_mul, zero_sub] at hcross'
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left h1
      rw [h0, hc0, mul_zero]
  have hc_coord1 : c 1 - a 1 = t * (b 1 - a 1) := by
    dsimp only [t]
    split_ifs with h0
    · field_simp [h0]
      linarith
    · push Not at h0
      have h1 : b 1 - a 1 ≠ 0 := hne.resolve_left (not_not.mpr h0)
      field_simp [h1]
  have ht0 : t ≠ 0 := by
    intro ht
    apply hac
    ext i
    fin_cases i
    · change a 0 = c 0
      rw [ht, zero_mul] at hc_coord0
      linarith
    · change a 1 = c 1
      rw [ht, zero_mul] at hc_coord1
      linarith
  have ht1 : t ≠ 1 := by
    intro ht
    apply hbc
    ext i
    fin_cases i
    · change b 0 = c 0
      rw [ht, one_mul] at hc_coord0
      linarith
    · change b 1 = c 1
      rw [ht, one_mul] at hc_coord1
      linarith
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have hden : 0 < 1 - t := by linarith
    refine false_of_mem_segment_sdiff hconv hc hb ha hac hab
      (u := 1 / (1 - t)) (v := -t / (1 - t)) (by positivity) (div_nonneg (by linarith) hden.le)
      ?_ ?_
    · field_simp [hden.ne']
      ring
    · ext i
      fin_cases i
      · change 1 / (1 - t) * c 0 + -t / (1 - t) * b 0 = a 0
        field_simp [hden.ne']
        linarith [hc_coord0]
      · change 1 / (1 - t) * c 1 + -t / (1 - t) * b 1 = a 1
        field_simp [hden.ne']
        linarith [hc_coord1]
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · refine false_of_mem_segment_sdiff hconv ha hb hc hac.symm hbc.symm
        (u := 1 - t) (v := t) (by linarith) ht_pos.le (by ring) ?_
      ext i
      fin_cases i
      · change (1 - t) * a 0 + t * b 0 = c 0
        linarith [hc_coord0]
      · change (1 - t) * a 1 + t * b 1 = c 1
        linarith [hc_coord1]
    · refine false_of_mem_segment_sdiff hconv ha hc hb hab.symm hbc
        (u := 1 - 1 / t) (v := 1 / t) ?_ (by positivity) (by ring) ?_
      · have : 1 / t ≤ 1 := by
          rw [div_le_one ht_pos]
          linarith
        linarith
      · ext i
        fin_cases i
        · change (1 - 1 / t) * a 0 + 1 / t * c 0 = b 0
          field_simp [ht_pos.ne']
          linarith [hc_coord0]
        · change (1 - 1 / t) * a 1 + 1 / t * c 1 = b 1
          field_simp [ht_pos.ne']
          linarith [hc_coord1]

/--
Existence of a lexicographically leftmost-bottommost point in a nonempty finite planar set.

- **Intuition**: minimize the first coordinate `p 0`, breaking ties by minimizing `p 1`.
- **Necessity of hypotheses**:
  - Without `P.Nonempty`, no element `p₀ ∈ P` exists.
-/
lemma exists_lex_min {P : Finset Plane} (hne : P.Nonempty) :
    ∃ p₀ ∈ P, ∀ q ∈ P, p₀ 0 < q 0 ∨ (p₀ 0 = q 0 ∧ p₀ 1 ≤ q 1) := by
  obtain ⟨p₀, hp₀, hmin⟩ :=
    Finset.exists_min_image P (fun p : Plane ↦ toLex (p 0, p 1)) hne
  refine ⟨p₀, hp₀, fun q hq ↦ ?_⟩
  exact Prod.Lex.toLex_le_toLex.mp (hmin q hq)

/--
Transitivity of the positive-cross-product order in the half-closed right half-plane
`{u : Plane | 0 < u 0 ∨ (u 0 = 0 ∧ 0 < u 1)}`.

- **Intuition**: vectors in the half-closed right half-plane have polar angles in `(-π/2, π/2]`,
  so `0 < cross2 u v` coincides with strictly increasing slope/polar angle, which is transitive.
- **Necessity of hypotheses**:
  - Without restricting to a half-plane, three vectors separated by `120°` form a cyclic triple
    `0 < cross2 u v`, `0 < cross2 v w`, `0 < cross2 w u` violating transitivity.
-/
lemma cross2_trans_right_halfplane {u v w : Plane}
    (hu : 0 < u 0 ∨ (u 0 = 0 ∧ 0 < u 1))
    (hv : 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1))
    (hw : 0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1))
    (huv : 0 < cross2 u v) (hvw : 0 < cross2 v w) :
    0 < cross2 u w := by
  unfold cross2 at huv hvw ⊢
  rcases hu with hu0 | ⟨hu0, hu1⟩ <;>
    rcases hv with hv0 | ⟨hv0, hv1⟩ <;>
    rcases hw with hw0 | ⟨hw0, hw1⟩
  · nlinarith
  · rw [hw0] at hvw ⊢
    nlinarith
  · rw [hv0] at huv hvw
    nlinarith
  · simp only [hv0, hw0] at huv hvw
    nlinarith
  · simp only [hu0] at huv ⊢
    nlinarith
  · simp only [hu0, hw0] at huv hvw
    nlinarith
  · rw [hu0, hv0] at huv
    nlinarith
  · rw [hu0, hv0] at huv
    nlinarith

/--
Every convex-independent finite subset `P ⊆ ℝ²` of cardinality `n ≥ 3` can be enumerated as a
strictly counter-clockwise convex `n`-gon `p : Fin n → Plane`.

- **Intuition**: fix the lexicographically minimal pivot `p₀ ∈ P`, sort `P.erase p₀` by the
  strict total order `0 < cross p₀ x y`, and place `p₀` at index `0`. For `0 < i < j < k`, if
  `cross (p i) (p j) (p k) ≤ 0`, Cramer's identity places `p j` in `convexHull {p 0, p i, p k}`,
  contradicting `ConvexIndependent`.
- **Necessity of hypotheses**:
  - Without `ConvexIndependent`, sorting around `p₀` can produce inward-bending triples with
    `cross (p i) (p j) (p k) ≤ 0` (e.g. a non-convex dart quadrilateral).
-/
theorem exists_strictCcwPolygon {n : ℕ} {P : Finset Plane}
    (hcard : P.card = n) (hn : 3 ≤ n)
    (hconv : ConvexIndependent ℝ ((↑) : ↥(P : Set Plane) → Plane)) :
    ∃ p : Fin n → Plane,
      Function.Injective p ∧ Set.range p = (P : Set Plane) ∧ IsStrictCcwPolygon p := by
  classical
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀, hmin⟩ := exists_lex_min hne
  let Q : Finset Plane := P.erase p₀
  have hQ_card : Q.card = n - 1 := by
    rw [Finset.card_erase_of_mem hp₀, hcard]
  have hQ_mem : ∀ x : {q : Plane // q ∈ Q}, x.val ∈ P ∧ x.val ≠ p₀ := fun x ↦ by
    have hx := Finset.mem_erase.mp x.prop
    exact ⟨hx.2, hx.1⟩
  have hQ_rhp : ∀ x : {q : Plane // q ∈ Q},
      0 < (x.val - p₀) 0 ∨ ((x.val - p₀) 0 = 0 ∧ 0 < (x.val - p₀) 1) := by
    intro x
    have ⟨hxP, hxne⟩ := hQ_mem x
    rcases hmin x.val hxP with hlt | ⟨heq, hle⟩
    · left
      change 0 < x.val 0 - p₀ 0
      linarith
    · right
      refine ⟨by change x.val 0 - p₀ 0 = 0; linarith, ?_⟩
      change 0 < x.val 1 - p₀ 1
      rcases lt_or_eq_of_le hle with hlt1 | heq1
      · linarith
      · exfalso
        apply hxne
        ext i
        fin_cases i
        · exact heq.symm
        · exact heq1.symm
  let r : {q : Plane // q ∈ Q} → {q : Plane // q ∈ Q} → Prop :=
    fun x y ↦ x = y ∨ 0 < cross p₀ x.val y.val
  have : IsTrans {q : Plane // q ∈ Q} r := ⟨by
    intro x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (cross2_trans_right_halfplane (hQ_rhp x) (hQ_rhp y) (hQ_rhp z) hxy hyz)⟩
  have : Std.Antisymm r := ⟨by
    intro x y hxy hyx
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exfalso
        have : cross p₀ y.val x.val = -cross p₀ x.val y.val := cross_swap23 p₀ x.val y.val
        linarith⟩
  have : Std.Total r := ⟨by
    intro x y
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    · have hne_val : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      have hcr := cross_ne_zero_of_convexIndependent hconv hp₀ (hQ_mem x).1 (hQ_mem y).1
        (hQ_mem x).2.symm hne_val (hQ_mem y).2.symm
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · right
        right
        rw [cross_swap23]
        linarith
      · exact Or.inl (Or.inr hpos)⟩
  let L : List {q : Plane // q ∈ Q} := Q.attach.sort r
  have hL_len : L.length = n - 1 := by
    rw [Finset.length_sort, Finset.card_attach, hQ_card]
  have hL_nodup : L.Nodup := Finset.sort_nodup Q.attach r
  have hL_pair : L.Pairwise r := Finset.pairwise_sort Q.attach r
  let p : Fin n → Plane := fun i ↦
    if h : i.val = 0 then p₀ else (L[i.val - 1]'(by omega)).val
  have hp_mem : ∀ i : Fin n, p i ∈ P := by
    intro i
    dsimp only [p]
    split_ifs with h0
    · exact hp₀
    · exact (hQ_mem (L[i.val - 1]'(by omega))).1
  have hp_inj : Function.Injective p := by
    intro i j hij
    dsimp only [p] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext (by omega)
    · exfalso
      exact (hQ_mem (L[j.val - 1]'(by omega))).2 hij.symm
    · exfalso
      exact (hQ_mem (L[i.val - 1]'(by omega))).2 hij
    · have hsub : L[i.val - 1]'(by omega) = L[j.val - 1]'(by omega) := Subtype.ext hij
      have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp hsub
      exact Fin.ext (by omega)
  have hp_range : Set.range p = (P : Set Plane) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact hp_mem i
    · intro hxP
      by_cases hxp0 : x = p₀
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [p, hxp0]
      · have hxQ : x ∈ Q := Finset.mem_erase.mpr ⟨hxp0, hxP⟩
        have hxL : (⟨x, hxQ⟩ : {q : Plane // q ∈ Q}) ∈ L :=
          (Finset.mem_sort r).mpr (Finset.mem_attach Q ⟨x, hxQ⟩)
        obtain ⟨m, hm, hLm⟩ := List.mem_iff_getElem.mp hxL
        refine ⟨⟨m + 1, by omega⟩, ?_⟩
        have : (m + 1 : ℕ) ≠ 0 := by omega
        simp only [p, this, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg Subtype.val hLm
  have horder : ∀ {a b : Fin n}, 0 < a.val → a < b → 0 < cross p₀ (p a) (p b) := by
    intro a b ha hab
    have hne_a : a.val ≠ 0 := by omega
    have hne_b : b.val ≠ 0 := by omega
    have hlt_idx : a.val - 1 < b.val - 1 := by omega
    have hr := List.pairwise_iff_getElem.mp hL_pair (a.val - 1) (b.val - 1)
      (by omega) (by omega) hlt_idx
    simp only [p, hne_a, hne_b, ↓reduceDIte]
    rcases hr with heq | hpos
    · exfalso
      have := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
      omega
    · exact hpos
  have hp_ccw : IsStrictCcwPolygon p := by
    intro i j k hij hjk
    by_cases hi0 : i.val = 0
    · have hpi : p i = p₀ := by simp [p, hi0]
      rw [hpi]
      exact horder (by omega) hjk
    · have hi_pos : 0 < i.val := by omega
      have hj_pos : 0 < j.val := by omega
      let d₁ : ℝ := cross p₀ (p i) (p j)
      let d₂ : ℝ := cross p₀ (p j) (p k)
      let d₃ : ℝ := cross p₀ (p i) (p k)
      have hd1 : 0 < d₁ := horder hi_pos hij
      have hd2 : 0 < d₂ := horder hj_pos hjk
      have hd3 : 0 < d₃ := horder hi_pos (hij.trans hjk)
      by_contra hle
      push Not at hle
      have hdecomp : cross (p i) (p j) (p k) = d₁ + d₂ - d₃ := by
        have h1 := cross_decomp_origin p₀ (p i) (p j) (p k)
        have h2 := cross_swap23 p₀ (p i) (p k)
        dsimp only [d₁, d₂, d₃]
        linarith
      have hsum_le : d₁ + d₂ ≤ d₃ := by linarith
      have hcram : d₃ • (p j - p₀) = d₂ • (p i - p₀) + d₁ • (p k - p₀) :=
        cramer_plane (p i - p₀) (p j - p₀) (p k - p₀)
      have hne_j0 : p j ≠ p₀ := by
        intro h
        have h0 : p ⟨0, by omega⟩ = p₀ := by simp [p]
        have := hp_inj (h.trans h0.symm)
        have : j.val = 0 := congrArg Fin.val this
        omega
      have hne_ji : p j ≠ p i := fun h ↦ hij.ne' (hp_inj h)
      have hne_jk : p j ≠ p k := fun h ↦ hjk.ne (hp_inj h)
      have hp0_sdiff : p₀ ∈ convexHull ℝ ((P : Set Plane) \ {p j}) :=
        subset_convexHull ℝ _ ⟨hp₀, hne_j0.symm⟩
      have hpi_sdiff : p i ∈ convexHull ℝ ((P : Set Plane) \ {p j}) :=
        subset_convexHull ℝ _ ⟨hp_mem i, hne_ji.symm⟩
      have hpk_sdiff : p k ∈ convexHull ℝ ((P : Set Plane) \ {p j}) :=
        subset_convexHull ℝ _ ⟨hp_mem k, hne_jk.symm⟩
      let m : Plane := (d₂ / (d₁ + d₂)) • p i + (d₁ / (d₁ + d₂)) • p k
      have hm_mem : m ∈ convexHull ℝ ((P : Set Plane) \ {p j}) := by
        refine (convex_convexHull ℝ _) hpi_sdiff hpk_sdiff ?_ ?_ ?_
        · positivity
        · positivity
        · field_simp [(add_pos hd1 hd2).ne']
          ring
      have hpj_eq : p j = ((d₁ + d₂) / d₃) • m + ((d₃ - d₁ - d₂) / d₃) • p₀ := by
        ext t
        have hc := congrArg (fun v : Plane ↦ v t) hcram
        simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at hc
        change p j t =
          (d₁ + d₂) / d₃ * (d₂ / (d₁ + d₂) * p i t + d₁ / (d₁ + d₂) * p k t) +
            (d₃ - d₁ - d₂) / d₃ * p₀ t
        have hd12 : d₁ + d₂ ≠ 0 := (add_pos hd1 hd2).ne'
        field_simp [hd3.ne', hd12]
        linarith
      have hpj_mem : p j ∈ convexHull ℝ ((P : Set Plane) \ {p j}) := by
        have hcomb_mem :
            ((d₁ + d₂) / d₃) • m + ((d₃ - d₁ - d₂) / d₃) • p₀ ∈
              convexHull ℝ ((P : Set Plane) \ {p j}) := by
          refine (convex_convexHull ℝ _) hm_mem hp0_sdiff ?_ ?_ ?_
          · positivity
          · exact div_nonneg (by linarith) hd3.le
          · field_simp [hd3.ne']
            ring
        rwa [← hpj_eq] at hcomb_mem
      exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp hconv (p j) (hp_mem j) hpj_mem
  exact ⟨p, hp_inj, hp_range, hp_ccw⟩

/--
Cyclic rotation preserves `IsStrictCcwPolygon`.

- **Intuition**: for any shift `s` and `i < j < k` in `Fin n`, the shifted indices
  `((i + s) % n, (j + s) % n, (k + s) % n)` form a cyclic permutation of a strictly increasing
  triple, and `cross` is cyclically invariant (`cross_cyclic`).
- **Necessity of hypotheses**:
  - Without `IsStrictCcwPolygon p`, a non-convex polygon remains non-convex after rotation.
-/
lemma isStrictCcwPolygon_rotate {n : ℕ} {p : Fin n → Plane} (hp : IsStrictCcwPolygon p)
    (s : Fin n) :
    IsStrictCcwPolygon (fun i : Fin n ↦ p ⟨(i.val + s.val) % n, Nat.mod_lt _ (Fin.pos s)⟩) := by
  intro i j k hij hjk
  have hi_lt : i.val < n := i.isLt
  have hj_lt : j.val < n := j.isLt
  have hk_lt : k.val < n := k.isLt
  have hs_lt : s.val < n := s.isLt
  have hijv : i.val < j.val := hij
  have hjkv : j.val < k.val := hjk
  let fi : Fin n := ⟨(i.val + s.val) % n, Nat.mod_lt _ (Fin.pos s)⟩
  let fj : Fin n := ⟨(j.val + s.val) % n, Nat.mod_lt _ (Fin.pos s)⟩
  let fk : Fin n := ⟨(k.val + s.val) % n, Nat.mod_lt _ (Fin.pos s)⟩
  change 0 < cross (p fi) (p fj) (p fk)
  by_cases hi : i.val + s.val < n
  · by_cases hj : j.val + s.val < n
    · by_cases hk : k.val + s.val < n
      · have h1 : fi < fj := by
          simp only [Fin.lt_def, fi, fj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
          omega
        have h2 : fj < fk := by
          simp only [Fin.lt_def, fj, fk, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]
          omega
        exact hp h1 h2
      · have h1 : fk < fi := by
          have hmod : (k.val + s.val) % n = k.val + s.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [Fin.lt_def, fi, fk, Nat.mod_eq_of_lt hi, hmod]
          omega
        have h2 : fi < fj := by
          simp only [Fin.lt_def, fi, fj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
          omega
        rw [cross_cyclic, cross_cyclic]
        exact hp h1 h2
    · have h1 : fj < fk := by
        have hmodj : (j.val + s.val) % n = j.val + s.val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmodk : (k.val + s.val) % n = k.val + s.val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [Fin.lt_def, fj, fk, hmodj, hmodk]
        omega
      have h2 : fk < fi := by
        have hmodk : (k.val + s.val) % n = k.val + s.val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [Fin.lt_def, fi, fk, Nat.mod_eq_of_lt hi, hmodk]
        omega
      rw [cross_cyclic]
      exact hp h1 h2
  · have h1 : fi < fj := by
      have hmodi : (i.val + s.val) % n = i.val + s.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmodj : (j.val + s.val) % n = j.val + s.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [Fin.lt_def, fi, fj, hmodi, hmodj]
      omega
    have h2 : fj < fk := by
      have hmodj : (j.val + s.val) % n = j.val + s.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmodk : (k.val + s.val) % n = k.val + s.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [Fin.lt_def, fj, fk, hmodj, hmodk]
      omega
    exact hp h1 h2

end Erdos660AltmanProofs
