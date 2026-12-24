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

public import Mathlib.Data.Finset.Max
public import Erdos660AltmanProofs.ChordGeometry

/-!
# Altman's Theorem for Planar Convex Polygons

This module combines the strictly counter-clockwise ordering from `ConvexOrder` and the 3-point
and 4-point chord merge lemmas from `ChordGeometry` to prove Altman's theorem: every set `P` of
`n` points in convex position in `ℝ²` (affinely spanning `ℝ²`) determines at least `n / 2`
distinct pairwise distances.

Following Altman (1972, Theorems 2–3), we orient a diameter `A₀ Aᵣ` so that the arc
`A₀, A₁, ..., Aᵣ` has length `r ≥ ⌈n / 2⌉` (`n ≤ 2 * r`). Letting `m_k` denote the minimum length
of a chord of span `k` along this arc (`1 ≤ k ≤ r`), the chord merge lemmas yield a strictly
increasing chain `m₁ < m₂ < ... < m_{r-1} ≤ m_r = d₁`. If `r ≥ n / 2 + 1` or `m_{r-1} < d₁`,
this immediately produces `≥ n / 2` distinct distances; otherwise `n = 2r` is even and `A₀ A_{r-1}`
is another diameter whose larger arc has length `r + 1 = n / 2 + 1`, reducing to the first case.
-/

@[expose] public section

open scoped Finset

namespace Erdos660AltmanProofs

/-- Helper: cyclic index shift on `Fin n` is bijective, so rotating `p` preserves injectivity
and range. -/
private lemma rotate_inj_and_range {n : ℕ} {p : Fin n → Plane}
    (hinj : Function.Injective p) (s : Fin n) :
    let A : Fin n → Plane := fun i ↦ p ⟨(i.val + s.val) % n, Nat.mod_lt _ (Fin.pos s)⟩
    Function.Injective A ∧ Set.range A = Set.range p := by
  intro A
  have hn : 0 < n := Fin.pos s
  have hshift_inj : Function.Injective
      (fun i : Fin n ↦ (⟨(i.val + s.val) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
    intro i j hij
    have hval : (i.val + s.val) % n = (j.val + s.val) % n := congrArg Fin.val hij
    have hi := i.isLt
    have hj := j.isLt
    have hs := s.isLt
    apply Fin.ext
    by_cases h1 : i.val + s.val < n <;> by_cases h2 : j.val + s.val < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2] at hval
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
  refine ⟨hinj.comp hshift_inj, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    have hs := s.isLt
    refine ⟨⟨(j.val + n - s.val) % n, Nat.mod_lt _ hn⟩, ?_⟩
    show p ⟨((j.val + n - s.val) % n + s.val) % n, _⟩ = p j
    congr 1
    apply Fin.ext
    dsimp only
    by_cases hjs : s.val ≤ j.val
    · have h1 : (j.val + n - s.val) % n = j.val - s.val := by
        rw [show j.val + n - s.val = (j.val - s.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show j.val - s.val + s.val = j.val by omega, Nat.mod_eq_of_lt hj]
    · have h1 : (j.val + n - s.val) % n = j.val + n - s.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, show j.val + n - s.val + s.val = j.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]

/--
Every strictly CCW convex `n`-gon (`n ≥ 3`) admits a cyclic rotation `A` and an index `r` such
that `A 0`–`A r` is a diameter of the vertex set and `n ≤ 2 * r.val` (with `2 ≤ r.val`).

- **Intuition**: pick a pair `(p u, p v)` achieving the maximum pairwise distance among the `n`
  vertices; the longer of the two cyclic arcs between `u` and `v` has length `r ≥ ⌈n / 2⌉ ≥ 2`.
- **Necessity of hypotheses**:
  - Without `3 ≤ n`, when `n = 2` the maximum arc length is `1 < 2`, and when `n = 0` no vertex
    exists.
-/
lemma exists_diameter_ccw {n : ℕ} [NeZero n] {p : Fin n → Plane} (hn : 3 ≤ n)
    (hinj : Function.Injective p) (hp : IsStrictCcwPolygon p) :
    ∃ (A : Fin n → Plane) (r : Fin n),
      Function.Injective A ∧ Set.range A = Set.range p ∧ IsStrictCcwPolygon A ∧
      2 ≤ r.val ∧ n ≤ 2 * r.val ∧ ∀ i j : Fin n, dist (A i) (A j) ≤ dist (A 0) (A r) := by
  have huniv : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨u₀, v₀⟩, -, hmax₀⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n × Fin n))
    (fun pair : Fin n × Fin n ↦ dist (p pair.1) (p pair.2)) huniv
  have huv₀_ne : u₀ ≠ v₀ := by
    intro heq
    have h01 : (0 : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hpos : 0 < dist (p 0) (p ⟨1, by omega⟩) :=
      dist_pos.mpr (fun h ↦ h01 (hinj h))
    have hle := hmax₀ (0, ⟨1, by omega⟩) (Finset.mem_univ _)
    rw [heq, dist_self] at hle
    linarith
  obtain ⟨u, v, huv, hmax⟩ :
      ∃ u v : Fin n, u < v ∧ ∀ i j : Fin n, dist (p i) (p j) ≤ dist (p u) (p v) := by
    rcases lt_or_gt_of_ne huv₀_ne with hlt | hgt
    · exact ⟨u₀, v₀, hlt, fun i j ↦ hmax₀ (i, j) (Finset.mem_univ _)⟩
    · refine ⟨v₀, u₀, hgt, fun i j ↦ ?_⟩
      rw [dist_comm (p v₀) (p u₀)]
      exact hmax₀ (i, j) (Finset.mem_univ _)
  have hu_lt : u.val < n := u.isLt
  have hv_lt : v.val < n := v.isLt
  have huv_val : u.val < v.val := huv
  by_cases hbig : n ≤ 2 * (v.val - u.val)
  · let A : Fin n → Plane := fun i ↦ p ⟨(i.val + u.val) % n, Nat.mod_lt _ (Fin.pos u)⟩
    let r : Fin n := ⟨v.val - u.val, by omega⟩
    have ⟨hA_inj, hA_range⟩ := rotate_inj_and_range hinj u
    have hA_ccw : IsStrictCcwPolygon A := isStrictCcwPolygon_rotate hp u
    have hA0 : A 0 = p u := by
      show p ⟨(0 + u.val) % n, _⟩ = p u
      congr 1
      apply Fin.ext
      simp [Nat.mod_eq_of_lt hu_lt]
    have hAr : A r = p v := by
      show p ⟨(v.val - u.val + u.val) % n, _⟩ = p v
      congr 1
      apply Fin.ext
      have : v.val - u.val + u.val = v.val := by omega
      simp [this, Nat.mod_eq_of_lt hv_lt]
    refine ⟨A, r, hA_inj, hA_range, hA_ccw, by dsimp [r]; omega, by dsimp [r]; omega, ?_⟩
    intro i j
    rw [hA0, hAr]
    exact hmax _ _
  · let A : Fin n → Plane := fun i ↦ p ⟨(i.val + v.val) % n, Nat.mod_lt _ (Fin.pos v)⟩
    let r : Fin n := ⟨n - (v.val - u.val), by omega⟩
    have ⟨hA_inj, hA_range⟩ := rotate_inj_and_range hinj v
    have hA_ccw : IsStrictCcwPolygon A := isStrictCcwPolygon_rotate hp v
    have hA0 : A 0 = p v := by
      show p ⟨(0 + v.val) % n, _⟩ = p v
      congr 1
      apply Fin.ext
      simp [Nat.mod_eq_of_lt hv_lt]
    have hAr : A r = p u := by
      show p ⟨(n - (v.val - u.val) + v.val) % n, _⟩ = p u
      congr 1
      apply Fin.ext
      have : n - (v.val - u.val) + v.val = u.val + n := by omega
      simp [this, Nat.mod_eq_of_lt hu_lt]
    refine ⟨A, r, hA_inj, hA_range, hA_ccw, by dsimp [r]; omega, by dsimp [r]; omega, ?_⟩
    intro i j
    rw [hA0, hAr, dist_comm (p v) (p u)]
    exact hmax _ _

/--
Minimum length of a chord of span `k` along the diameter arc `A 0, A 1, ..., A r`
(valid for `1 ≤ k ≤ r.val`). Defined as the `Finset.inf'` over starting indices
`i ∈ Finset.range (r.val + 1 - k)`.
-/
noncomputable def minSpanDist {n : ℕ} (A : Fin n → Plane) (r : Fin n) (k : ℕ)
    (hk1 : 1 ≤ k) (hkr : k ≤ r.val) : ℝ :=
  (Finset.range (r.val + 1 - k)).inf'
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun i ↦ if h : i + k < n then dist (A ⟨i, by omega⟩) (A ⟨i + k, h⟩) else 0)

/--
For `1 ≤ k ≤ r.val`, `minSpanDist A r k` is attained by an actual pair of distinct vertices in `P`,
hence belongs to `P.offDiag.image (fun pair ↦ dist pair.1 pair.2)`.
-/
lemma minSpanDist_mem_distanceSet {n : ℕ} {P : Finset Plane} {A : Fin n → Plane}
    (hinj : Function.Injective A) (hrange : Set.range A = (P : Set Plane))
    {r : Fin n} {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r.val) :
    minSpanDist A r k hk1 hkr ∈
      P.offDiag.image (fun pair : Plane × Plane ↦ dist pair.1 pair.2) := by
  let s := Finset.range (r.val + 1 - k)
  let f : ℕ → ℝ := fun i ↦ if h : i + k < n then dist (A ⟨i, by omega⟩) (A ⟨i + k, h⟩) else 0
  have hs : s.Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s f hs
  have heq : minSpanDist A r k hk1 hkr = f i := by
    apply le_antisymm
    · exact Finset.inf'_le f hi
    · exact Finset.le_inf' hs f (fun j hj ↦ hmin j hj)
  have hi_lt : i < r.val + 1 - k := Finset.mem_range.mp hi
  have hr_lt : r.val < n := r.isLt
  have hik : i + k < n := by omega
  have hfi : f i = dist (A ⟨i, by omega⟩) (A ⟨i + k, hik⟩) := by
    simp only [f, hik, ↓reduceDIte]
  rw [heq, hfi]
  refine Finset.mem_image.mpr ⟨(A ⟨i, by omega⟩, A ⟨i + k, hik⟩), ?_, rfl⟩
  have hmem1 : A ⟨i, by omega⟩ ∈ P := by
    rw [← Finset.mem_coe, ← hrange]
    exact ⟨_, rfl⟩
  have hmem2 : A ⟨i + k, hik⟩ ∈ P := by
    rw [← Finset.mem_coe, ← hrange]
    exact ⟨_, rfl⟩
  have hne : A ⟨i, by omega⟩ ≠ A ⟨i + k, hik⟩ := by
    intro h
    have := congrArg Fin.val (hinj h)
    dsimp only at this
    omega
  exact Finset.mem_offDiag.mpr ⟨hmem1, hmem2, hne⟩

/--
One-step strict monotonicity of `minSpanDist`: for `1 ≤ k` and `k + 1 < r.val`,
`minSpanDist A r k < minSpanDist A r (k + 1)`.

- **Intuition**: every chord `A i A (i + k + 1)` of span `k + 1 < r` strictly exceeds
  `min (dist (A i) (A (i + k))) (dist (A (i + 1)) (A (i + k + 1))) ≥ minSpanDist A r k` by
  `chord_merge_three` (when `k = 1`) or `chord_merge_four` (when `k ≥ 2`).
- **Necessity of hypotheses**:
  - Without `k + 1 < r.val`, when `k + 1 = r.val` in a regular pentagon (`r = 3`),
    `minSpanDist A r 2 = d₁ = minSpanDist A r 3`.
-/
lemma minSpanDist_lt_succ {n : ℕ} [NeZero n] {A : Fin n → Plane}
    (hA : IsStrictCcwPolygon A)
    {r : Fin n} (hdiam : ∀ i j : Fin n, dist (A i) (A j) ≤ dist (A 0) (A r))
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 < r.val) :
    minSpanDist A r k hk1 (by omega) < minSpanDist A r (k + 1) (by omega) (by omega) := by
  unfold minSpanDist
  rw [Finset.lt_inf'_iff]
  intro i hi
  have hi_lt : i < r.val + 1 - (k + 1) := Finset.mem_range.mp hi
  have hr_lt : r.val < n := r.isLt
  have hik1 : i + (k + 1) < n := by omega
  simp only [hik1, ↓reduceDIte]
  have hle_left :
      (Finset.range (r.val + 1 - k)).inf'
        (Finset.nonempty_range_iff.mpr (by omega))
        (fun j ↦ if h : j + k < n then dist (A ⟨j, by omega⟩) (A ⟨j + k, h⟩) else 0) ≤
      dist (A ⟨i, by omega⟩) (A ⟨i + k, by omega⟩) := by
    have hmem : i ∈ Finset.range (r.val + 1 - k) := Finset.mem_range.mpr (by omega)
    have h := Finset.inf'_le
      (fun j ↦ if h : j + k < n then dist (A ⟨j, by omega⟩) (A ⟨j + k, h⟩) else 0) hmem
    simp only [show i + k < n by omega, ↓reduceDIte] at h
    exact h
  have hle_right :
      (Finset.range (r.val + 1 - k)).inf'
        (Finset.nonempty_range_iff.mpr (by omega))
        (fun j ↦ if h : j + k < n then dist (A ⟨j, by omega⟩) (A ⟨j + k, h⟩) else 0) ≤
      dist (A ⟨i + 1, by omega⟩) (A ⟨i + (k + 1), hik1⟩) := by
    have hmem : i + 1 ∈ Finset.range (r.val + 1 - k) := Finset.mem_range.mpr (by omega)
    have h := Finset.inf'_le
      (fun j ↦ if h : j + k < n then dist (A ⟨j, by omega⟩) (A ⟨j + k, h⟩) else 0) hmem
    have hadd : i + 1 + k = i + (k + 1) := by omega
    have hidx : (⟨i + 1 + k, by omega⟩ : Fin n) = ⟨i + (k + 1), hik1⟩ := Fin.ext hadd
    simp only [show i + 1 + k < n by omega, ↓reduceDIte, hidx] at h
    exact h
  have hmin_le :
      (Finset.range (r.val + 1 - k)).inf'
        (Finset.nonempty_range_iff.mpr (by omega))
        (fun j ↦ if h : j + k < n then dist (A ⟨j, by omega⟩) (A ⟨j + k, h⟩) else 0) ≤
      min (dist (A ⟨i, by omega⟩) (A ⟨i + k, by omega⟩))
        (dist (A ⟨i + 1, by omega⟩) (A ⟨i + (k + 1), hik1⟩)) :=
    le_min hle_left hle_right
  refine lt_of_le_of_lt hmin_le ?_
  let fa : Fin n := ⟨i, by omega⟩
  let fb : Fin n := ⟨i + 1, by omega⟩
  let fc : Fin n := ⟨i + k, by omega⟩
  let fd : Fin n := ⟨i + (k + 1), hik1⟩
  have hne : ¬(fa = 0 ∧ fd = r) := by
    rintro ⟨h1, h2⟩
    have hv1 : i = 0 := by simpa [fa] using congrArg Fin.val h1
    have hv2 : i + (k + 1) = r.val := by simpa [fd] using congrArg Fin.val h2
    omega
  change min (dist (A fa) (A fc)) (dist (A fb) (A fd)) < dist (A fa) (A fd)
  by_cases hk_eq : k = 1
  · have hbc : fb = fc := Fin.ext (by dsimp [fb, fc]; omega)
    rw [← hbc]
    exact chord_merge_three hA hdiam (a := fa) (b := fb) (d := fd)
      (by simp [Fin.lt_def, fa, fb]) (by simp [Fin.lt_def, fb, fd]; omega)
      (by simp [Fin.le_def, fd]; omega) hne
  · exact chord_merge_four hA hdiam (a := fa) (b := fb) (c := fc) (d := fd)
      (by simp [Fin.lt_def, fa, fb]) (by simp [Fin.lt_def, fb, fc]; omega)
      (by simp [Fin.lt_def, fc, fd]) (by simp [Fin.le_def, fd]; omega) hne

/-- Multi-step strict monotonicity of `minSpanDist` for `1 ≤ k₁ < k₂ < r.val`. -/
private lemma minSpanDist_lt_of_lt {n : ℕ} [NeZero n] {A : Fin n → Plane}
    (hA : IsStrictCcwPolygon A)
    {r : Fin n} (hdiam : ∀ i j : Fin n, dist (A i) (A j) ≤ dist (A 0) (A r))
    {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hlt : k₁ < k₂) (hk2r : k₂ < r.val) :
    minSpanDist A r k₁ hk1 (by omega) < minSpanDist A r k₂ (by omega) (by omega) := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k₁ = m
    · subst hkm
      exact minSpanDist_lt_succ hA hdiam hk1 hk2r
    · exact lt_trans (ih (by omega) (by omega))
        (minSpanDist_lt_succ hA hdiam (by omega) hk2r)

/--
If a strictly CCW convex `n`-gon `P` has a diameter `A 0`–`A r` with `n / 2 + 1 ≤ r.val`, then
`P` determines at least `n / 2` distinct distances.

- **Intuition**: the `r.val - 1 ≥ n / 2` values `minSpanDist A r 1 < ... < minSpanDist A r (r - 1)`
  are pairwise distinct elements of the distance set of `P`.
- **Necessity of hypotheses**:
  - Without `n / 2 + 1 ≤ r.val`, the strict chain `m₁ < ... < m_{r-1}` only has `r - 1` terms.
-/
lemma card_distances_ge_of_large_arc {n : ℕ} [NeZero n] {P : Finset Plane}
    {A : Fin n → Plane}
    (hinj : Function.Injective A) (hrange : Set.range A = (P : Set Plane))
    (hA : IsStrictCcwPolygon A)
    {r : Fin n} (hr : n / 2 + 1 ≤ r.val)
    (hdiam : ∀ i j : Fin n, dist (A i) (A j) ≤ dist (A 0) (A r)) :
    n / 2 ≤ #(P.offDiag.image (fun pair : Plane × Plane ↦ dist pair.1 pair.2)) := by
  let g : Fin (n / 2) → ℝ := fun j ↦ minSpanDist A r (j.val + 1) (by omega) (by omega)
  have hg_mono : StrictMono g := by
    intro j₁ j₂ hj
    exact minSpanDist_lt_of_lt hA hdiam (by omega) (by exact Nat.add_lt_add_right hj 1) (by omega)
  have hsub : (Finset.univ : Finset (Fin (n / 2))).image g ⊆
      P.offDiag.image (fun pair : Plane × Plane ↦ dist pair.1 pair.2) := by
    intro d hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
    exact minSpanDist_mem_distanceSet hinj hrange (by omega) (by omega)
  calc
    n / 2 = #(Finset.univ : Finset (Fin (n / 2))) := by simp
    _ = #((Finset.univ : Finset (Fin (n / 2))).image g) :=
      (Finset.card_image_of_injective _ hg_mono.injective).symm
    _ ≤ #(P.offDiag.image (fun pair : Plane × Plane ↦ dist pair.1 pair.2)) :=
      Finset.card_le_card hsub

/--
Altman's Theorem (planar case): any set `P` of `n` convex-independent points affinely spanning `ℝ²`
determines at least `n / 2` distinct pairwise distances.

- **Intuition**: obtain a strictly CCW convex ordering via `exists_strictCcwPolygon`, rotate a
  diameter to `A 0`–`A r` with `n ≤ 2 * r.val`. If `r.val ≥ n / 2 + 1`, apply
  `card_distances_ge_of_large_arc`. Otherwise `n = 2 * r.val` is even: either
  `minSpanDist A r (r - 1) < dist (A 0) (A r)` (yielding `r = n / 2` distinct distances including
  the diameter), or `dist (A 0) (A (r - 1)) = dist (A 0) (A r)` (so rotating to the diameter
  `A 0`–`A (r - 1)` produces a larger arc of length `r + 1 = n / 2 + 1`).
- **Necessity of hypotheses**:
  - Without `ConvexIndependent`, general non-convex planar point sets (such as a `k × k` integer
    lattice) determine only `O(n / √(log n))` distinct distances, violating the `n / 2` bound for
    large `n`.
-/
theorem altman_planar_bound (n : ℕ) (P : Finset Plane)
    (hcard : P.card = n) (hconv : ConvexIndependent ℝ ((↑) : ↥(P : Set Plane) → Plane))
    (haff : affineSpan ℝ (P : Set Plane) = ⊤) :
    n / 2 ≤ #(P.offDiag.image (fun pair : Plane × Plane ↦ dist pair.1 pair.2)) := by
  have h3 : 3 ≤ n := hcard ▸ card_ge_three_of_affineSpan_eq_top haff
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hp_inj, hp_range, hp_ccw⟩ := exists_strictCcwPolygon hcard h3 hconv
  obtain ⟨A, r, hA_inj, hA_range, hA_ccw, hr2, h2r, hdiam⟩ :=
    exists_diameter_ccw h3 hp_inj hp_ccw
  have hA_P : Set.range A = (P : Set Plane) := hA_range.trans hp_range
  by_cases hr_big : n / 2 + 1 ≤ r.val
  · exact card_distances_ge_of_large_arc hA_inj hA_P hA_ccw hr_big hdiam
  · have hr_eq : r.val = n / 2 := by omega
    have hn_even : n = 2 * r.val := by omega
    let m : ℝ := minSpanDist A r (r.val - 1) (by omega) (by omega)
    by_cases hmlt : m < dist (A 0) (A r)
    · let g : Fin (n / 2) → ℝ := fun j ↦
        if h : j.val + 1 < r.val then
          minSpanDist A r (j.val + 1) (by omega) (by omega)
        else
          dist (A 0) (A r)
      have hg_mono : StrictMono g := by
        intro j₁ j₂ hj
        have hj₁_lt : j₁.val + 1 < r.val := by omega
        dsimp only [g]
        simp only [hj₁_lt, ↓reduceDIte]
        split_ifs with hj₂_lt
        · exact minSpanDist_lt_of_lt hA_ccw hdiam (by omega)
            (Nat.add_lt_add_right hj 1) hj₂_lt
        · by_cases heq : j₁.val + 1 = r.val - 1
          · simpa only [m, heq] using hmlt
          · exact lt_trans
              (minSpanDist_lt_of_lt hA_ccw hdiam (by omega) (by omega) (by omega)) hmlt
      have hsub : (Finset.univ : Finset (Fin (n / 2))).image g ⊆
          P.offDiag.image (fun pair : Plane × Plane ↦ dist pair.1 pair.2) := by
        intro d hd
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
        dsimp only [g]
        split_ifs with hj_lt
        · exact minSpanDist_mem_distanceSet hA_inj hA_P (by omega) (by omega)
        · refine Finset.mem_image.mpr ⟨(A 0, A r), ?_, rfl⟩
          have h0P : A 0 ∈ P := by rw [← Finset.mem_coe, ← hA_P]; exact ⟨0, rfl⟩
          have hrP : A r ∈ P := by rw [← Finset.mem_coe, ← hA_P]; exact ⟨r, rfl⟩
          have hne0r : A 0 ≠ A r := by
            intro h
            have := congrArg Fin.val (hA_inj h)
            simp at this
            omega
          exact Finset.mem_offDiag.mpr ⟨h0P, hrP, hne0r⟩
      calc
        n / 2 = #(Finset.univ : Finset (Fin (n / 2))) := by simp
        _ = #((Finset.univ : Finset (Fin (n / 2))).image g) :=
          (Finset.card_image_of_injective _ hg_mono.injective).symm
        _ ≤ #(P.offDiag.image (fun pair : Plane × Plane ↦ dist pair.1 pair.2)) :=
          Finset.card_le_card hsub
    · push Not at hmlt
      have h0_mem : 0 ∈ Finset.range (r.val + 1 - (r.val - 1)) :=
        Finset.mem_range.mpr (by omega)
      have hm_le_0 : m ≤ dist (A 0) (A ⟨r.val - 1, by omega⟩) := by
        have h := Finset.inf'_le
          (fun j ↦ if h : j + (r.val - 1) < n then
            dist (A ⟨j, by omega⟩) (A ⟨j + (r.val - 1), h⟩) else 0) h0_mem
        simp only [zero_add, show r.val - 1 < n by omega, ↓reduceDIte] at h
        exact h
      have hdiam_eq : dist (A 0) (A ⟨r.val - 1, by omega⟩) = dist (A 0) (A r) :=
        le_antisymm (hdiam 0 ⟨r.val - 1, by omega⟩) (hmlt.trans hm_le_0)
      let s : Fin n := ⟨r.val - 1, by omega⟩
      let A' : Fin n → Plane := fun i ↦ A ⟨(i.val + s.val) % n, Nat.mod_lt _ (Fin.pos s)⟩
      let r' : Fin n := ⟨r.val + 1, by omega⟩
      have ⟨hA'_inj, hA'_range⟩ := rotate_inj_and_range hA_inj s
      have hA'_P : Set.range A' = (P : Set Plane) := hA'_range.trans hA_P
      have hA'_ccw : IsStrictCcwPolygon A' := isStrictCcwPolygon_rotate hA_ccw s
      have hA'0 : A' 0 = A s := by
        show A ⟨(0 + s.val) % n, _⟩ = A s
        congr 1
        apply Fin.ext
        simp [Nat.mod_eq_of_lt s.isLt]
      have hA'r' : A' r' = A 0 := by
        show A ⟨(r'.val + s.val) % n, _⟩ = A 0
        congr 1
        apply Fin.ext
        have : r'.val + s.val = n := by dsimp [r', s]; omega
        simp [this]
      have hdiam' : ∀ i j : Fin n, dist (A' i) (A' j) ≤ dist (A' 0) (A' r') := by
        intro i j
        rw [hA'0, hA'r', dist_comm (A s) (A 0)]
        change dist (A' i) (A' j) ≤ dist (A 0) (A ⟨r.val - 1, by omega⟩)
        rw [hdiam_eq]
        exact hdiam _ _
      exact card_distances_ge_of_large_arc hA'_inj hA'_P hA'_ccw
        (by dsimp [r']; omega) hdiam'

end Erdos660AltmanProofs
