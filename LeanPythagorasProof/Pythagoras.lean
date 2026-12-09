/-
Pythagoras' theorem in Lean 4, proved from scratch with Mathlib.

The main result is the vector form: if two vectors are orthogonal, then the
squared length of their sum is the sum of their squared lengths. A second
theorem restates this as the familiar plane right triangle statement, with
distances between points instead of norms of vectors.

No `sorry` is used anywhere, and no new axioms are introduced. The only
axioms the proof depends on are Lean's standard ones, which you can check
with `#print axioms`.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open InnerProductSpace

/-- Vector form of Pythagoras' theorem.

If `u` and `v` are orthogonal vectors in a real inner product space, then
the squared norm of `u + v` equals the sum of the squared norms of `u`
and `v`. The proof expands the inner product of `u + v` with itself,
uses orthogonality to kill the two cross terms, and reads the result back
as squared norms.
-/
theorem pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- Step 1: rewrite every squared norm as an inner product with itself.
  rw [← real_inner_self_eq_norm_sq (u + v),
    ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v]
  -- Step 2: expand the inner product of a sum, using linearity in each slot.
  rw [inner_add_left, inner_add_right, inner_add_right]
  -- Step 3: the cross term ⟪v, u⟫ equals ⟪u, v⟫ by symmetry, hence it is 0.
  rw [real_inner_comm u v, h]
  -- Step 4: what is left is ⟪u, u⟫ + ⟪v, v⟫, which is exactly the goal.
  ring

/-- Plane right triangle form of Pythagoras' theorem.

Points `a`, `b`, `c` live in the Euclidean plane. The right angle is at `a`,
which means the vectors from `a` to `b` and from `a` to `c` are orthogonal.
Then the squared distance from `b` to `c` (the hypotenuse) equals the sum
of the squared distances from `a` to `b` and from `a` to `c` (the legs).
-/
theorem pythagoras_right_triangle
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪b - a, c - a⟫_ℝ = 0) :
    dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2 := by
  -- The vector from `a` to `c`, negated, is still orthogonal to `b - a`.
  have hneg : ⟪b - a, -(c - a)⟫_ℝ = 0 := by
    rw [inner_neg_right, h, neg_zero]
  -- Apply the vector form to `b - a` and `-(c - a)`.
  have h1 := pythagoras (u := b - a) (v := -(c - a)) hneg
  rw [norm_neg] at h1
  -- Distances are norms of differences, and `b - c = (b - a) + (-(c - a))`.
  have hbc : b - c = (b - a) + (-(c - a)) := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hbc, norm_sub_rev a b, norm_sub_rev a c]
  exact h1

-- Axiom check: both theorems should depend only on Lean's standard axioms.
#print axioms pythagoras
#print axioms pythagoras_right_triangle
