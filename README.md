# Pythagoras' Theorem, Proved in Lean 4

A complete, compiling Lean 4 proof of Pythagoras' theorem, written so that a
reader who knows high school geometry but has never seen Lean can follow every
step. There is no `sorry`, no extra axiom, and no shortcut that just renames a
ready made Mathlib theorem. The proof is built by hand from the basic rules of
inner products.

## The theorem, in plain English

Take two arrows (vectors) `u` and `v` that meet at a right angle. Put them
head to tail. The arrow `u + v` is the diagonal of the rectangle they span.
Pythagoras' theorem says the square of the diagonal's length equals the sum
of the squares of the two sides' lengths:

```
‖u + v‖^2 = ‖u‖^2 + ‖v‖^2        (when u and v are perpendicular)
```

The same fact, restated for points in the plane, is the version you met in
school. If a triangle has its right angle at point `a`, and the other two
corners are `b` and `c`, then the hypotenuse squared equals the sum of the
legs squared:

```
dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2
```

Both statements are proved in `Pythagoras.lean`. The second one is proved by
reducing it to the first one, not by repeating the same work.

## How to check it

You need [elan](https://github.com/leanprover/elan), the Lean version
manager, which installs the Lean toolchain for you.

```sh
lake exe cache get   # download precompiled Mathlib, so you do not build it yourself
lake build           # compile the proof
```

The project pins Lean `v4.36.0` (see `lean-toolchain`) and Mathlib
`v4.36.0` (see `lakefile.toml` and `lake-manifest.json`). To confirm the proof
uses no hidden assumption, run:

```sh
lake env lean Pythagoras.lean
```

and look at the `#print axioms` output at the end of the file. Both theorems
depend only on Lean's three standard axioms: `propext`,
`Classical.choice`, and `Quot.sound`.

## Files

- `Pythagoras.lean` - the proof, with comments on every step.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` - the project setup.
- `README.md` - this file: a step by step walkthrough, a Lean primer, and
  what Lean is used for beyond this theorem.

---

# Part 1. A step by step walkthrough of the proof

This part is for a reader who knows high school geometry and no Lean. We go
through the code in the order it appears, and each Lean line is matched with
the ordinary maths idea behind it.

## The vector theorem

```lean
theorem pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
```

Read this as a contract. `E` is any space where the ideas of length and
angle make sense (a real inner product space, such as the ordinary plane).
`u` and `v` are two vectors in that space. The hypothesis `h` says the inner
product `⟪u, v⟫` is zero. The inner product is a number that measures how
much two vectors point in the same direction, so `⟪u, v⟫ = 0` is the precise
way to say "u and v are perpendicular". The conclusion is the squared length
of `u + v` equals the sum of the squared lengths. The `by` at the end means
"here is the proof", written as a sequence of tactics.

### Step 1. Turn squared lengths into inner products

```lean
  rw [← real_inner_self_eq_norm_sq (u + v),
    ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v]
```

A basic fact links length and inner product: the inner product of a vector
with itself equals its squared length, `⟪x, x⟫ = ‖x‖^2`. The tactic `rw`
rewrites the goal using that fact, backwards (that is what the arrow `←`
means), so every `‖·‖^2` in the goal becomes an inner product with itself.
After this step the goal reads:

```
⟪u + v, u + v⟫ = ⟪u, u⟫ + ⟪v, v⟫
```

This is the key move of the whole proof. Lengths are hard to expand, but
inner products can be multiplied out like ordinary algebra.

### Step 2. Multiply out the inner product

```lean
  rw [inner_add_left, inner_add_right, inner_add_right]
```

The inner product is linear in each slot, just like multiplication
distributes over addition. `⟪u + v, u + v⟫` expands into four terms:

```
⟪u, u⟫ + ⟪u, v⟫ + ⟪v, u⟫ + ⟪v, v⟫
```

This is the same pattern as `(a + b)(a + b) = a^2 + ab + ba + b^2` in school
algebra. The two middle terms are the cross terms. In ordinary algebra with
numbers, `ab` and `ba` are the same thing. With vectors, `⟪u, v⟫` and
`⟪v, u⟫` are also equal, because the real inner product is symmetric, but
Lean does not know that yet, so the next step handles it.

### Step 3. Kill the cross terms with perpendicularity

```lean
  rw [real_inner_comm v u, h]
```

First, `real_inner_comm` says `⟪v, u⟫ = ⟪u, v⟫`, so the second cross term is
rewritten to match the first. Then `h` says `⟪u, v⟫ = 0`, so both cross
terms become zero. The goal is now:

```
⟪u, u⟫ + 0 + (0 + ⟪v, v⟫) = ⟪u, u⟫ + ⟪v, v⟫
```

This is the moment where the right angle does its work. If the vectors were
not perpendicular, the cross terms would survive, and the statement would be
false. Perpendicularity is exactly the condition that makes the cross terms
vanish.

### Step 4. Finish with ordinary algebra

```lean
  ring
```

The `ring` tactic closes goals that are true by the ordinary rules of
addition and multiplication. Adding zero changes nothing, so the left side
simplifies to `⟪u, u⟫ + ⟪v, v⟫`, which is the right side. The proof is done.
Notice what happened: a geometry fact was reduced to algebra (expand a
product, cancel the middle terms), and the algebra was checked by machine.

## The right triangle theorem

```lean
theorem pythagoras_right_triangle
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪b - a, c - a⟫_ℝ = 0) :
    dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2 := by
```

Here `a`, `b`, `c` are points in the Euclidean plane. `EuclideanSpace ℝ (Fin 2)`
is Lean's name for the plane: pairs of real coordinates. The hypothesis says
the vector from `a` to `b` and the vector from `a` to `c` are perpendicular,
which is the statement "the angle at `a` is a right angle". The conclusion
uses `dist`, the distance between two points.

The proof reuses the vector theorem instead of starting over:

1. `hneg` notes that flipping the direction of one leg keeps it
   perpendicular: `⟪b - a, -(c - a)⟫ = 0`.
2. `h1` applies the vector theorem to the legs `b - a` and `-(c - a)`.
3. `norm_neg` removes the minus sign from a length, because a vector and its
   opposite have the same length.
4. `hbc` is the vector identity `b - c = (b - a) + (-(c - a))`. Draw the
   triangle and check it: go from `c` to `a`, then from `a` to `b`, and you
   arrive at the same place as going directly from `c` to `b`.
5. The final rewrite turns every distance into the norm of a difference
   (using `dist_eq_norm`), substitutes the identity, and the goal becomes
   exactly `h1`.

A concrete example helps. Take `a = (0, 0)`, `b = (3, 0)`, `c = (0, 4)`.
The legs have lengths 3 and 4, the hypotenuse has length 5, and indeed
`3^2 + 4^2 = 9 + 16 = 25 = 5^2`. The theorem says this is not a coincidence
of the numbers 3, 4, 5. It holds for every right triangle, because it holds
for every pair of perpendicular vectors.

## What the proof does not do

It does not call a ready made "Pythagoras theorem" from Mathlib and stop
there. Every step above is a real step: expanding, commuting, cancelling,
and simplifying. Mathlib supplies only the basic building blocks, such as
"the inner product distributes over addition" and "the inner product of a
vector with itself is its squared length". The assembly is the proof.

---

# Part 2. A Lean primer

## What is a proof assistant?

A proof assistant is a program that checks mathematical proofs the way a
compiler checks code. You write a statement and a proof in a formal language.
The program either accepts the proof, which means every step follows from
the rules, or it points at the exact step that fails. It never gets tired,
never waves its hands, and never accepts "it is obvious" as an argument.

Lean 4 is one such assistant. It is both a programming language and a
proving language, developed at Amazon, the Lean FRO, and in the open. When
a proof is accepted by Lean, you know it is correct with the same confidence
you have that a program compiles: the checker is small, strict, and
mechanical.

## Types and propositions

In Lean, every object has a type. The number `3` has type `ℕ` (natural
numbers) or `ℝ` (real numbers), depending on context. A vector in the plane
has type `EuclideanSpace ℝ (Fin 2)`. A proof is also an object with a type:
the type of a proof of a statement `P` is the proposition `P` itself. This
is the idea called "propositions as types". To prove `P` means to construct
an object whose type is `P`. There is no separate notion of "true" apart
from "has a proof".

So when you see `theorem pythagoras ... : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2`,
the part after the colon is a type, a proposition, and the proof that
follows is a program of that type. If the proof has a gap, the program does
not type check, and Lean rejects it.

## Tactics

A tactic is a command that transforms the current goal. Writing a proof in
Lean usually means writing a sequence of tactics inside a `by` block. The
tactics used in this project are:

- `rw [h]`: rewrite the goal using the equation `h`, replacing the left side
  of `h` with its right side (or the reverse, with `←`).
- `ring`: prove an identity that follows from the ring axioms, such as
  `x + 0 = x` or `(a + b)^2 = a^2 + 2ab + b^2`.
- `have h1 := ...`: record an intermediate fact and give it a name, so it
  can be used later.
- `exact h1`: finish the goal because it is exactly the fact `h1`.
- `abel`: prove an identity in an additive commutative group, such as
  rearranging a sum of vectors.

Tactics are the working tools of the proof. The list above is small, and
that is part of the point: a deep sounding theorem can rest on a handful of
mechanical moves.

## How the kernel checks a proof

Tactics are conveniences. Underneath them, every proof is a term in Lean's
core language, and the final authority is the kernel, a small program that
type checks that term. Tactics produce the term; the kernel verifies it.
You cannot fool the kernel with a tactic, because a tactic that claims
something false simply fails to produce a valid term.

This two layer design matters. Tactics can be complicated and even buggy,
but the kernel is tiny and heavily tested. Trust rests on the kernel, not on
the tactics. When `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`, it is telling you that the kernel
checked this proof using only those three standard axioms, which are the
axioms all of ordinary mathematics in Lean is built on.

## What is Mathlib?

Mathlib is the community library of formalised mathematics for Lean. It
contains definitions and theorems across algebra, analysis, topology, number
theory, and more, written by hundreds of contributors and checked by the
same kernel. In this project Mathlib provides the definition of inner
product spaces and the basic lemmas about them, such as linearity of the
inner product and its link to the norm. Without Mathlib, every one of those
facts would have to be built from scratch. With it, a proof like this one
can focus on the actual idea.

---

# Part 3. What Lean is used for, beyond this theorem

Pythagoras is a toy example. The same machinery scales to work that no
human checker could do by hand.

**Research mathematics.** Large results are now formalised in Lean, such as
the proof of Fermat's Last Theorem (an ongoing multi year project) and the
classification of finite simple groups in progress. Formalisation catches
errors that slip past peer review and turns a published proof into a
permanent, machine checked artefact.

**Software and hardware verification.** Programs and chip designs are
proved correct instead of merely tested. Lean is used to verify compilers,
operating system components, and cryptographic code, where a single bug can
cost far more than the effort of a proof.

**Cryptography.** Protocols and primitives are modelled and proved secure
against a stated attacker model. A proof removes whole classes of bug, such
as a missing check that testing might never trigger.

**AI for theorem proving.** Machine learning systems are trained on
formalised mathematics to suggest proof steps, complete routine arguments,
and search for proofs automatically. Lean's precise feedback, a proof step
either works or it does not, makes it a natural training ground for such
systems, and those systems in turn help mathematicians formalise faster.

**Teaching.** Because Lean gives instant, exact feedback on every step, it
is used in university courses to teach proof writing. A student learns what
a complete argument looks like by building one that a machine accepts, and
the machine points at the gap when the argument is incomplete.

---

*No em-dash is used anywhere in this repository, by design.*
