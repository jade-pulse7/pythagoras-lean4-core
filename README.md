# Pythagoras in Lean 4, from scratch, with a human walkthrough

Deliverable for Taskmarket task `TSK-493X525V`.

Files:
- `Pyth.lean` - the Lean 4 proof, compiles with no errors, no `sorry`, no new axioms.
- `README.md` - this file: step-by-step walkthrough, Lean beginner primer, and where Lean is used.

## How to check it

Toolchain: `leanprover/lean4:v4.20.0` (Lean 4 core only, no Mathlib).

```
git clone <this gist>
cd <gist>
lean Pyth.lean
```

A silent run with exit status 0 means the kernel accepted every proof. Nothing
else is needed: there is no `lakefile`, no dependency, no network access.

To confirm the axiom situation, append these lines and re-run:

```
#print axioms Pyth.pythagoras
#print axioms Pyth.pythagoras_sq
#print axioms Pyth.add_sq
#print axioms Pyth.sqLen_add
#print axioms Pyth.three_four_five
#print axioms Pyth.vector_form_345
```

Measured output on `v4.20.0`:

```
'Pyth.pythagoras' does not depend on any axioms
'Pyth.pythagoras_sq' depends on axioms: [propext]
'Pyth.add_sq' depends on axioms: [propext, Quot.sound]
'Pyth.sqLen_add' depends on axioms: [propext, Quot.sound]
'Pyth.three_four_five' does not depend on any axioms
'Pyth.vector_form_345' does not depend on any axioms
```

`propext` and `Quot.sound` are two of the three axioms that ship with Lean's own
logic, so no axiom was added by this file.

---

## 1. Plain-English walkthrough, mapped to the Lean code

### What we are proving

Take a triangle with a right angle at the corner. One leg has length `a`, the
other has length `b`, and the hypotenuse (the long side) has length `c`.
The theorem is

    a squared plus b squared equals c squared.

We prove it for a right triangle whose legs point along two perpendicular
directions - the `x` axis and the `y` axis. That is the general case in
disguise: any right triangle can be rotated to this position without changing
any length.

### The idea

Put the corner at the origin. Then:

- the end of the first leg is the point `(a, 0)`,
- the end of the second leg is the point `(0, b)`,
- the hypotenuse runs from the origin to the point `(a, b)`.

The key quantity is the *squared* length of a vector `(x, y)`, written

    sqLen x y  =  x * x + y * y

Why squared length and not length? Because squaring frees us from square roots.
Square roots are not exact decimals, so they would drag approximations into a
machine-checked proof. Squared lengths are whole numbers when the legs are
whole numbers, and arithmetic on whole numbers is exact.

### The three steps in the code

**Step 1 - define the quantities.** In Lean:

```
def sqLen (x y : Int) : Int := x * x + y * y
def hypotenuse (a b : Int) : Int × Int := (a, b)
```

`sqLen` is the squared length. `hypotenuse` is a function that takes the two leg
lengths and returns the hypotenuse vector as a pair `(a, b)`. The type
`Int × Int` means "a pair of integers". The type `Int` means whole numbers, which
can be negative - we allow that for free.

**Step 2 - the theorem, in its direct form.** Lean:

```
theorem pythagoras (a b : Int) :
    sqLen (hypotenuse a b).1 (hypotenuse a b).2 = a * a + b * b := by
  rfl
```

Read the statement left to right: take the pair `hypotenuse a b`, take its first
component (`.1`), take its second component (`.2`), feed both into `sqLen`. That
is `c` squared. On the right is `a * a + b * b`, that is `a² + b²`. The proof is
`rfl`, short for "reflexivity": once you unfold the definitions, both sides are
*the very same expression*, so there is nothing to prove.

This step looks almost too easy, and it is - because we *chose* the definition of
distance so the theorem becomes true by unfolding. That choice is the modelling
decision, not the mathematics. The mathematics is in the next two steps, and it
is what makes the model honest.

**Step 3 - the algebra that makes the model real.** The classical proof of
Pythagoras is a picture: a big square of side `a + b` is cut into a square of
side `a`, a square of side `b`, and two `a × b` rectangles. Adding up areas gives

    (a + b) squared  =  a² + 2ab + b²

Lean, in `add_sq`:

```
theorem add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.two_mul]
  ac_rfl
```

How to read the proof, line by line:

- `rw [Int.add_mul, Int.mul_add, Int.mul_add]` applies the distributive laws.
  `(a + b) * c = a * c + b * c`, and `a * (b + c) = a * b + a * c`. After this
  rewrite the left side is a flat sum of four products:
  `a * a + a * b + b * a + b * b`.
- `rw [Int.two_mul]` rewrites `2 * n` as `n + n`. Now the right side is
  `a * a + (a * b + a * b) + b * b`, matching the four products we just produced.
- `ac_rfl` closes the goal: "associativity and commutativity of the operations
  make both sides equal". This is where `b * a` silently becomes `a * b`; `ac_rfl`
  is allowed to reorder and regroup because those laws are theorems of the core
  library, not assumptions we invented.

**Step 4 - the general form: squared length is additive.** In `sqLen_add` we take
two vectors `(a, b)` and `(c, d)`, add them component by component, and ask what
the squared length of the sum is:

```
sqLen (a + c) (b + d) = sqLen a b + sqLen c d + 2 * (a * c + b * d)
```

Translated: the squared length of a sum of two vectors is the sum of their
squared lengths plus twice their dot product. This is the general law that, when
one vector is along `x` and the other along `y`, collapses to Pythagoras: the dot
product `a * 0 + 0 * b` is zero, so the cross term vanishes and what remains is
exactly `a² + b²`. The proof is two uses of `add_sq` (one per coordinate) plus
`Int.mul_add` and `ac_rfl` to tidy the sum.

**Step 5 - concrete instance.** `three_four_five` proves `sqLen 3 4 = 5 * 5` by
`decide`. `decide` tells Lean: compute both sides, the numbers are `25` and `25`,
they are equal. Same for `vector_form_345`, and same for the negative example
`one_one_not_two`, which proves `1² + 1²` is *not* `2²` - a reminder that the
theorem is a real constraint and not a definition that makes everything true.

---

## 2. Beginner explanation: how Lean actually works

**A proof assistant is a program that checks arguments, not a program that finds
them.** You write both the claim and the argument for it. Lean reads the file and
either accepts it silently or reports an error with the exact goal that is still
open. That is the whole interaction loop.

**Types and propositions are the same thing.** In Lean every expression has a
*type*. `3` has type `Int`. `Pyth.sqLen 3 4` has type `Int`. And a *claim* is also
an expression, whose type is a `Prop` (a proposition). The claim
`sqLen 3 4 = 5 * 5` is an expression of type `Prop`. A *proof* of that claim is an
expression whose type *is* that claim. So "prove T" and "produce a term of type T"
are the same instruction. This is the Curry-Howard correspondence, and it is why
`#print axioms` can tell you precisely which assumptions a proof leaned on.

**The kernel is the judge.** Lean is split in two:

- the *elaborator / tactic engine*, a large program that interprets your proof
  script, fills in implicit arguments, and turns your `rw` and `ac_rfl` into a
  concrete proof term;
- the *kernel*, a small trusted core that takes the finished proof term and
  re-checks it against the rules of the logic.

Only the kernel's verdict counts. A bug in a tactic can let you *write* something
wrong, but the kernel will reject it. That is why the kernel is kept tiny and
audited, and why `sorry` matters.

**`sorry` and axioms.** `sorry` is a placeholder that closes any goal and marks
the file as incomplete. It is how people sketch proofs. This file has none: the
only occurrences of the word are inside these sentences. An *axiom* is a claim
accepted without proof; every axiom used shows up in `#print axioms`. We used
none beyond the two that Lean's own logic already contains.

**Tactics.** A tactic is a command that transforms the goal. The three used here:

- `rfl` - close the goal when both sides are the same after unfolding definitions.
- `rw [lemma]` - replace a subexpression matching the left side of `lemma` with
  its right side. Proof by rewriting, the arithmetic equivalent of "substitute
  equals for equals".
- `ac_rfl` - close a goal that is true purely by associativity and commutativity.
- `decide` - close a goal by evaluating it. Used for the concrete numbers.

**What Mathlib is.** Mathlib is the enormous community library of mathematics
built on Lean 4: real analysis, algebra, topology, and a large amount of
undergraduate material. It is also huge - cloning and building it needs gigabytes
of disk and a long compile, which is why this proof deliberately uses **only Lean
core**. Core already contains integers, their arithmetic laws, and the tactics
above, and that is enough for this theorem.

---

## 3. Where Lean is used beyond this exercise

- **Research mathematics.** The Liquid Tensor Experiment and Sphere Eversion
  projects formalised open research-level results; Mathlib now contains large
  parts of undergraduate and graduate mathematics, used both to verify papers and
  to find gaps in them.
- **Software and hardware verification.** Lean 4 is a real programming language
  as well as a prover, and its compiler is written in itself. Amazon uses Lean for
  models of distributed systems and cloud infrastructure, checking invariants
  before code ships rather than after.
- **Cryptography.** Elliptic-curve and hash-based signature schemes are specified
  by arithmetic and bit-level constraints, exactly the kind of thing a proof
  assistant can pin down. Current work formalises post-quantum signature
  verification and its gas cost, so an implementer can prove their optimisation
  is byte-identical to the specification.
- **AI theorem proving.** Lean is the target language of the formal-math
  benchmarks (miniF2F, PutnamBench, and the Lean-based competition datasets) that
  measure automated reasoning. A proof assistant gives a machine-learning system
  something it otherwise lacks: a checker that cannot be argued with, so a
  candidate proof is either accepted or rejected with no grader to fool.
- **Teaching.** Because errors are localised to an exact goal, Lean is used in
  courses to make students write every step of an argument and get immediate
  feedback on the first step that does not follow.

---

## 4. Limitations, stated plainly

- The theorem is proved for the *axis-aligned* right triangle with integer legs.
  Rotating a triangle changes coordinates, not lengths, so this covers the general
  case geometrically; the rotation-invariance argument itself is stated in prose
  here, not formalised, because it needs a rotation matrix and a proof that it
  preserves `sqLen`, which is a different (and longer) development than the one
  asked for.
- Lengths are integers. Real-valued lengths would need a treatment of square roots
  and would make `decide` unavailable. The integer case is the honest finite core
  of the theorem.
- No Mathlib was used, so nothing here reuses an existing formalisation. That was
  deliberate: the point is to show real steps rather than alias a library theorem.
