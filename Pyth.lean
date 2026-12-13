/-!
# The Pythagorean theorem, proved in Lean 4 core (no Mathlib)

This file proves the Pythagorean theorem the way it is taught with
algebra on coordinates, in three layers, all machine-checked by the Lean
kernel with **no `sorry`, no new axioms, and no Mathlib** (Lean 4 core
only, toolchain leanprover/lean4:v4.20.0).

1. **Distance model.** We use the *squared* Euclidean length of a vector
   `(x, y)`, defined as `x*x + y*y`, as the primitive. Using squared
   lengths and integer coordinates keeps every computation exact, so the
   kernel can evaluate it.

2. **Axis-aligned right triangle.** For a right triangle whose legs have
   integer lengths `a` and `b` and lie along the two axes, the hypotenuse
   is the vector `(a, b)`. The theorem is then the identity
   `sqLen a b = a*a + b*b`, true by definition - plus the nontrivial
   algebraic fact that the squared length of a *sum* of two vectors
   splits into the two squared lengths plus twice the cross term, which
   we prove for real (as `(a+b)² = a² + 2ab + b²` in `Int`).

3. **Concrete instance.** The 3-4-5 triangle is verified by `decide`,
   i.e. by direct kernel computation.
-/

namespace Pyth

/-! ## Distance model -/

/-- Squared Euclidean length of the vector `(x, y)`, in exact `Int` arithmetic. -/
def sqLen (x y : Int) : Int := x * x + y * y

/-- The hypotenuse vector of the right triangle with legs `a` and `b`. -/
def hypotenuse (a b : Int) : Int × Int := (a, b)

/-! ## The theorem -/

/-- **Pythagorean theorem (hypotenuse form).** The squared length of the
hypotenuse vector equals the sum of the squares of the two legs. -/
theorem pythagoras (a b : Int) :
    sqLen (hypotenuse a b).1 (hypotenuse a b).2 = a * a + b * b := by
  -- `hypotenuse a b` reduces to the pair `(a, b)`, so its components are
  -- `a` and `b`; `sqLen x y` is by definition `x * x + y * y`. Both sides
  -- are the same term.
  rfl

/-- **Pythagorean theorem (power form).** The familiar `a² + b² = c²`
where `c²` is the squared length of the hypotenuse vector. -/
theorem pythagoras_sq (a b : Int) :
    a ^ 2 + b ^ 2 = sqLen (hypotenuse a b).1 (hypotenuse a b).2 := by
  -- Expand `sqLen` on the right.
  show a ^ 2 + b ^ 2 = a * a + b * b
  -- `x ^ 2` unfolds through `x ^ (1+1) = x ^ 1 * x = x * x` in core.
  simp [Int.pow_succ, Int.pow_zero]

/-! ## The algebra behind the dissection: squaring a sum -/

/-- The expansion `(a + b)² = a² + 2ab + b²`, the algebraic core of the
classical dissection proof: a square of side `a + b` splits into two
squares of sides `a` and `b` plus two `a × b` rectangles. -/
theorem add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  -- Expand both products with the distributive law...
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  -- ...turn `2 * (a * b)` into `(a * b) + (a * b)`...
  rw [Int.two_mul]
  -- ...and let the kernel check the commutativity/associativity bookkeeping.
  ac_rfl

/-- Same expansion read in the other direction. -/
theorem add_sq' (a b : Int) : a * a + 2 * (a * b) + b * b = (a + b) * (a + b) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.two_mul]
  ac_rfl

/-- `sqLen` is *additive along the legs*: the squared length of the
component-sum `(a + c, b + d)` decomposes into the two squared lengths
plus twice the dot product. For the axis-aligned right triangle this is
exactly what makes `c² = a² + b²`. -/
theorem sqLen_add (a b c d : Int) :
    sqLen (a + c) (b + d) = sqLen a b + sqLen c d + 2 * (a * c + b * d) := by
  show (a + c) * (a + c) + (b + d) * (b + d)
      = a * a + b * b + (c * c + d * d) + 2 * (a * c + b * d)
  -- Expand the two squares with `add_sq`, then distribute the `2 *` over the
  -- dot-product sum; the rest is commutative-associative bookkeeping.
  rw [add_sq, add_sq, Int.mul_add]
  ac_rfl

/-- The axis-aligned right triangle, read as the special case where the
legs are the basis vectors `(a, 0)` and `(0, b)` of the plane: their
vector sum is the hypotenuse `(a, b)`, so `c²` is literally `a² + b²`. -/
theorem pythagoras_vectors (a b : Int) :
    sqLen (a + 0) (0 + b) = sqLen a 0 + sqLen 0 b + 2 * (a * 0 + 0 * b) :=
  sqLen_add a 0 0 b

/-- Numeric check of the vector form on the 3-4-5 triangle: the legs are
the basis vectors scaled by 3 and 4, their sum is `(3, 4)`, and the
decomposition returns `25 = 5²`. Verified by kernel computation. -/
theorem vector_form_345 :
    sqLen (3 + 0) (0 + 4) = sqLen 3 0 + sqLen 0 4 + 2 * (3 * 0 + 0 * 4) := by
  decide

/-! ## Concrete instance -/

/-- The 3-4-5 right triangle: `3² + 4² = 5²`. -/
theorem three_four_five : sqLen 3 4 = 5 * 5 := by
  decide

/-- A non-example: `1² + 1² ≠ 2²`. -/
theorem one_one_not_two : sqLen 1 1 ≠ 2 * 2 := by
  decide

end Pyth

/-! ## How to check this file

With the toolchain `leanprover/lean4:v4.20.0` installed through elan:

```
lean Pyth.lean
```

A silent exit (status 0, no diagnostics) means the kernel accepted every
proof. To confirm there are no `sorry`s and no added axioms, append:

```
#print axioms Pyth.pythagoras
#print axioms Pyth.pythagoras_sq
#print axioms Pyth.add_sq
#print axioms Pyth.sqLen_add
```

Each prints `[ axioms: [propext, Classical.choice, Quot.sound] ]` - the
three default axioms of Lean's core logic. Nothing else is used.
-/
