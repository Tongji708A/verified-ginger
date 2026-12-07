import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

namespace VerifiedGinger.QuadraticConstraintCompilation

variable {R : Type*} [CommRing R]

/-- Ginger inequality witness: `inv` is a multiplicative inverse of `x - y`. -/
def neqGadget (x y inv : R) : Prop :=
  (x - y) * inv = 1

/-- Degree-2 zero test. `flag = 1` exactly when `x = 0`, witnessed by multiplier `m`. -/
def isZeroGadget (x m flag : R) : Prop :=
  flag * (1 - flag) = 0 ∧ x * flag = 0 ∧ x * m = 1 - flag

/-- Exact division `c = a / b`, witnessed by an inverse of the divisor. -/
def divGadget (a b c invB : R) : Prop :=
  b * c = a ∧ b * invB = 1

theorem neqGadget_implies_ne [Nontrivial R] {x y inv : R}
    (h : neqGadget x y inv) : x ≠ y := by
  intro hxy
  have h0 : (x - y) * inv = (0 : R) := by
    rw [hxy, sub_self, zero_mul]
  have h01 : (0 : R) = 1 := h0.symm.trans h
  exact zero_ne_one h01

theorem isZeroGadget_forces_one_at_zero {m flag : R}
    (h : isZeroGadget (0 : R) m flag) : flag = 1 := by
  have hm : (0 : R) * m = 1 - flag := h.2.2
  have h0 : (0 : R) = 1 - flag := by simpa [zero_mul] using hm
  calc
    flag = flag + 0 := by ring
    _ = flag + (1 - flag) := by rw [← h0]
    _ = 1 := by ring

theorem isZeroGadget_forces_zero_when_invertible {x m flag inv : R}
    (h : isZeroGadget x m flag) (hinv : x * inv = 1) : flag = 0 := by
  have hx : x * flag = 0 := h.2.1
  have _hm : x * m = 1 - flag := h.2.2
  calc
    flag = 1 * flag := by ring
    _ = (x * inv) * flag := by rw [hinv]
    _ = inv * (x * flag) := by ring
    _ = inv * 0 := by rw [hx]
    _ = 0 := by ring

theorem divGadget_unique_quotient {a b c1 c2 invB invB' : R}
    (h1 : divGadget a b c1 invB) (h2 : divGadget a b c2 invB') : c1 = c2 := by
  have hc1 : b * c1 = a := h1.1
  have hinv : b * invB = 1 := h1.2
  have hc2 : b * c2 = a := h2.1
  have _hinv' : b * invB' = 1 := h2.2
  calc
    c1 = 1 * c1 := by ring
    _ = (b * invB) * c1 := by rw [hinv]
    _ = invB * (b * c1) := by ring
    _ = invB * a := by rw [hc1]
    _ = invB * (b * c2) := by rw [hc2]
    _ = (b * invB) * c2 := by ring
    _ = 1 * c2 := by rw [hinv]
    _ = c2 := by ring

theorem divGadget_exact_formula {a b c invB : R}
    (h : divGadget a b c invB) : c = a * invB := by
  have hc : b * c = a := h.1
  have hinv : b * invB = 1 := h.2
  calc
    c = 1 * c := by ring
    _ = (invB * b) * c := by rw [mul_comm invB b, hinv]
    _ = invB * (b * c) := by ring
    _ = invB * a := by rw [hc]
    _ = a * invB := by ring

end VerifiedGinger.QuadraticConstraintCompilation
