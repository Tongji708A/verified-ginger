import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedGinger.KroneckerSelfOuterProduct

variable {R : Type*} [CommRing R]

/-- Self-outer-product matrix of a length-`n` witness vector. -/
def outer (n : ℕ) (z : Fin n → R) (i j : Fin n) : R :=
  z i * z j

theorem outer_symmetric (n : ℕ) (z : Fin n → R) (i j : Fin n) :
    outer n z i j = outer n z j i := by
  unfold outer
  rw [mul_comm]

theorem outer_bilinear_query_factor (n : ℕ) (z r s : Fin n → R) :
    ∑ i : Fin n, ∑ j : Fin n, (r i * s j) * outer n z i j =
      (∑ i : Fin n, r i * z i) * (∑ j : Fin n, s j * z j) := by
  unfold outer
  have hmul : ∀ i j : Fin n, (r i * s j) * (z i * z j) = (r i * z i) * (s j * z j) := by
    intro i j
    ring
  simp_rw [hmul]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]

theorem quadratic_form_linearized (n : ℕ) (z : Fin n → R) (Q : Fin n → Fin n → R) :
    ∑ i : Fin n, ∑ j : Fin n, Q i j * (z i * z j) =
      ∑ i : Fin n, ∑ j : Fin n, Q i j * outer n z i j := by
  unfold outer
  rfl

theorem outer_diag_nonneg_int (n : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    0 ≤ outer n z i i := by
  unfold outer
  rw [← Int.natAbs_mul_self' (z i)]
  exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem kronecker_size_quadratic (n : ℕ) (hn : 2 ≤ n) : n < n * n := by
  have h1 : 1 < n := by omega
  have h0 : n > 0 := by omega
  calc
    n = n * 1 := by rw [Nat.mul_one]
    _ < n * n := Nat.mul_lt_mul_of_pos_left h1 h0

end VerifiedGinger.KroneckerSelfOuterProduct
