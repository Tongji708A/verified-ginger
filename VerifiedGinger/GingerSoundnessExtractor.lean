import Mathlib.Tactic.Linarith

namespace VerifiedGinger.GingerSoundnessExtractor

/-- Dropping the inverse witness `b * invB = 1` lets a zero denominator accept
every integer quotient. Both `0` and `999` satisfy `b * c = a`. -/
theorem naive_div_zero_denominator_forgery :
    let a : ℤ := 0
    let b : ℤ := 0
    let c1 : ℤ := 0
    let c2 : ℤ := 999
    c1 ≠ c2 ∧ b * c1 = a ∧ b * c2 = a := by
  decide

/-- `z0 * z0 = -1` is impossible over `ℤ`. -/
theorem int_sq_plus_one_ne_zero (z0 : ℤ) : z0 * z0 + 1 ≠ 0 := by
  have hnn : 0 ≤ z0 * z0 := by
    rw [← Int.natAbs_mul_self]
    exact Int.natCast_nonneg (z0.natAbs * z0.natAbs)
  omega

/-- An unconstrained `1×1` matrix can claim diagonal `-1` even though no integer
vector has a rank-1 outer product with that diagonal. -/
theorem unconstrained_outer_matrix_spoofs_impossible_sq :
    (∀ z0 : ℤ, z0 * z0 + 1 ≠ 0) ∧
      (let W : Fin 1 → Fin 1 → ℤ := fun _ _ => -1
       W 0 0 + 1 = 0) := by
  refine ⟨fun z0 => int_sq_plus_one_ne_zero z0, ?_⟩
  decide

/-- A genuine outer product `W i j = z i * z j` cannot place `-1` on the diagonal. -/
theorem rank1_outer_blocks_negative_diag_int
    (W : Fin 1 → Fin 1 → ℤ) (z : Fin 1 → ℤ)
    (h : ∀ i j : Fin 1, W i j = z i * z j) :
    W 0 0 + 1 ≠ 0 := by
  have h00 : W 0 0 = z 0 * z 0 := h 0 0
  rw [h00]
  nlinarith [show 0 ≤ z 0 * z 0 by
    rw [← Int.natAbs_mul_self]
    exact Int.natCast_nonneg ((z 0).natAbs * (z 0).natAbs)]

/-- Entrywise vanishing of `W i j - z i * z j` pins `W` to the outer product. -/
theorem entrywise_probe_pins_rank1
    {n : ℕ} (W : Fin n → Fin n → ℤ) (z : Fin n → ℤ)
    (h : ∀ i j : Fin n, W i j - z i * z j = 0) :
    W = fun i j => z i * z j := by
  funext i j
  have hij : W i j - z i * z j = 0 := h i j
  omega

end VerifiedGinger.GingerSoundnessExtractor
