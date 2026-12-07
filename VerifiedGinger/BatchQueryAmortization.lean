import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

namespace VerifiedGinger.BatchQueryAmortization

variable {R : Type*} [CommRing R]

/-- Shared circuit matrix `Q`, applied to one witness of a batch. -/
def evalQuadratic {n : ℕ} (Q : Fin n → Fin n → R) (z : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, Q i j * z i * z j

/-- Linear query `q` against witness `z` of batch slot `b`. -/
def linearQuery {n β : ℕ} (q : Fin n → R) (z : Fin β → Fin n → R) (b : Fin β) : R :=
  ∑ i : Fin n, q i * z b i

private lemma mul_sum_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : R) (f : ι → R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add, ih]

private lemma mul_sum_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (a : R) (f : ι → R) :
    a * ∑ i : ι, f i = ∑ i : ι, a * f i := by
  simpa using mul_sum_mem (Finset.univ : Finset ι) a f

private lemma sum_sum_comm {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (f : ι → κ → R) :
    ∑ a ∈ s, ∑ b ∈ t, f a b = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    rw [Finset.sum_insert ha]

private lemma sum_sum_swap {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : ι → κ → R) :
    ∑ a : ι, ∑ b : κ, f a b = ∑ b : κ, ∑ a : ι, f a b := by
  simpa using sum_sum_comm (Finset.univ : Finset ι) (Finset.univ : Finset κ) f

/-- A batch that is individually zero stays zero under any linear combination of slots. -/
theorem batch_shared_query_sound_zero {β : ℕ} (evalInst : Fin β → R) (w : Fin β → R)
    (h : ∀ b : Fin β, evalInst b = 0) :
    ∑ b : Fin β, w b * evalInst b = 0 := by
  refine Finset.sum_eq_zero ?_
  intro b _hb
  rw [h b, mul_zero]

/-- Every slot of a shared matrix `Q` vanishing implies every weighted batch sum vanishes. -/
theorem batch_quadratic_shared_matrix_sound {n β : ℕ}
    (Q : Fin n → Fin n → R) (z : Fin β → Fin n → R) (w : Fin β → R)
    (h : ∀ b : Fin β, evalQuadratic Q (z b) = 0) :
    ∑ b : Fin β, w b * evalQuadratic Q (z b) = 0 :=
  batch_shared_query_sound_zero (fun b => evalQuadratic Q (z b)) w h

/-- Paying the shared setup once is strictly cheaper than paying it on every instance. -/
theorem amortized_verifier_work_strictly_less (setupCost perInstCost β : ℕ)
    (hsetup : setupCost > 0) (hβ : β ≥ 2) :
    setupCost + β * perInstCost < β * (setupCost + perInstCost) := by
  have hβ1 : 1 < β := by omega
  have hmul : setupCost * 1 < setupCost * β := Nat.mul_lt_mul_of_pos_left hβ1 hsetup
  have hstep : setupCost < β * setupCost := by
    rw [Nat.mul_one, Nat.mul_comm] at hmul
    exact hmul
  have hlt : setupCost + β * perInstCost < β * setupCost + β * perInstCost :=
    Nat.add_lt_add_right hstep (β * perInstCost)
  have heq : β * setupCost + β * perInstCost = β * (setupCost + perInstCost) := by
    rw [← Nat.mul_add]
  exact hlt.trans_eq heq

/-- Two distinct challenges separate a degree-1 batch error into both coefficients. -/
theorem two_challenge_batch_instance_extract {e0 e1 γ1 γ2 inv : R}
    (h1 : e0 + γ1 * e1 = 0) (h2 : e0 + γ2 * e1 = 0) (hinv : (γ1 - γ2) * inv = 1) :
    e0 = 0 ∧ e1 = 0 := by
  have hdiff : (γ1 - γ2) * e1 = 0 := by
    have hid :
        (e0 + γ1 * e1) - (e0 + γ2 * e1) = (γ1 - γ2) * e1 := by
      ring
    have hsub : (e0 + γ1 * e1) - (e0 + γ2 * e1) = 0 := by
      rw [h1, h2, sub_self]
    rw [← hid, hsub]
  have he1 : e1 = 0 := by
    calc
      e1 = 1 * e1 := by ring
      _ = ((γ1 - γ2) * inv) * e1 := by rw [hinv]
      _ = inv * ((γ1 - γ2) * e1) := by ring
      _ = inv * 0 := by rw [hdiff]
      _ = 0 := by ring
  refine ⟨?_, he1⟩
  calc
    e0 = e0 + γ1 * e1 := by rw [he1]; ring
    _ = 0 := h1

/-- Batched linear responses equal one query against the combined witness. -/
theorem batch_witness_additivity {n β : ℕ} (q : Fin n → R) (z : Fin β → Fin n → R)
    (α : Fin β → R) :
    ∑ b : Fin β, α b * linearQuery q z b =
      ∑ i : Fin n, q i * (∑ b : Fin β, α b * z b i) := by
  unfold linearQuery
  have hpull : ∀ b : Fin β, α b * ∑ i : Fin n, q i * z b i =
      ∑ i : Fin n, α b * (q i * z b i) := by
    intro b
    exact mul_sum_univ (α b) (fun i => q i * z b i)
  simp_rw [hpull]
  have hcomm : ∀ b : Fin β, ∀ i : Fin n, α b * (q i * z b i) = q i * (α b * z b i) := by
    intro b i
    ring
  simp_rw [hcomm]
  rw [sum_sum_swap (fun b i => q i * (α b * z b i))]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  exact (mul_sum_univ (q i) (fun b => α b * z b i)).symm

/-- Three challenges extract every coefficient of a degree-2 batch combination. -/
theorem three_instance_vandermonde_extract {e0 e1 e2 γ1 γ2 γ3 inv12 inv13 inv23 : R}
    (h1 : e0 + γ1 * e1 + γ1 ^ 2 * e2 = 0)
    (h2 : e0 + γ2 * e1 + γ2 ^ 2 * e2 = 0)
    (h3 : e0 + γ3 * e1 + γ3 ^ 2 * e2 = 0)
    (h12 : (γ1 - γ2) * inv12 = 1)
    (h13 : (γ1 - γ3) * inv13 = 1)
    (h23 : (γ2 - γ3) * inv23 = 1) :
    e0 = 0 ∧ e1 = 0 ∧ e2 = 0 := by
  have pair :
      ∀ {γa γb : R} {inva : R},
        e0 + γa * e1 + γa ^ 2 * e2 = 0 →
        e0 + γb * e1 + γb ^ 2 * e2 = 0 →
        (γa - γb) * inva = 1 →
        e1 + (γa + γb) * e2 = 0 := by
    intro γa γb inva ha hb hinv
    have hdiff : (γa - γb) * (e1 + (γa + γb) * e2) = 0 := by
      have hid :
          (e0 + γa * e1 + γa ^ 2 * e2) - (e0 + γb * e1 + γb ^ 2 * e2) =
            (γa - γb) * (e1 + (γa + γb) * e2) := by
        ring
      have hsub :
          (e0 + γa * e1 + γa ^ 2 * e2) - (e0 + γb * e1 + γb ^ 2 * e2) = 0 := by
        rw [ha, hb, sub_self]
      rw [← hid, hsub]
    calc
      e1 + (γa + γb) * e2
          = 1 * (e1 + (γa + γb) * e2) := by ring
      _ = ((γa - γb) * inva) * (e1 + (γa + γb) * e2) := by rw [hinv]
      _ = inva * ((γa - γb) * (e1 + (γa + γb) * e2)) := by ring
      _ = inva * 0 := by rw [hdiff]
      _ = 0 := by ring
  have hlin12 : e1 + (γ1 + γ2) * e2 = 0 := pair h1 h2 h12
  have hlin13 : e1 + (γ1 + γ3) * e2 = 0 := pair h1 h3 h13
  have hdiff23 : (γ2 - γ3) * e2 = 0 := by
    have hid :
        (e1 + (γ1 + γ2) * e2) - (e1 + (γ1 + γ3) * e2) = (γ2 - γ3) * e2 := by
      ring
    have hsub : (e1 + (γ1 + γ2) * e2) - (e1 + (γ1 + γ3) * e2) = 0 := by
      rw [hlin12, hlin13, sub_self]
    rw [← hid, hsub]
  have he2 : e2 = 0 := by
    calc
      e2 = 1 * e2 := by ring
      _ = ((γ2 - γ3) * inv23) * e2 := by rw [h23]
      _ = inv23 * ((γ2 - γ3) * e2) := by ring
      _ = inv23 * 0 := by rw [hdiff23]
      _ = 0 := by ring
  have he1 : e1 = 0 := by
    calc
      e1 = e1 + (γ1 + γ2) * e2 := by rw [he2]; ring
      _ = 0 := hlin12
  have he0 : e0 = 0 := by
    calc
      e0 = e0 + γ1 * e1 + γ1 ^ 2 * e2 := by rw [he1, he2]; ring
      _ = 0 := h1
  exact ⟨he0, he1, he2⟩

end VerifiedGinger.BatchQueryAmortization
