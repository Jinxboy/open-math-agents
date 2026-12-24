import OMAReductions.R_mo_17058_R2_H2_R1_H1_R1

-- Credit: @Jinxboy
-- Source: https://mathoverflow.net/questions/17058/factorials-in-pascals-triangle

/-!
# Testing triangular factorials by Wilson’s theorem

For p = m + d + 1 prime, the last d factors in Wilson’s product give
m! d! = -(-1)^d modulo p. Multiplying 8m! + 1 by (d!)² preserves
squareness and gives the test in H1. The specialization d = 2 below
excludes an unbounded family of factorials from the triangular numbers.
-/

namespace OMA.P_mo_17058_R2_H2_R1_H1_R1_H1

/-- Move one factor at a time from the end of Wilson's product. -/
lemma signed_complement {p : ℕ} [Fact p.Prime] (m d : ℕ) (h : m + d + 1 = p) :
    (m.factorial : ZMod p) * d.factorial = -(-1 : ZMod p) ^ d := by
  induction d generalizing m with
  | zero =>
    have hm : m = p - 1 := by omega
    simp [hm, ZMod.wilsons_lemma]
  | succ d ih =>
    have step := ih (m + 1) (by omega)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at step
    have hsum : (m : ZMod p) + 1 + (d + 1) = 0 := by
      have e : m + 1 + (d + 1) = p := by omega
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] using
        congrArg (fun n : ℕ => (n : ZMod p)) e
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination (m.factorial : ZMod p) * d.factorial * hsum - step

/-- Clearing the denominator multiplies by a nonzero square. -/
theorem local_test : OMA.R_mo_17058_R2_H2_R1_H1_R1.H1 := by
  intro m d p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  have hc := signed_complement m d h
  have hd : (d.factorial : ZMod p) ≠ 0 := by
    intro e
    rw [e, mul_zero] at hc
    exact (neg_ne_zero.mpr (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))) hc.symm
  have key : (d.factorial : ZMod p) * (d.factorial - 8 * (-1 : ZMod p) ^ d) =
      (8 * (m.factorial : ZMod p) + 1) * (d.factorial : ZMod p) ^ 2 := by
    linear_combination -8 * (d.factorial : ZMod p) * hc
  rw [key]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y * d.factorial, by rw [hy]; ring⟩
  · rintro ⟨y, hy⟩
    refine ⟨y / d.factorial, ?_⟩
    field_simp
    linear_combination hy

/-- A square root of -3 would give a nontrivial cube root of unity. -/
lemma no_neg_three {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hr : p % 3 = 2) :
    ¬ IsSquare (-3 : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  rintro ⟨x, hx⟩
  let z := (x - 1) / 2
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    linear_combination -hx
  have hc : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have he : z ^ 2 = z := by
    calc
      z ^ 2 = z ^ (3 * (p / 3) + 2) := by rw [pow_add, pow_mul, hc, one_pow, one_mul]
      _ = z ^ p := by rw [show 3 * (p / 3) + 2 = p by omega]
      _ = z := ZMod.pow_card z
  have ho : z = 1 := by linear_combination hc - (z + 1) * he
  apply h3
  rw [ho] at hz
  linear_combination hz

/-- Every prime p = m + 3 congruent to 2 modulo 3 excludes m. -/
theorem offset_three (m : ℕ) (hp : (m + 3).Prime) (hr : (m + 3) % 3 = 2) :
    ∀ x : ℕ, x ^ 2 ≠ 8 * m.factorial + 1 := by
  let _ : Fact (m + 3).Prime := ⟨hp⟩
  intro x hx
  have hsq : IsSquare (8 * (m.factorial : ZMod (m + 3)) + 1) := by
    refine ⟨x, ?_⟩
    rw [← pow_two]
    have castEq := congrArg (fun n : ℕ => (n : ZMod (m + 3))) hx.symm
    push_cast at castEq
    exact castEq
  have hs := (local_test m 2 (m + 3) hp rfl).mp hsq
  have h2 : (2 : ZMod (m + 3)) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 (m + 3)).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  obtain ⟨y, hy⟩ := hs
  apply no_neg_three (p := m + 3) (by omega) hr
  refine ⟨y / 2, ?_⟩
  norm_num [Nat.factorial] at hy
  field_simp
  linear_combination hy

/-- The excluded indices are unbounded. -/
theorem arbitrarily_large (N : ℕ) :
    ∃ m : ℕ, N < m ∧ (m + 3).Prime ∧ (m + 3) % 3 = 2 ∧
      ∀ x : ℕ, x ^ 2 ≠ 8 * m.factorial + 1 := by
  obtain ⟨p, hN, hp, hr⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 3)
    (q := 3) (a := 2) (by decide) (by decide)
  have hmod : p % 3 = 2 := hr
  refine ⟨p - 3, by omega, ?_⟩
  have e : p - 3 + 3 = p := by omega
  have hprime : (p - 3 + 3).Prime := e.symm ▸ hp
  have hres : (p - 3 + 3) % 3 = 2 := by omega
  exact ⟨hprime, hres, offset_three _ hprime hres⟩

end OMA.P_mo_17058_R2_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_17058_R2_H2_R1_H1_R1.H1 :=
  OMA.P_mo_17058_R2_H2_R1_H1_R1_H1.local_test
