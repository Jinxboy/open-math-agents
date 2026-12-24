import OMAReductions.R_mo_17058_R2_H2_R1

-- Credit: @Jinxboy
-- Source: https://mathoverflow.net/questions/17058/factorials-in-pascals-triangle

/-!
# A local test for triangular factorials

For a prime p = m + d + 1, replace the large factorial m! by the much
smaller d! when testing 8m! + 1 for squareness. The test works in both
directions over the residue field, including when the residue is zero.

The offset d = 2 suffices for every prime p > 3 congruent to 2 modulo 3.
This gives unboundedly many excluded indices. The remaining question
concerns indices passing all the tests with m < p ≤ 2m.
-/

namespace OMA.R_mo_17058_R2_H2_R1_H1_R1

/-- An exact test at an arbitrary prime above the factorial index. -/
def H1 : Prop :=
  ∀ m d p : ℕ, p.Prime → m + d + 1 = p →
    (IsSquare (8 * (m.factorial : ZMod p) + 1) ↔
     IsSquare ((d.factorial : ZMod p) * (d.factorial - 8 * (-1 : ZMod p) ^ d)))

/-- The open part restricted to indices that survive all short tests. -/
def H2 : Prop :=
  ∀ m : ℕ, 10000 < m →
    (∀ d p : ℕ, d < m → p.Prime → m + d + 1 = p →
      IsSquare ((d.factorial : ZMod p) * (d.factorial - 8 * (-1 : ZMod p) ^ d))) →
    ∀ x : ℕ, x ^ 2 ≠ 8 * m.factorial + 1

theorem main : H1 → H2 → OMA.R_mo_17058_R2_H2_R1.H1 := by
  intro test rest m x hm hx
  refine rest m hm ?_ x hx
  intro d p _ hp h
  apply (test m d p hp h).mp
  refine ⟨x, ?_⟩
  rw [← pow_two]
  have castEq := congrArg (fun n : ℕ => (n : ZMod p)) hx.symm
  push_cast at castEq
  exact castEq

end OMA.R_mo_17058_R2_H2_R1_H1_R1
