import RoleTriplePrimitive
import RoleTriplePairwise
import RoleTripleCongruence
import RoleTriplePell

/-! # One Pell orbit preserving all six gcds -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquareRoles

theorem frozen (N : ℕ) :
    ∃ p q : ℤ, (N:ℤ) ≤ q ∧ q < p ∧ p^2 - 2*q^2 = 1 ∧
      p ≡ 3 [ZMOD 4] ∧ q ≡ 2 [ZMOD 4] ∧
      ∀ M : ℤ, mid4 p q = 4*M →
        Nat.gcd (anchor p q).natAbs (rise p q).natAbs = 1 ∧
        Nat.gcd (anchor p q).natAbs M.natAbs = 1 ∧
        Nat.gcd (anchor p q).natAbs (fall p q).natAbs = 1 ∧
        Nat.gcd (rise p q).natAbs M.natAbs = 24 ∧
        Nat.gcd (rise p q).natAbs (fall p q).natAbs = 24 ∧
        Nat.gcd M.natAbs (fall p q).natAbs = 24 := by
  obtain ⟨C0,hc0,h0⟩ := anchor_rise_bound
  obtain ⟨C1,hc1,h1⟩ := anchor_mid4_bound
  obtain ⟨C2,hc2,h2⟩ := anchor_fall_bound
  obtain ⟨C3,hc3,h3⟩ := rise_mid4_bound
  obtain ⟨C4,hc4,h4⟩ := rise_fall_bound
  obtain ⟨C5,hc5,h5⟩ := mid4_fall_bound
  let W := C0*C1*C2*C3*C4*C5
  have hd0 : C0 ∣ W := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _
  have hd1 : C1 ∣ W := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hd2 : C2 ∣ W := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hd3 : C3 ∣ W := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd4 : C4 ∣ W := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd5 : C5 ∣ W := dvd_mul_left _ _
  have hw : 0 < W := by unfold W; positivity
  obtain ⟨p,q,hq,hpq,h,hp',hq'⟩ := Orbit.large (4*W) (by positivity) N
  refine ⟨p,q,hq,hpq,h,hp'.of_mul_right W,hq'.of_mul_right W,?_⟩
  intro M hm
  obtain ⟨H0,H1,H2,H3⟩ := seed_residues hp' hq' hm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [exact_gcd H0 H1 hd0]
    · decide
    · intro z ha hb
      exact h0 p q z h ha hb
    · intro z ha hb
      apply h0 3 2 z (by decide)
      · rw [show anchor 3 2 = 51833 by decide]
        exact ha
      · rw [show rise 3 2 = 12091389336 by decide]
        exact hb
  · rw [exact_gcd H0 H2 hd1]
    · decide
    · intro z ha hb
      apply h1 p q z h
      · exact ha
      · rw [hm]
        exact dvd_mul_of_dvd_right hb 4
    · intro z ha hb
      apply h1 3 2 z (by decide)
      · rw [show anchor 3 2 = 51833 by decide]
        exact ha
      · rw [show mid4 3 2 = 4*821888400 by decide]
        exact dvd_mul_of_dvd_right hb 4
  · rw [exact_gcd H0 H3 hd2]
    · decide
    · intro z ha hb
      exact h2 p q z h ha hb
    · intro z ha hb
      apply h2 3 2 z (by decide)
      · rw [show anchor 3 2 = 51833 by decide]
        exact ha
      · rw [show fall 3 2 = 97376664 by decide]
        exact hb
  · rw [exact_gcd H1 H2 hd3]
    · decide
    · intro z ha hb
      apply h3 p q z h
      · exact ha
      · rw [hm]
        exact dvd_mul_of_dvd_right hb 4
    · intro z ha hb
      apply h3 3 2 z (by decide)
      · rw [show rise 3 2 = 12091389336 by decide]
        exact ha
      · rw [show mid4 3 2 = 4*821888400 by decide]
        exact dvd_mul_of_dvd_right hb 4
  · rw [exact_gcd H1 H3 hd4]
    · decide
    · intro z ha hb
      exact h4 p q z h ha hb
    · intro z ha hb
      apply h4 3 2 z (by decide)
      · rw [show rise 3 2 = 12091389336 by decide]
        exact ha
      · rw [show fall 3 2 = 97376664 by decide]
        exact hb
  · rw [exact_gcd H2 H3 hd5]
    · decide
    · intro z ha hb
      apply h5 p q z h
      · rw [hm]
        exact dvd_mul_of_dvd_right ha 4
      · exact hb
    · intro z ha hb
      apply h5 3 2 z (by decide)
      · rw [show mid4 3 2 = 4*821888400 by decide]
        exact dvd_mul_of_dvd_right ha 4
      · rw [show fall 3 2 = 97376664 by decide]
        exact hb

end SquareRoles
