import Mathlib

/-!
Sharp spacing for three terms with square endpoints. The explicit family
has all three terms powerful, pairwise coprime, and nonsquare middle term.
-/

namespace PowerfulProgression

/-- This is the `Full 2` predicate used by the local Erdős 936 workspace. -/
def Powerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ 2 ∣ n

def PrimitiveAP (a b c d : ℕ) : Prop :=
  0 < a ∧ 0 < d ∧ a + d = b ∧ b + d = c ∧ a.Coprime b ∧ b.Coprime c ∧ a.Coprime c

/-- Consecutive square roots cannot have squares of the same parity.
The full gap calculation also identifies the equality case. -/
theorem square_endpoints {s t b d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (h1 : s^2 + d = b) (h2 : b + d = t^2) :
    4 * b ≤ d^2 + 4 ∧ (4 * b = d^2 + 4 ↔ t = s + 2) := by
  have lt : s < t := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    omega
  have far : s + 2 ≤ t := by
    by_contra! near
    have gap : 2 * s + 1 = 2 * d := by rw [show t = s + 1 by omega] at h2; nlinarith
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le far
  subst t
  have step : 2 * d = (k + 2) * (2 * s + k + 2) := by nlinarith
  have mid : 4 * (4 * b) = 8 * (s^2 + (s + 2 + k)^2) := by omega
  have identity : 4 * (d^2 + 4) =
      4 * (4 * b) + k * (k + 4) * (2 * s + k) * (2 * s + k + 4) := by
    rw [mid, show 4 * (d^2 + 4) = (2*d)^2 + 16 by ring, step]
    ring
  refine ⟨by omega, ?_⟩
  by_cases zero : k = 0
  · subst k
    simp at identity
    omega
  have pos : 0 < k * (k + 4) * (2 * s + k) * (2 * s + k + 4) := by positivity
  omega

lemma square_powerful (n : ℕ) : Powerful (n^2) := by
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  exact pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)) 2

lemma middle_powerful (y : ℕ) : Powerful (125 * y^2) := by
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h|h
  · have h5 := prime.dvd_of_dvd_pow (show p ∣ 5^3 from h)
    exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd h5 2).trans (by decide : 5^2 ∣ 125)) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow h) 2) _

private lemma primitive {a b c d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h1 : a + d = b) (h2 : b + d = c) (hac : a.Coprime c) : PrimitiveAP a b c d := by
  refine ⟨ha, hd, h1, h2, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_, hac⟩
  · intro p hp hpa hpb
    have hpd : p ∣ d := (Nat.dvd_add_right hpa).mp (h1.symm ▸ hpb)
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hpa, h2 ▸ dvd_add hpb hpd⟩ hac
  intro p hp hpb hpc
  have hpd : p ∣ d := (Nat.dvd_add_right hpb).mp (h2.symm ▸ hpc)
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, (Nat.dvd_add_left hpd).mp (h1.symm ▸ hpb), hpc⟩ hac

/-- Cubing a solution of norm `-1` preserves the norm. -/
theorem pell_step {x y : ℕ} (h : x^2 + 1 = 125 * y^2) :
    (4*x^3 + 3*x)^2 + 1 = 125 * ((4*x^2 + 1)*y)^2 := by
  calc
    _ = (4*x^2 + 1)^2 * (x^2 + 1) := by ring
    _ = _ := by rw [h]; ring

theorem pell_unbounded (N : ℕ) :
    ∃ x y : ℕ, N + 2 ≤ x ∧ Even x ∧ x^2 + 1 = 125*y^2 := by
  induction N with
  | zero => exact ⟨682, 61, by decide, ⟨341, by decide⟩, by decide⟩
  | succ n ih =>
    obtain ⟨x, y, hx, he, h⟩ := ih
    refine ⟨4*x^3 + 3*x, (4*x^2 + 1)*y, by omega, ?_, pell_step h⟩
    obtain ⟨k, hk⟩ := he
    exact ⟨2*x^3 + 3*k, by omega⟩

/-- Arbitrarily large primitive progressions attain the lower bound. -/
theorem sharp_family (N : ℕ) :
    ∃ s t b d : ℕ, N < s^2 ∧ PrimitiveAP (s^2) b (t^2) d ∧
      Powerful (s^2) ∧ Powerful b ∧ Powerful (t^2) ∧ ¬ IsSquare b ∧ 4*b = d^2 + 4 := by
  obtain ⟨x, y, hx, he, h⟩ := pell_unbounded N
  have hs : 0 < x - 1 := by omega
  have ho : Odd (x - 1) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k-1, by omega⟩
  have hcop : (x - 1).Coprime (x + 1) := by
    rw [show x + 1 = 2 + (x - 1) by omega, Nat.coprime_add_self_right]
    exact Nat.coprime_two_right.mpr ho
  have sum : (x-1)^2 + 2*x = x^2 + 1 := by
    have eq : x = x-1+1 := by omega
    nlinarith
  have mid : Powerful (x^2 + 1) := h.symm ▸ middle_powerful y
  refine ⟨x-1, x+1, x^2 + 1, 2*x, ?_, primitive (by positivity) (by omega)
    sum (by ring) ((hcop.pow_left _).pow_right _), square_powerful _, mid, square_powerful _,
    ?_, by ring⟩
  · exact lt_of_lt_of_le (by omega : N < x - 1) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  rintro ⟨z, hz⟩
  rcases le_or_gt z x with small|large
  · nlinarith [Nat.pow_le_pow_left small 2]
  nlinarith [Nat.pow_le_pow_left (show x + 1 ≤ z from large) 2]

end PowerfulProgression
