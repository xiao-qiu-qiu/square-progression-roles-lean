import RolesForms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace ProgressionGap.Roles

variable {x y z r s c d D M k : ℕ}

/-- Lower bound for a first term. The defect c need not be primitive. -/
theorem outer_floor (h : Rising x c D) : 8*c*x^3 < D^2 := by
  obtain ⟨hc,e,he,rfl⟩ := h
  have hepos : 0 < e := by
    by_contra! h
    have hzero : e^2 = 0 := by simp [show e = 0 by omega]
    have hpos : 0 < 2*c*(x+c) := by positivity
    omega
  calc
    _ = 2*c*x*(2*x)^2 := by ring
    _ ≤ e^2*(2*x)^2 := Nat.mul_le_mul_right _ (by
      rw [he]; exact Nat.mul_le_mul_left _ (by omega))
    _ = (e*(2*x))^2 := (mul_pow ..).symm
    _ < _ := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left (by omega) hepos) (by decide)

/-- The middle squared gap is monotone while the short coordinate b
remains smaller than the long coordinate a. -/
theorem inner_floor (h : Central x d M) (hk : k ≤ d) :
    4*(x-k)^2*(k*(x+(x-k))) ≤ M^2 := by
  obtain ⟨_,a,b,hba,ha,hb,rfl⟩ := h
  let u := x-k
  have hu : u+k = x := by unfold u; omega
  have hsq : u^2 + k*(x+u) = a^2+b^2 := by
    have h₁ : a^2+b^2 = x^2 := by rw [hb,← ha]; ring
    rw [h₁,← hu]
    ring
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le
    (Nat.pow_le_pow_left (show a ≤ u by omega) 2)
  have ht : b^2 = k*(x+u)+j := by omega
  have hle : k*(x+u) ≤ a^2 :=
    (show k*(x+u) ≤ b^2 by omega).trans (Nat.pow_le_pow_left hba.le 2)
  change 4*u^2*(k*(x+u)) ≤ _
  rw [hj,mul_pow, mul_pow,ht]
  linarith only [Nat.mul_le_mul_left j hle]

theorem exclude_units (hx : 1 < x) (h : Rising x 1 D) (g : Central x 1 M) : False := by
  obtain ⟨_,e,he,_⟩ := h
  obtain ⟨_,a,b,_,ha,hb,_⟩ := g
  norm_num at he hb
  have hbe : b < e := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hb₁ : 1 < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    rw [one_pow] at this
    omega
  have := Nat.pow_le_pow_left (show b+1 ≤ e by omega) 2
  linarith only [this,he,hb,ha,hb₁]

/-- A first and a middle occurrence of the same square suffice. No
coprimality and no third progression are needed for this bound. -/
theorem common_lower (h : Row x y z D) (g : Row r x s M) :
    16*(x-2)^2*(x-1) ≤ (max D M)^2 := by
  have hx : 1 < x := by
    obtain ⟨hr,hm,h₁,_⟩ := g
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have hpos : 0 < r^2 := by positivity
    rw [one_pow] at this
    omega
  obtain ⟨c,hc⟩ := extract_start h
  obtain ⟨d,hd⟩ := extract_middle g
  by_cases h₂ : 2 ≤ c
  · calc
      _ ≤ 16*x^2*x := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.sub_le x 2) 2)) (Nat.sub_le _ _)
      _ = 8*2*x^3 := by ring
      _ ≤ 8*c*x^3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ D^2 := (outer_floor hc).le
      _ ≤ _ := Nat.pow_le_pow_left (le_max_left _ _) _
  have hd₂ : 2 ≤ d := by
    by_contra! h₁
    have := hc.1
    have := hd.1
    obtain rfl : c = 1 := by omega
    obtain rfl : d = 1 := by omega
    exact exclude_units hx hc hd
  have hm := inner_floor hd hd₂
  rw [show x+(x-2) = 2*(x-1) by omega] at hm
  exact le_trans (by linarith only [hm] : 16*(x-2)^2*(x-1) ≤ M^2)
    (Nat.pow_le_pow_left (le_max_right _ _) _)

end ProgressionGap.Roles
