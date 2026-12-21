import PowerfulProgression

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace ProgressionGap.Roles

open PowerfulProgression

variable {x y z r s D M c d : ℕ}

/-- An increasing progression of squares, with no coprimality assumption. -/
def Row (x y z D : ℕ) : Prop :=
  0 < x ∧ 0 < D ∧ x^2 + D = y^2 ∧ y^2 + D = z^2

def Rising (x c D : ℕ) : Prop :=
  0 < c ∧ ∃ e, e^2 = 2*c*(x+c) ∧ D = e*(2*(x+2*c)+3*e)

def Central (x d M : ℕ) : Prop :=
  0 < d ∧ ∃ a b, b < a ∧ a+d = x ∧ b^2 = d*(x+a) ∧ M = 2*a*b

/-- The square x² occurs first, in the middle, and last, respectively. -/
def AllThree (x D M F : ℕ) : Prop :=
  (∃ y z : ℕ, PrimitiveAP (x^2) (y^2) (z^2) D) ∧
  (∃ r s : ℕ, PrimitiveAP (r^2) (x^2) (s^2) M) ∧
  (∃ a b : ℕ, PrimitiveAP (a^2) (b^2) (x^2) F)

theorem row_of_primitive (h : PrimitiveAP (x^2) (y^2) (z^2) D) : Row x y z D :=
  ⟨Nat.pos_of_mul_pos_left (by rw [← sq]; exact h.1),h.2.1,h.2.2.1,h.2.2.2.1⟩

private theorem parity (x : ℕ) : x^2 % 2 = x % 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (show 0 < 2 by decide)
  interval_cases x % 2 <;> decide

theorem coordinates (h : Row x y z D) :
    ∃ a b : ℕ, 0 < b ∧ b < a ∧ x+b = a ∧ z = a+b ∧
      y^2 = a^2+b^2 ∧ D = 2*a*b := by
  obtain ⟨hx,hd,h₁,h₂⟩ := h
  have hxz : x < z := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hp := parity x
  have hq := parity z
  let b := (z-x)/2
  have hb : z = x+b+b := by unfold b; omega
  refine ⟨x+b,b,by omega,by omega,rfl,hb,?_,?_⟩
  · rw [hb] at h₂
    linarith only [h₁,h₂]
  · rw [hb] at h₂
    linarith only [h₁,h₂]

theorem extract_start (h : Row x y z D) : ∃ c, Rising x c D := by
  obtain ⟨a,b,hb,hba,hx,_,hy,hD⟩ := coordinates h
  have hay : a < y := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have hpos : 0 < b^2 := by positivity
    omega
  have hyb : y < a+b := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    linarith only [this,hy,show 0 < a*b from Nat.mul_pos (by omega) hb]
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hay.le
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show c ≤ b by omega)
  refine ⟨c,by omega,e,?_,?_⟩
  · rw [hc,← hx,he] at hy
    linarith only [hy]
  · rw [hc,← hx,he] at hy
    rw [hD,← hx,he]
    linarith only [hy]

theorem extract_middle (h : Row r x s M) : ∃ d, Central x d M := by
  obtain ⟨a,b,hb,hba,_,_,hx,hM⟩ := coordinates h
  have hax : a < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have hpos : 0 < b^2 := by positivity
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hax.le
  refine ⟨d,by omega,a,b,hba,hd.symm,?_,hM⟩
  rw [hd] at hx ⊢
  linarith only [hx]

end ProgressionGap.Roles
