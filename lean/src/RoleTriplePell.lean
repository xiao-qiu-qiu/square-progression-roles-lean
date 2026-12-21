import Mathlib

/-! # Unbounded Pell solutions in the congruence class of (3,2) -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquareRoles.Orbit

def term : ℕ → ℤ × ℤ
  | 0 => (3,2)
  | j+1 => (3*(term j).1 + 4*(term j).2, 2*(term j).1 + 3*(term j).2)

theorem norm (j : ℕ) : (term j).1^2 - 2*(term j).2^2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [term]
    dsimp
    linear_combination ih

theorem growth (j : ℕ) : (j:ℤ)+2 ≤ (term j).2 ∧ (term j).2 < (term j).1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [term]
    dsimp
    omega

variable {m i j : ℕ}

def residue (m j : ℕ) : ZMod m × ZMod m := ((term j).1, (term j).2)

theorem step (m j : ℕ) : residue m (j+1) =
    (3*(residue m j).1 + 4*(residue m j).2, 2*(residue m j).1 + 3*(residue m j).2) := by
  simp [residue, term]

theorem retreat (h : residue m (i+1) = residue m (j+1)) : residue m i = residue m j := by
  rw [step, step, Prod.mk.injEq] at h
  apply Prod.ext
  · linear_combination 3*h.1 - 4*h.2
  · linear_combination 3*h.2 - 2*h.1

theorem reset (h : residue m (i+j) = residue m i) : residue m j = residue m 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.succ_add] at h
    exact ih (retreat h)

theorem period (m : ℕ) [NeZero m] : ∃ k : ℕ, 0 < k ∧ residue m k = residue m 0 := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (residue m)
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨j-i, by omega, reset (i:=i) ?_⟩
    rwa [Nat.add_sub_of_le h.le, eq_comm]
  refine ⟨i-j, by omega, reset (i:=j) ?_⟩
  rwa [Nat.add_sub_of_le h.le]

theorem shift (h : residue m j = residue m 0) (i : ℕ) : residue m (j+i) = residue m i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [← Nat.add_assoc, step, step m i, ih]

theorem returns (h : residue m j = residue m 0) (i : ℕ) :
    residue m (i*j) = residue m 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_mul, add_comm, shift h, ih]

theorem large (W : ℤ) (hw : 0 < W) (N : ℕ) :
    ∃ p q : ℤ, (N:ℤ) ≤ q ∧ q < p ∧ p^2 - 2*q^2 = 1 ∧
      p ≡ 3 [ZMOD W] ∧ q ≡ 2 [ZMOD W] := by
  let m := W.toNat
  have hm : (m:ℤ) = W := Int.toNat_of_nonneg hw.le
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨j,hj,h⟩ := period m
  have hr := returns h N
  have hp := congrArg Prod.fst hr
  have hq := congrArg Prod.snd hr
  change (((term (N*j)).1 : ℤ) : ZMod m) = ((3:ℤ) : ZMod m) at hp
  change (((term (N*j)).2 : ℤ) : ZMod m) = ((2:ℤ) : ZMod m) at hq
  rw [ZMod.intCast_eq_intCast_iff, hm] at hp hq
  have hg := growth (N*j)
  have hn := Nat.le_mul_of_pos_right N hj
  exact ⟨_,_,show (N:ℤ) ≤ (term (N*j)).2 by omega,hg.2,norm _,hp,hq⟩

end SquareRoles.Orbit
