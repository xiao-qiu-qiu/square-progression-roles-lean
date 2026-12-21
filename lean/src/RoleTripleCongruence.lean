import RoleTripleDefs

/-! # Transfer of an exact gcd along congruent Pell solutions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquareRoles

private theorem transfer {X Y A B W : ℤ} (hx : X ≡ A [ZMOD W]) (hy : Y ≡ B [ZMOD W])
    (bound : ∀ z : ℤ, z ∣ X → z ∣ Y → z ∣ W) :
    Nat.gcd X.natAbs Y.natAbs ∣ Nat.gcd A.natAbs B.natAbs := by
  let g := Nat.gcd X.natAbs Y.natAbs
  have h1 : (g : ℤ) ∣ X := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have h2 : (g : ℤ) ∣ Y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hw := bound g h1 h2
  exact Nat.dvd_gcd (Int.natCast_dvd.mp ((hx.of_dvd hw).dvd_iff.mp h1))
    (Int.natCast_dvd.mp ((hy.of_dvd hw).dvd_iff.mp h2))

theorem exact_gcd {X Y A B M W : ℤ} (hx : X ≡ A [ZMOD W]) (hy : Y ≡ B [ZMOD W])
    (hw : M ∣ W) (h : ∀ z : ℤ, z ∣ X → z ∣ Y → z ∣ M)
    (h' : ∀ z : ℤ, z ∣ A → z ∣ B → z ∣ M) :
    Nat.gcd X.natAbs Y.natAbs = Nat.gcd A.natAbs B.natAbs := by
  apply Nat.dvd_antisymm
  · exact transfer hx hy (fun z a1 b1 => (h z a1 b1).trans hw)
  · exact transfer hx.symm hy.symm (fun z a1 b1 => (h' z a1 b1).trans hw)

theorem seed_residues {p q W M : ℤ} (hp : p ≡ 3 [ZMOD 4*W]) (hq : q ≡ 2 [ZMOD 4*W])
    (hm : mid4 p q = 4*M) :
    anchor p q ≡ 51833 [ZMOD W] ∧ rise p q ≡ 12091389336 [ZMOD W] ∧
      M ≡ 821888400 [ZMOD W] ∧ fall p q ≡ 97376664 [ZMOD W] := by
  have hv : v p q ≡ v 3 2 [ZMOD 4*W] := (hp.mul_left 17).add (hq.mul_left 3)
  have hl : l p q ≡ l 3 2 [ZMOD 4*W] := (hp.mul_left 3).add (hq.mul_left 34)
  have ha : a p q ≡ a 3 2 [ZMOD 4*W] := (hp.mul_left 20).add hv
  have hb : b p q ≡ b 3 2 [ZMOD 4*W] := (hp.mul hv).add_right 10
  have hc : c p q ≡ c 3 2 [ZMOD 4*W] :=
    ((hq.mul_left 2).mul (hl.add_right 13)).sub (hl.sub_right 13)
  have hd : d p q ≡ d 3 2 [ZMOD 4*W] :=
    ((hq.mul_left 2).mul (hl.sub_right 13)).add (hl.add_right 13)
  have he : e p q ≡ e 3 2 [ZMOD 4*W] := (hp.mul_left 20).sub hv
  have hf : f p q ≡ f 3 2 [ZMOD 4*W] := (hp.mul hv).sub_right 10
  have hx : anchor p q ≡ anchor 3 2 [ZMOD 4*W] :=
    (((hp.pow 2).mul_left 2).sub_right 1).mul ((hv.pow 2).sub_right 200)
  have hr : rise p q ≡ rise 3 2 [ZMOD 4*W] :=
    ((((ha.mul_left 4).mul hb).mul (ha.add hb))).mul (ha.add (hb.mul_left 2))
  have hmid : mid4 p q ≡ mid4 3 2 [ZMOD 4*W] :=
    (((hc.mul hd).mul (hd.sub hc))).mul (hd.add hc)
  have hend : fall p q ≡ fall 3 2 [ZMOD 4*W] :=
    ((((he.mul_left 4).mul hf).mul (he.sub hf))).mul (he.sub (hf.mul_left 2))
  rw [hm, show mid4 3 2 = 4*821888400 by decide] at hmid
  rw [show anchor 3 2 = 51833 by decide] at hx
  rw [show rise 3 2 = 12091389336 by decide] at hr
  rw [show fall 3 2 = 97376664 by decide] at hend
  exact ⟨hx.of_mul_left 4, hr.of_mul_left 4, Int.ModEq.mul_left_cancel' (by decide : (4:ℤ) ≠ 0) hmid,
    hend.of_mul_left 4⟩

end SquareRoles
