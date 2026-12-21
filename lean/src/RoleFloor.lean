import RolesLower

/-!
A strict lower bound for three actual progressions through a marked square.
The two outer heights are 2(x+c), and the middle height is x+A. Each is
a square or twice a square. In a sufficiently short window, one of these
two forms would have to occur at two different heights.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace SquareRoles

open ProgressionGap.Roles

variable {x y z r s a b D M F : ℕ}

private def Height (H : ℕ) : Prop :=
  ∃ k u : ℕ, 0 < k ∧ k ≤ 2 ∧ H = k * u^2

/-- For each role the product of the height and the defect is a square.
Their gcd divides two, even when the defect itself is even. -/
private theorem height_form {H d e : ℕ} (hd : 0 < d) (hc : x.Coprime e)
    (hs : e^2 = d * H) (hshape : H = 2 * (x + d) ∨ H + d = 2 * x) :
    Height H := by
  let g := Nat.gcd d H
  have hg : 0 < g := Nat.gcd_pos_of_pos_left H hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d H
  have hgH : g ∣ H := Nat.gcd_dvd_right d H
  have hgx : g.Coprime x := by
    apply (hc.pow_right 2).symm.of_dvd_left
    rw [hs]
    exact dvd_mul_of_dvd_left hgd H
  have hg2 : g ∣ 2 := by
    apply hgx.dvd_of_dvd_mul_right
    rcases hshape with h | h
    · rw [h, Nat.mul_add] at hgH
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hgd 2)).mp hgH
    · rw [← h]
      exact dvd_add hgH hgd
  obtain ⟨p, q, hpq, hp, hq⟩ := Nat.exists_coprime d H
  have hprod : e^2 = g^2 * (q * p) := by
    calc
      e^2 = d * H := hs
      _ = (p * g) * (q * g) := congrArg₂ (· * ·) hp hq
      _ = _ := by ring
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g^2 ∣ e^2 from ⟨q * p, hprod⟩)
  rw [ht, mul_pow] at hprod
  have hsquare : q * p = t^2 := mul_left_cancel₀ (pow_ne_zero 2 hg.ne') hprod.symm
  have hunit : IsUnit (gcd q p) := by
    rw [gcd_eq_nat_gcd, hpq.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow hunit hsquare
  refine ⟨g, u, hg, Nat.le_of_dvd (by decide) hg2, ?_⟩
  exact hq.trans (by rw [hu, Nat.mul_comm])

/-- A window [L,L+w] with w² < 4L contains at most one k times a square
for each fixed positive integer k. -/
private theorem one_per_multiplier {L w k u v : ℕ} (hw : w^2 < 4 * L) (hk : 0 < k)
    (hlo : L ≤ k * u^2) (hhi : k * v^2 ≤ L + w) : k * v^2 ≤ k * u^2 := by
  by_cases h : v ≤ u
  · exact Nat.mul_le_mul_left k (Nat.pow_le_pow_left h 2)
  have hnext : k * (u + 1)^2 ≤ L + w :=
    (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega : u + 1 ≤ v) 2)).trans hhi
  have hgap : k * (2 * u) ≤ w := by linarith only [hlo, hnext, hk]
  apply False.elim (hw.not_ge ?_)
  calc
    4 * L ≤ 4 * (k * u^2) := Nat.mul_le_mul_left 4 hlo
    _ ≤ 4 * (k * u^2 * k) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ hk)
    _ = (k * (2 * u))^2 := by ring
    _ ≤ w^2 := Nat.pow_le_pow_left hgap 2

private theorem equal_outer_heights {L H J w : ℕ}
    (hL : Height L) (hH : Height H) (hJ : Height J)
    (h₁ : L < H) (h₂ : L < J) (h₃ : H ≤ L + w) (h₄ : J ≤ L + w)
    (hw : w^2 < 4 * L) : H = J := by
  obtain ⟨k, u, hk, hk', rfl⟩ := hL
  obtain ⟨i, v, hi, hi', rfl⟩ := hH
  obtain ⟨j, t, hj, hj', rfl⟩ := hJ
  have hki : k ≠ i := by
    rintro rfl
    exact h₁.not_ge (one_per_multiplier hw hk le_rfl h₃)
  have hkj : k ≠ j := by
    rintro rfl
    exact h₂.not_ge (one_per_multiplier hw hk le_rfl h₄)
  have hij : i = j := by omega
  subst j
  exact le_antisymm (one_per_multiplier hw hi h₂.le h₃) (one_per_multiplier hw hi h₁.le h₄)

private theorem small_defect {q : ℕ} (h : q * x^3 < D^2) (hD : D^4 ≤ x^7) :
    q^2 < x := by
  by_contra! hle
  apply hD.not_gt
  calc
    x^7 = x * (x^3)^2 := by ring
    _ ≤ q^2 * (x^3)^2 := Nat.mul_le_mul_right _ hle
    _ = (q * x^3)^2 := (mul_pow ..).symm
    _ < (D^2)^2 := Nat.pow_lt_pow_left h (by decide)
    _ = D^4 := by ring

private theorem narrow_window {c d A : ℕ} (hc : c^2 < x) (hd : (3 * d)^2 < x)
    (hA : x < 2 * A) : (2 * c + d)^2 < 4 * (x + A) := by
  linarith only [two_mul_le_add_sq c (2 * d), hc, hd, hA, Nat.zero_le x]

/-- The first row gives a height above 2x and also fixes the sign of e. -/
private theorem first_data (h : Row x y z D) :
    ∃ c e : ℕ, 0 < c ∧ e^2 = c * (2 * (x + c)) ∧ y = x + 2 * c + e ∧
      e ∣ D ∧ c * x^3 < D^2 := by
  obtain ⟨c, hc⟩ := extract_start h
  have hlower := outer_floor hc
  obtain ⟨hc, e, he, hD⟩ := hc
  refine ⟨c, e, hc, by rw [he]; ring, ?_, ⟨_, hD⟩, ?_⟩
  · apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    linarith only [h.2.2.1, he, hD]
  · linarith only [hlower, Nat.zero_le (c * x^3)]

/-- The last row is handled directly, including the full range a > 0.
Here e = b-a, and 2(2a+e)² - x² = a(7a+4e). -/
private theorem last_data (h : Row a b x F) :
    ∃ f e : ℕ, 0 < f ∧ e^2 = f * (2 * (x + f)) ∧ b + e = x + 2 * f ∧
      e ∣ F ∧ f * x^3 < F^2 := by
  obtain ⟨u, v, hv, _, hau, hx, hb, hF⟩ := coordinates h
  have hub : u < b := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [hb]
    exact Nat.lt_add_of_pos_right (pow_pos hv 2)
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hub.le
  have hfpos : 0 < f := by omega
  let e := v + f
  rw [hf] at hb
  have he : e^2 = f * (2 * (x + f)) := by
    unfold e
    rw [hx]
    linarith only [hb]
  have hFe : F = e * (2 * a + e) := by
    unfold e
    rw [hF, ← hau]
    rw [← hau] at hb
    linarith only [hb]
  refine ⟨f, e, hfpos, he, by unfold e; omega, ⟨_, hFe⟩, ?_⟩
  have ha := h.1
  have hs : x^2 < 2 * (2 * a + e)^2 := by
    linarith only [h.2.2.1, h.2.2.2, hFe, show 0 < a * (7 * a + 4 * e) by positivity]
  calc
    f * x^3 = f * x * x^2 := by ring
    _ ≤ f * (x + f) * x^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left f (by omega))
    _ < f * (x + f) * (2 * (2 * a + e)^2) :=
      Nat.mul_lt_mul_of_pos_left hs (by positivity)
    _ = F^2 := by rw [hFe, mul_pow, he]; ring

/-- For the middle row, A²+B²=x² and B<A imply 2A²>x² and 2A>x.
Keeping the factor three in the defect bound gives a common short window. -/
private theorem middle_data (h : Row r x s M) (hcop : x.Coprime M) :
    ∃ A d : ℕ, A + d = x ∧ x < 2 * A ∧ Height (x + A) ∧ 3 * d * x^3 < M^2 := by
  obtain ⟨d, hd, A, B, hBA, hA, hB, hM⟩ := extract_middle h
  have hpy : A^2 + B^2 = x^2 := by rw [hB, ← hA]; ring
  have hsq : x^2 < 2 * A^2 := by
    have := Nat.pow_lt_pow_left hBA (by decide : 2 ≠ 0)
    omega
  have hlarge : x < 2 * A := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hsq, Nat.zero_le (A^2)]
  have hc : x.Coprime B := hcop.of_dvd_right (by rw [hM]; exact dvd_mul_left _ _)
  refine ⟨A, d, hA, hlarge, height_form hd hc hB (Or.inr (by omega)), ?_⟩
  calc
    3 * d * x^3 = x^2 * (d * (3 * x)) := by ring
    _ ≤ 2 * A^2 * (d * (3 * x)) := Nat.mul_le_mul_right _ hsq.le
    _ < 2 * A^2 * (d * (2 * (x + A))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) hd)
        (by have : 0 < A := by omega
            positivity)
    _ = M^2 := by rw [hM, mul_pow, hB]; ring

private theorem square_mod_five (n : ℕ) :
    n^2 % 5 = 0 ∨ n^2 % 5 = 1 ∨ n^2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt n (by decide : 0 < 5)
  interval_cases n % 5 <;> decide

/-- Every nonconstant arithmetic progression of squares modulo 5
has zero middle term. -/
private theorem row_mod_five (h₁ : x^2 + D = y^2) (h₂ : y^2 + D = z^2) :
    5 ∣ D ∨ 5 ∣ y := by
  have h : 5 ∣ D ∨ 5 ∣ y^2 := by
    have hx := square_mod_five x
    have hy := square_mod_five y
    have hz := square_mod_five z
    omega
  exact h.imp_right fun he => (show Nat.Prime 5 by decide).dvd_of_dvd_pow he

private theorem outer_centres (h : Row x y z D) (g : Row r x s M) (l : Row a b x F)
    (hcop : x.Coprime D) (hDM : ¬ 5 ∣ Nat.gcd D M) (hMF : ¬ 5 ∣ Nat.gcd M F) :
    5 ∣ y ∧ 5 ∣ b ∧ ¬ 5 ∣ D := by
  have hfirst := row_mod_five h.2.2.1 h.2.2.2
  have hm : 5 ∣ M := by
    rcases row_mod_five g.2.2.1 g.2.2.2 with hm | hx
    · exact hm
    have hd : 5 ∣ D := by
      rcases hfirst with hd | hy
      · exact hd
      apply (Nat.dvd_add_right (dvd_pow hx (by decide : 2 ≠ 0))).mp
      rw [h.2.2.1]
      exact dvd_pow hy (by decide)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5) hx hd hcop).elim
  have hd : ¬ 5 ∣ D := fun h5 => hDM (Nat.dvd_gcd h5 hm)
  have hf : ¬ 5 ∣ F := fun h5 => hMF (Nat.dvd_gcd hm h5)
  exact ⟨hfirst.resolve_left hd, (row_mod_five l.2.2.1 l.2.2.2).resolve_left hf, hd⟩

/-- Only the two pairs involving the middle gap need a local condition
at five. The gaps need not be minimal for their respective roles. -/
theorem role_floor_of_mod_five (hx : 0 < x) (hr : 0 < r) (ha : 0 < a)
    (hD : 0 < D) (hM : 0 < M) (hF : 0 < F)
    (hxy : x^2 + D = y^2) (hyz : y^2 + D = z^2)
    (hrx : r^2 + M = x^2) (hxs : x^2 + M = s^2)
    (hab : a^2 + F = b^2) (hbx : b^2 + F = x^2)
    (hcD : x.Coprime D) (hcM : x.Coprime M) (hcF : x.Coprime F)
    (hDM : ¬ 5 ∣ Nat.gcd D M) (hMF : ¬ 5 ∣ Nat.gcd M F) :
    x^7 < (max (max D M) F)^4 := by
  have first : Row x y z D := ⟨hx, hD, hxy, hyz⟩
  have middle : Row r x s M := ⟨hr, hM, hrx, hxs⟩
  have last : Row a b x F := ⟨ha, hF, hab, hbx⟩
  obtain ⟨hy5, hb5, hd5⟩ := outer_centres first middle last hcD hDM hMF
  obtain ⟨c, e, hc, he, hy, heD, hlowD⟩ := first_data first
  obtain ⟨f, t, hf, ht, hb, htF, hlowF⟩ := last_data last
  obtain ⟨A, d, hA, hlarge, hmid, hlowM⟩ := middle_data middle hcM
  have hstart := height_form hc (hcD.of_dvd_right heD) he (Or.inl rfl)
  have hend := height_form hf (hcF.of_dvd_right htF) ht (Or.inl rfl)
  by_contra! hsmall
  have hcs := small_defect hlowD ((Nat.pow_le_pow_left (by omega) 4).trans hsmall)
  have hfs := small_defect hlowF ((Nat.pow_le_pow_left (by omega) 4).trans hsmall)
  have hds := small_defect hlowM ((Nat.pow_le_pow_left (by omega) 4).trans hsmall)
  have hmax : (max c f)^2 < x := by
    rcases le_total c f with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hw := narrow_window hmax hds hlarge
  have heq := equal_outer_heights hmid hstart hend (by omega) (by omega)
    (w := 2 * max c f + d) (by omega) (by omega) hw
  have hcf : c = f := by omega
  subst f
  have het : e = t := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (he.trans ht.symm)
  exact hd5 (dvd_trans (by omega : 5 ∣ e) heD)

/-- Three primitive progressions with pairwise gap gcd 24. The marked
square occurs first, in the middle and last, in that order. -/
theorem role_floor (x y z r s a b D M F : ℕ)
    (hx : 0 < x) (hr : 0 < r) (ha : 0 < a)
    (hD : 0 < D) (hM : 0 < M) (hF : 0 < F)
    (hxy : x^2 + D = y^2) (hyz : y^2 + D = z^2)
    (hrx : r^2 + M = x^2) (hxs : x^2 + M = s^2)
    (hab : a^2 + F = b^2) (hbx : b^2 + F = x^2)
    (cxy : Nat.Coprime (x^2) (y^2)) (_cyz : Nat.Coprime (y^2) (z^2))
    (_cxz : Nat.Coprime (x^2) (z^2)) (_crx : Nat.Coprime (r^2) (x^2))
    (cxs : Nat.Coprime (x^2) (s^2)) (_crs : Nat.Coprime (r^2) (s^2))
    (_cab : Nat.Coprime (a^2) (b^2)) (cbx : Nat.Coprime (b^2) (x^2))
    (_cax : Nat.Coprime (a^2) (x^2))
    (hDM : Nat.gcd D M = 24) (_hDF : Nat.gcd D F = 24) (hMF : Nat.gcd M F = 24) :
    x^7 < (max (max D M) F)^4 := by
  rw [← hxy, Nat.coprime_self_add_right, Nat.coprime_pow_left_iff (by decide : 0 < 2)] at cxy
  rw [← hxs, Nat.coprime_self_add_right, Nat.coprime_pow_left_iff (by decide : 0 < 2)] at cxs
  rw [← hbx, Nat.coprime_self_add_right] at cbx
  have cxF : x.Coprime F := by
    apply (Nat.coprime_pow_left_iff (by decide : 0 < 2) x F).mp
    rw [← hbx, Nat.coprime_add_self_left]
    exact cbx
  exact role_floor_of_mod_five hx hr ha hD hM hF hxy hyz hrx hxs hab hbx cxy cxs cxF
    (by rw [hDM]; decide) (by rw [hMF]; decide)

end SquareRoles
