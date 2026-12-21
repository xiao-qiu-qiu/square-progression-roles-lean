import RoleTripleDefs

/-!
# Three square progressions from a single Pell solution

Bounding all three gaps by the same four-factor estimate gives a uniform
fourth-power bound in terms of the marked square root.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquareRoles

private theorem pell_window {p q : ℤ} (hq : 1000 ≤ q) (hp : p > q)
    (pell : p^2 - 2*q^2 = 1) : 2*p ≤ 3*q ∧ 7*q ≤ 5*p := by
  constructor
  · apply le_of_sq_le_sq _ (by omega)
    nlinarith only [pell, hq, sq_nonneg (q - 2)]
  · apply le_of_sq_le_sq _ (by omega)
    nlinarith only [pell, sq_nonneg q]

private theorem first_norm (p q : ℤ) :
    anchor p q = 2*b p q ^ 2 - a p q ^ 2 := by
  unfold anchor a b
  ring

private theorem last_norm (p q : ℤ) :
    anchor p q = 2*f p q ^ 2 - (-e p q) ^ 2 := by
  unfold anchor e f
  ring

/-- The two coordinates in the definitions are twice the Gaussian coordinates. -/
private theorem gaussian_coordinates {p q : ℤ} (pell : p^2 - 2*q^2 = 1)
    (hp : p ≡ 3 [ZMOD 4]) (hq : q ≡ 2 [ZMOD 4]) :
    ∃ A B : ℤ, anchor p q = A^2 + B^2 ∧
      mid4 p q = 4 * (4*(B-A)*A*B*(B+A)) ∧
      A+B = 2*(p*v p q) - 21 ∧ B-A = 3*p + 8*q := by
  have hl : l p q ≡ 77 [ZMOD 4] := (hp.mul_left 3).add (hq.mul_left 34)
  have halves : ∃ A B : ℤ, c p q = 2*A ∧ d p q = 2*B := by
    refine ⟨c p q / 2, d p q / 2, ?_⟩
    unfold Int.ModEq at hl
    simp only [c, d, mul_assoc]
    omega
  obtain ⟨A, B, hc, hd⟩ := halves
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · have hL : l p q ^ 2 + 169 = 2*(v p q ^ 2 - 200) := by
      unfold l v
      linear_combination -569 * pell
    have hnorm : c p q ^ 2 + d p q ^ 2 = 4*anchor p q := by
      calc
        _ = 2*(4*q^2 + 1)*(l p q ^ 2 + 169) := by unfold c d; ring
        _ = _ := by
          rw [hL, show 4*q^2 + 1 = 2*p^2 - 1 by linarith only [pell]]
          unfold anchor
          ring
    rw [hc, hd] at hnorm
    linarith only [hnorm]
  · rw [mid4, hc, hd]
    ring
  · have hsum : c p q + d p q = 4*(p*v p q) - 42 := by
      unfold c d l v
      linear_combination -68 * pell
    omega
  · have hdiff : d p q - c p q = 2*(3*p + 8*q) := by
      unfold c d l
      ring
    omega

/-- The first gap uses the positive sign of the small coordinate. Negating
it gives the negative of the last gap, with the two roots in reverse order. -/
private theorem real_squares {x g : ℤ} (m n : ℤ) (hx : x = 2*n^2 - m^2)
    (hg : g = 4*m*n*(m+n)*(m+2*n)) :
    ∃ y z : ℕ, x^2 + g = (y : ℤ)^2 ∧ (y : ℤ)^2 + g = (z : ℤ)^2 := by
  let C := m^2 + 2*n^2
  let E := 2*m*n
  refine ⟨(C+E).natAbs, (C+2*E).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, C, E, hx, hg]
  constructor <;> ring

private theorem middle_squares {x g : ℤ} (A B : ℤ) (hx : x = A^2 + B^2)
    (hg : g = 4*(B-A)*A*B*(B+A)) :
    ∃ r s : ℕ, (r : ℤ)^2 + g = x^2 ∧ x^2 + g = (s : ℤ)^2 := by
  let C := 2*A*B
  let E := B^2 - A^2
  refine ⟨(C-E).natAbs, (C+E).natAbs, ?_⟩
  simp only [Int.natCast_natAbs, sq_abs, C, E, hx, hg]
  constructor <;> ring

/-- In each gap one factor is linear and the other three are quadratic. -/
private theorem gap_bounds {p i j k t : ℤ} (hp : 0 ≤ p)
    (hi : 2 ≤ i ∧ 5*i ≤ 196*p) (hj : 2 ≤ j ∧ 5*j ≤ 96*p^2)
    (hk : 2 ≤ k ∧ 5*k ≤ 96*p^2) (ht : 2 ≤ t ∧ 5*t ≤ 192*p^2) :
    24 < 4*i*j*k*t ∧ 4*i*j*k*t ≤ 2220000*p^7 := by
  have hi0 : 0 ≤ i := by omega
  have hj0 : 0 ≤ j := by omega
  have hk0 : 0 ≤ k := by omega
  have ht0 : 0 ≤ t := by omega
  constructor
  · calc
      24 < (4:ℤ)*2*2*2*2 := by norm_num
      _ ≤ _ := by gcongr <;> omega
  · have h : 4*(5*i)*(5*j)*(5*k)*(5*t) ≤
        4*(196*p)*(96*p^2)*(96*p^2)*(192*p^2) := by
      gcongr 4 * ?_ * ?_ * ?_ * ?_ <;> omega
    linarith only [h, show 0 ≤ p^7 by positivity]

private theorem estimates {p q A B : ℤ} (hq : 1000 ≤ q) (hp : p > q)
    (pell : p^2 - 2*q^2 = 1)
    (hsum : A+B = 2*(p*v p q) - 21) (hdiff : B-A = 3*p + 8*q) :
    720*p^4 ≤ anchor p q ∧
    (24 < rise p q ∧ rise p q ≤ 2220000*p^7) ∧
    (24 < 4*(B-A)*A*B*(B+A) ∧ 4*(B-A)*A*B*(B+A) ≤ 2220000*p^7) ∧
    (24 < fall p q ∧ fall p q ≤ 2220000*p^7) := by
  obtain ⟨hlo, hhi⟩ := pell_window hq hp pell
  have hp0 : 0 ≤ p := by omega
  have hsq : 1000*p ≤ p^2 := by nlinarith only [hp0, show 1000 ≤ p by omega]
  have hvlo : 19*p ≤ v p q := by unfold v; omega
  have hvhi : 7*v p q ≤ 134*p := by unfold v; omega
  have hlu : 19*p^2 ≤ p*v p q := by
    nlinarith only [mul_le_mul_of_nonneg_left hvlo hp0]
  have hhu : 7*(p*v p q) ≤ 134*p^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hvhi hp0]
  have ha : a p q = 20*p + v p q := rfl
  have hb : b p q = p*v p q + 10 := rfl
  have he : e p q = 20*p - v p q := rfl
  have hf : f p q = p*v p q - 10 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hA := pow_le_pow_left₀ (by omega : 0 ≤ a p q) (show a p q ≤ 40*p by omega) 2
    have hB := pow_le_pow_left₀ (by positivity : 0 ≤ 19*p^2) (show 19*p^2 ≤ b p q by omega) 2
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 1000*p) hsq 2
    rw [first_norm]
    nlinarith only [hA, hB, h4, sq_nonneg p]
  · unfold rise
    apply gap_bounds hp0 <;> omega
  · apply gap_bounds hp0 <;> omega
  · have hfall : fall p q = 4*e p q*f p q*(f p q-e p q)*(2*f p q-e p q) := by
      unfold fall
      ring
    rw [hfall]
    apply gap_bounds hp0 <;> omega

private theorem scale_bounds {p q x g : ℤ} (hq : 1000 ≤ q) (hp : p > q)
    (hx : 720*p^4 ≤ x) (hg : 0 ≤ g) (hupper : g ≤ 2220000*p^7) :
    q ≤ x ∧ 2*g < x^2 ∧ g^4 ≤ 250000*x^7 := by
  have hp1 : 1000 ≤ p := by omega
  have hp0 : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h4 : p ≤ p^4 := le_self_pow₀ (by omega) (by decide)
    omega
  · calc
      2*g ≤ 2*(2220000*p^7) := by omega
      _ < (720*p^4)^2 := by
        have h7 : 0 < p^7 := by positivity
        nlinarith only [h7, mul_le_mul_of_nonneg_right hp1 h7.le]
      _ ≤ x^2 := pow_le_pow_left₀ (by positivity) hx 2
  · calc
      g^4 ≤ (2220000*p^7)^4 := pow_le_pow_left₀ hg hupper 4
      _ ≤ 250000*(720*p^4)^7 := by
        nlinarith only [show 0 ≤ p^28 by positivity]
      _ ≤ 250000*x^7 := by gcongr

/-- Explicit coefficient for a marked square in all three positions. -/
theorem shape_explicit (p q : ℤ) (hq : 1000 ≤ q) (hp : p > q)
    (pell : p^2 - 2*q^2 = 1) (hpm : p ≡ 3 [ZMOD 4]) (hqm : q ≡ 2 [ZMOD 4]) :
    ∃ x y z r s u v D M F : ℕ,
      q ≤ (x : ℤ) ∧ (x : ℤ) = anchor p q ∧ (D : ℤ) = rise p q ∧
      mid4 p q = 4*(M : ℤ) ∧ (F : ℤ) = fall p q ∧
      0 < r ∧ 0 < u ∧ 24 < D ∧ 24 < M ∧ 24 < F ∧
      x^2 + D = y^2 ∧ y^2 + D = z^2 ∧
      r^2 + M = x^2 ∧ x^2 + M = s^2 ∧
      u^2 + F = v^2 ∧ v^2 + F = x^2 ∧
      (max (max D M) F)^4 ≤ 250000*x^7 := by
  obtain ⟨A, B, hxAB, hmid, hsum, hdiff⟩ := gaussian_coordinates pell hpm hqm
  let m := 4*(B-A)*A*B*(B+A)
  change mid4 p q = 4*m at hmid
  obtain ⟨hx, hd, hm, hf⟩ := estimates hq hp pell hsum hdiff
  change 24 < m ∧ m ≤ 2220000*p^7 at hm
  let G := max (max (rise p q) m) (fall p q)
  have hmG : m ≤ G := (le_max_right _ _).trans (le_max_left _ _)
  have hfG : fall p q ≤ G := le_max_right _ _
  obtain ⟨hqx, hsmall, hbound⟩ := scale_bounds hq hp hx (g := G) (by omega)
    (max_le (max_le hd.2 hm.2) hf.2)
  obtain ⟨y, z, hy, hz⟩ := real_squares (a p q) (b p q) (first_norm p q) (g := rise p q) rfl
  obtain ⟨r, s, hr, hs⟩ := middle_squares A B hxAB (g := m) rfl
  obtain ⟨v, u, hv', hu'⟩ := real_squares (-e p q) (f p q) (last_norm p q)
    (g := -fall p q) (by unfold fall; ring)
  have hu : (u : ℤ)^2 + fall p q = (v : ℤ)^2 := by linarith only [hu']
  have hv : (v : ℤ)^2 + fall p q = anchor p q ^ 2 := by linarith only [hv']
  -- Both lower roots are nonzero since even two maximal gaps fit below the square.
  have pos (n : ℕ) (hn : anchor p q ^ 2 ≤ (n : ℤ)^2 + 2*G) : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn0
    rw [hn0] at hn
    norm_num at hn
    exact (not_le_of_gt hsmall) hn
  have hr0 := pos r (by linarith only [hr, hmG, hm.1])
  have hu0 := pos u (by linarith only [hu, hv, hfG])
  let x := (anchor p q).toNat
  let D := (rise p q).toNat
  let M := m.toNat
  let F := (fall p q).toNat
  have castX : (x : ℤ) = anchor p q := Int.toNat_of_nonneg (by omega)
  have castD : (D : ℤ) = rise p q := Int.toNat_of_nonneg (by omega)
  have castM : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have castF : (F : ℤ) = fall p q := Int.toNat_of_nonneg (by omega)
  refine ⟨x, y, z, r, s, u, v, D, M, F, by omega, castX, castD, ?_, castF, hr0, hu0, ?_⟩
  · rw [castM]
    exact hmid
  · zify
    rw [castX, castD, castM, castF]
    exact ⟨hd.1, hm.1, hf.1, hy, hz, hr, hs, hu, hv, hbound⟩

/-- A single positive constant controls the three gaps for every admissible Pell pair. -/
theorem shape :
    ∃ K : ℕ, 0 < K ∧ ∀ p q : ℤ, 1000 ≤ q → p > q → p^2 - 2*q^2 = 1 →
      p ≡ 3 [ZMOD 4] → q ≡ 2 [ZMOD 4] →
      ∃ x y z r s u v D M F : ℕ,
        q ≤ (x : ℤ) ∧ (x : ℤ) = anchor p q ∧ (D : ℤ) = rise p q ∧
        mid4 p q = 4*(M : ℤ) ∧ (F : ℤ) = fall p q ∧
        0 < r ∧ 0 < u ∧ 24 < D ∧ 24 < M ∧ 24 < F ∧
        x^2 + D = y^2 ∧ y^2 + D = z^2 ∧
        r^2 + M = x^2 ∧ x^2 + M = s^2 ∧
        u^2 + F = v^2 ∧ v^2 + F = x^2 ∧
        (max (max D M) F)^4 ≤ K*x^7 :=
  ⟨250000, by decide, shape_explicit⟩

end SquareRoles
