import RoleTripleOrbit
import RoleShape

/-! # Seven distinct squares, with one occurring in three different positions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000

namespace SquareRoles

private theorem primitive {A B C G : ℕ} (hAB : A+G = B) (hBC : B+G = C)
    (ha : A.Coprime G) (he : 2 ∣ G) :
    A.Coprime B ∧ B.Coprime C ∧ A.Coprime C := by
  have hb : B.Coprime G := hAB ▸ Nat.coprime_add_self_left.mpr ha
  refine ⟨by rwa [← hAB, Nat.coprime_self_add_right],
    by rwa [← hBC, Nat.coprime_self_add_right], ?_⟩
  have hc : A + 2*G = C := by omega
  rw [← hc, Nat.coprime_self_add_right, Nat.coprime_mul_iff_right]
  exact ⟨ha.of_dvd_right he, ha⟩

private theorem even_gap {G F : ℕ} (h : G.gcd F = 24) : 2 ∣ G := by
  have h24 := G.gcd_dvd_left F
  rw [h] at h24
  exact dvd_trans (by decide : 2 ∣ 24) h24

private theorem separated {G F : ℕ} (h : G.gcd F = 24) (hg : 24 < G) :
    G ≠ F ∧ G+G ≠ F := by
  have hn : ¬ G ∣ F := by
    intro he
    have ht := Nat.dvd_gcd (dvd_refl G) he
    rw [h] at ht
    exact hg.not_ge (Nat.le_of_dvd (by decide) ht)
  constructor
  · intro heq
    exact hn (by rw [heq])
  · intro heq
    exact hn (by rw [← heq]; exact dvd_add (dvd_refl G) (dvd_refl G))

private theorem distinct {X Y Z R S U V D M F : ℕ}
    (hd : 24 < D) (hm : 24 < M) (hf : 24 < F)
    (hxy : X + D = Y) (hyz : Y + D = Z)
    (hrx : R + M = X) (hxs : X + M = S)
    (huv : U + F = V) (hvx : V + F = X)
    (hdm : D.gcd M = 24) (hmf : M.gcd F = 24) :
    [X,Y,Z,R,S,U,V].Nodup := by
  obtain ⟨h1,h2⟩ := separated hdm hd
  obtain ⟨h3,h4⟩ := separated ((Nat.gcd_comm F M).trans hmf) hf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true]
  repeat' first | constructor | omega

/-- For arbitrarily large marked roots x, three primitive progressions of
squares meet only at x². Each pair of differences has gcd exactly 24. -/
theorem role_family (N : ℕ) :
    ∃ x y z r s u v D M F : ℕ, N < x ∧ 0 < r ∧ 0 < u ∧
      24 < D ∧ 24 < M ∧ 24 < F ∧
      x^2 + D = y^2 ∧ y^2 + D = z^2 ∧ r^2 + M = x^2 ∧ x^2 + M = s^2 ∧
      u^2 + F = v^2 ∧ v^2 + F = x^2 ∧
      [x^2,y^2,z^2,r^2,s^2,u^2,v^2].Nodup ∧
      Nat.Coprime (x^2) (y^2) ∧ Nat.Coprime (y^2) (z^2) ∧ Nat.Coprime (x^2) (z^2) ∧
      Nat.Coprime (r^2) (x^2) ∧ Nat.Coprime (x^2) (s^2) ∧ Nat.Coprime (r^2) (s^2) ∧
      Nat.Coprime (u^2) (v^2) ∧ Nat.Coprime (v^2) (x^2) ∧ Nat.Coprime (u^2) (x^2) ∧
      Nat.gcd D M = 24 ∧ Nat.gcd D F = 24 ∧ Nat.gcd M F = 24 ∧
      (max (max D M) F)^4 ≤ 250000*x^7 := by
  obtain ⟨p,q,hq,hp,h,hpm,hqm,hg⟩ := frozen (N+1000)
  obtain ⟨x,y,z,r,s,u,v,D,M,F,hqx,hx,hD,hM,hF,hr,hu,hd,hm,hf,
    hxy,hyz,hrx,hxs,huv,hvx,hbound⟩ :=
    shape_explicit p q (by omega) hp h hpm hqm
  have g := hg M hM
  rw [← hx, ← hD, ← hF] at g
  simp only [Int.natAbs_natCast] at g
  obtain ⟨gD,gM,gF,gDM,gDF,gMF⟩ := g
  have cd : (x^2).Coprime D := (Nat.coprime_pow_left_iff (by decide : 0 < 2) x D).mpr gD
  have cm : (r^2).Coprime M := by
    rw [← Nat.coprime_add_self_left, hrx, Nat.coprime_pow_left_iff (by decide : 0 < 2)]
    exact gM
  have cf : (u^2).Coprime F := by
    rw [← Nat.coprime_add_self_left, huv, ← Nat.coprime_add_self_left, hvx,
      Nat.coprime_pow_left_iff (by decide : 0 < 2)]
    exact gF
  obtain ⟨d1,d2,d3⟩ := primitive hxy hyz cd (even_gap gDM)
  obtain ⟨m1,m2,m3⟩ := primitive hrx hxs cm (even_gap gMF)
  obtain ⟨f1,f2,f3⟩ := primitive huv hvx cf (even_gap ((Nat.gcd_comm F M).trans gMF))
  exact ⟨x,y,z,r,s,u,v,D,M,F,by omega,hr,hu,hd,hm,hf,hxy,hyz,hrx,hxs,huv,hvx,
    distinct hd hm hf hxy hyz hrx hxs huv hvx gDM gMF,
    d1,d2,d3,m1,m2,m3,f1,f2,f3,gDM,gDF,gMF,hbound⟩

end SquareRoles
