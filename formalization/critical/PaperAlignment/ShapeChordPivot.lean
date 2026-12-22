import PaperAlignment.ShapeChordScalar

/-! Initial mass centering on the rectangular noise and kinetic box. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges
open Tangent.Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x g K C a b : ℝ} {H : E}
set_option maxHeartbeats 320000

theorem box_width (hg : 0 < g) (hu : g ≤ 1/100) (hK : 0 ≤ K) (hb : |b| ≤ K*(g^2)^2) :
    |b/g| ≤ K*g^2/100 := by
  rw [abs_div,abs_of_pos hg,div_le_iff₀ hg]
  refine hb.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K*g^3)]

theorem box_tiny (hx : 100 ≤ x) (hK : K ≤ x) (hg : g^2*x^100 ≤ 64) :
    K*g^2 ≤ x^(-81:ℤ) := by
  have hp : 0 < x := by linarith only [hx]
  have hw : 1 ≤ x := by linarith only [hx]
  have h₁ : 64*x ≤ x^19 := by
    refine le_trans ?_ (pow_le_pow_right₀ hw (by decide : 2 ≤ 19))
    linarith only [mul_le_mul_of_nonneg_right hx hp.le,hp]
  have h₂ : K*g^2*x^100 ≤ x^19 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
      (by positivity : 0 ≤ x^100)).trans (by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hg hp.le).trans (by rwa [mul_comm]))
  apply le_of_mul_le_mul_right _ (show 0 < x^100 by positivity)
  rw [show (x^100:ℝ) = x^((100:ℕ):ℤ) by rw [zpow_natCast],← zpow_add₀ hp.ne']
  simpa only [zpow_natCast] using h₂

theorem box_center (r : Row E) (hx : 100 ≤ x) (hg : 0 < g) (hu : g ≤ 1/100)
    (hK : 0 ≤ K) (hk : K ≤ x) (hN : g^2*x^100 ≤ 64)
    (hb : |b| ≤ K*(g^2)^2) (hH : ‖H‖ ≤ K/200*g^2)
    (hp : |r (0,1,0,0)+1| ≤ 1/20)
    (hn : |r (0,0,g,0)| ≤ 1/20) (hz : |r (0,0,0,H)| ≤ 1/20*‖H‖)
    (hs : |r (1,0,0,0)| ≤ 3*x^(-81:ℤ))
    (hm : r (1,a,b,H) = 0) : |a| ≤ x^(-79:ℤ) := by
  have hx' : 0 < x := by linarith only [hx]
  have ht := box_tiny hx hk hN
  have hw := box_width hg hu hK hb
  have hh : x^(-81:ℤ) * 100 ≤ x^(-79:ℤ) := by
    have hu : 100 ≤ x^2 := hx.trans (le_self_pow₀ (by linarith only [hx]) (by decide))
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ x^(-81:ℤ))).trans ?_
    rw [show x^2 = x^((2:ℕ):ℤ) by rw [zpow_natCast],← zpow_add₀ hx'.ne']
    exact le_rfl
  have he := scalar_entry (b:=b) r hg H hp hn hz hs
    (by positivity : 0 ≤ x^(-79:ℤ)) (by linarith only [hh,ht,hw,hH,show 0 ≤ x^(-81:ℤ) by positivity])
  have hi : ((1,a,b,H):Velocity E) = (1,0,b,H) + a • (0,1,0,0) := by simp [Prod.smul_mk]
  rw [hi,map_add,map_smul,smul_eq_mul] at hm
  have hd : r (1,0,b,H) = -(a * r (0,1,0,0)) := by linarith only [hm]
  have hq := he.2
  rw [hd,abs_neg,abs_mul] at hq
  exact le_of_mul_le_mul_right hq (abs_pos.mpr he.1)

end Critical.Shield.Method.Vary.ShapeGauges
end