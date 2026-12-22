import Critical.TransitArcScalarReverseDecay
import Critical.TransitArcBackDiscount
import Critical.TransitArcSourceFee

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 620000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y v H σ C : ℝ}

theorem scaled_return (hm : Monotone tick)
    (hj : y ∈ Icc (tick j) (tick (j+1))) (hh : 2 ≤ H) (hC : 0 ≤ C) (hs : 0 ≤ σ)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u))
    (hf : Each tick i j r y (fun n u => radiusTime u*‖F n u‖ ≤
      tangentSize H σ/4 + 4*meanSize H*(radiusTime u*‖Y n u‖)))
    (hfee : fees tick Y i j ≤ σ/H) (hy : radiusTime y*‖Y j y‖ ≤ C*σ)
    (hl : l ∈ Icc i j) (ht : t ∈ Icc (tick l) (tick (l+1))) (ht' : t ∈ Icc r y)
    (hv : v ≤ y) (hr : radiusTime v ≤ H*radiusTime t) :
    radiusTime v * ‖Y l t‖ ≤ 32*(1+C)*σ := by
  have hp : 1 ≤ H := by linarith
  have h₀ := zero_lt_one.trans_le hp
  let D := (1+C)*σ
  have hD : σ ≤ D := le_mul_of_one_le_left hs (by linarith only [hC])
  have hd' := hs.trans hD
  have ha : tangentSize H σ ≤ D/H :=
    (div_le_div_of_nonneg_left hs h₀ (le_self_pow₀ hp (show 30 ≠ (0:ℕ) by decide))).trans
      (div_le_div_of_nonneg_right hD h₀.le)
  have ha' := div_le_self hd' hp
  have he : fees tick Y i j ≤ D/H := hfee.trans (div_le_div_of_nonneg_right hD h₀.le)
  have hc : C*σ ≤ D := by unfold D;linarith
  have hlow : meanSize H ≤ 1/16 := by
    have hu : 16 ≤ H^75 := le_trans (by norm_num : (16:ℝ) ≤ 2^75) (pow_le_pow_left₀ (by norm_num) hh _)
    exact one_div_le_one_div_of_le (by norm_num) hu
  have hall : Each tick i j r y (fun n u => radiusTime u*‖Y n u‖ ≤ 4*D) := by
    intro n hn u hu hu'
    refine discounted hm hj (by positivity : 0 ≤ 4*D) hd ?_ (by linarith only [he,ha']) hn hu hu' ?_
    · intro m hₘ z hz hz'
      have hnn := mul_nonneg (pos z).le (norm_nonneg (Y m z))
      exact (hf m hₘ z hz hz').trans (by
        linarith only [ha,ha',hd',mul_le_mul_of_nonneg_right hlow hnn])
    · exact (mul_le_of_le_one_left (mul_nonneg (pos y).le (norm_nonneg _))
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu'.2))).trans (by linarith only [hy,hc])
  have hbound : Each tick i j r y (fun n u => radiusTime u*‖F n u‖ ≤
      17*(D/H) + 0*Real.exp (r-u)) := by
    intro n hn u hu hu'
    have hme : meanSize H ≤ 1/H := one_div_le_one_div_of_le h₀ (le_self_pow₀ hp (by decide))
    have hprod := mul_le_mul hme (hall n hn u hu hu')
      (mul_nonneg (pos u).le (norm_nonneg _)) (by positivity)
    rw [one_div,inv_mul_eq_div] at hprod
    rw [show 4*D/H = 4*(D/H) by ring] at hprod
    exact (hf n hn u hu hu').trans (by linarith only [ha,hprod,div_nonneg hd' h₀.le])
  have hdec := reverse_decay hm hj (by positivity) le_rfl hd hbound l hl t ht ht'
  have hex : Real.exp (2*(t-y))*(radiusTime y*‖Y j y‖) = radiusTime t*‖Y j y‖ := by
    rw [← mul_assoc,radiusTime,radiusTime,pow_two,pow_two,← Real.exp_add,← Real.exp_add,
      ← Real.exp_add,show 2*(t-y)+(y+y) = t+t by ring]
  dsimp only at hdec
  rw [hex,zero_mul,add_zero] at hdec
  have hy' : radiusTime v*‖Y j y‖ ≤ D := by
    have hm' : radiusTime v ≤ radiusTime y := pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr hv) 2
    exact (mul_le_mul_of_nonneg_right hm' (norm_nonneg _)).trans (hy.trans hc)
  have hw : radiusTime t*(‖Y l t‖-‖Y j y‖) ≤ 10*(D/H) := by
    linarith only [hdec,he,div_nonneg hd' h₀.le]
  have hw' : radiusTime v*(‖Y l t‖-‖Y j y‖) ≤ 10*D := by
    by_cases h : 0 ≤ ‖Y l t‖-‖Y j y‖
    · refine (mul_le_mul_of_nonneg_right hr h).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hw h₀.le).trans_eq (by field_simp)
    exact (mul_nonpos_of_nonneg_of_nonpos (pos v).le (le_of_not_ge h)).trans (by positivity)
  change _ ≤ 32*(1+C)*σ
  rw [mul_assoc]
  change _ ≤ 32*D
  linarith only [hw',hy',hd']

end Critical.Tangent.Cubic.Feed
