import Critical.TransitBalanceTrace

noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set LinearFlow.Meter.Trace
open scoped FixedMass Topology
local instance transitBalanceEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {η t x : ℝ} {a : RealAxis.HeatSymbol} {G : KineticMatrix}


theorem projected_edge (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η)
    (ha : a.ω = matrixSymbol G) (hv : 2*radiusTime x ≤ η) :
    |edge a x - loop (coefficient G)| ≤ 2*traceFee*η := by
  let c := loop (coefficient G)
  let f (u : ℝ) := 2*c*u^(-2:ℤ)
  have hc : (∫ u in Ioc (1:ℝ) 2, f u) = c := by
    have hh : (0:ℝ) ∉ Set.uIcc (1:ℝ) 2 := by norm_num [Set.uIcc]
    unfold f
    rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
      intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by norm_num,hh⟩)]
    norm_num
    ring
  have hf : ContinuousOn f (Icc 1 2) := by
    simp only [f,zpow_neg,zpow_ofNat]
    refine continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ ?_)
    exact fun y hy => (sq_pos_of_pos (zero_lt_one.trans_le hy.1)).ne'
  obtain ⟨h₁,h₂⟩ := edge_dom a x
  have ht := Mass.pos x
  have hi : IntegrableOn (edgeFunction a x) (Ioc 1 2) := by
    refine (integrable_const (2*normalized a (radiusTime x))).mono'
      (h₁.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact h₂ u hu
  change |edge a x - c| ≤ _
  rw [edge_integral,← hc,←integral_sub hi (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 2*traceFee*η) measure_Ioc_lt_top ?_).trans ?_
  swap
  · norm_num [measureReal_def,Real.volume_Ioc]
  intro u h
  have hu₀ := zero_lt_one.trans h.1
  have hd := matched_trace he hu hG ha (mul_pos hu₀ ht)
    ((mul_le_mul_of_nonneg_right h.2 ht.le).trans hv)
  rw [Real.norm_eq_abs,show edgeFunction a x u - f u =
    2*(normalized a (u*radiusTime x) - c)/u^2 by
      unfold f edgeFunction normalized
      rw [zpow_neg,zpow_ofNat,mul_pow]
      field_simp
      ring,abs_div,abs_mul,abs_of_pos zero_lt_two,abs_of_nonneg (sq_nonneg u)]
  refine (div_le_self (by positivity) (one_le_pow₀ h.1.le)).trans ?_
  exact (mul_le_mul_of_nonneg_left hd zero_le_two).trans_eq (by ring)

theorem projected_edge_zero (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η)
    (ha : a.ω = matrixSymbol G) (hv : radiusTime x ≤ η) :
    |edge₀ a x - 2*loop (coefficient G)| ≤ (2*traceFee+2)*η := by
  let u := link a x 0/radiusTime x
  let c := loop (coefficient G)
  have hu' : 1-radiusTime x ≤ u := by
    refine le_trans ?_ (link_bounds a x 0).1
    rw [ha,show matrixSymbol G 0 = 1 by simp [matrixSymbol,matrixForm,periodicFrequency],
      freeHeatSymbol,mul_one]
    linarith only [Real.add_one_le_exp (-(radiusTime x))]
  have hh : u ≤ 1 := (link_bounds a x 0).2
  have hp : 0 ≤ u := by linarith only [hu',hv,hu]
  have h₀ : |u-1| ≤ η := by rw [abs_le]; constructor <;> linarith only [hu',hv,hh,he]
  have h₁ := (projected_loop he hu hG).2
  have h₂ := matched_trace he hu hG ha (Mass.pos x) hv
  rw [zero_integral]
  refine (abs_sub_le _ (2*c*u) _).trans ?_
  change |2*normalized a (radiusTime x)*u-2*c*u|+|2*c*u-2*c| ≤ _
  rw [← sub_mul,← mul_sub,← mul_sub_one,abs_mul,abs_mul,abs_mul (2*c),
    abs_mul (2:ℝ) c,abs_of_nonneg hp,abs_of_pos zero_lt_two]
  have h₃ := mul_le_of_le_one_right (mul_nonneg zero_le_two
    (abs_nonneg (normalized a (radiusTime x) - c))) hh
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two) h₀
    (abs_nonneg _) (by norm_num)
  unfold c at *
  linarith only [h₃,h₄,h₂]

def edgeFee := 24*traceFee+8

theorem projected_edges (he : 0 ≤ η) (hu : η ≤ 1/32) (hG : matrixCube G η)
    (ha : a.ω = matrixSymbol G) (hv : 2*radiusTime x ≤ η) :
    edgeError a x (coefficient G) ≤ edgeFee*η := by
  unfold edgeError edgeFee
  linarith only [projected_edge he hu hG ha hv,projected_edge_zero he hu hG ha
    (by linarith only [hv,Mass.pos x] : radiusTime x ≤ η)]

end Critical.Shield.Alarm.Mass

