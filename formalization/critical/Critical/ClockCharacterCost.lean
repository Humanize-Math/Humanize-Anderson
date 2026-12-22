import Critical.ClockCharacterWeight

/-! A second-order Fourier difference against a clustered tensor recovers the time scale. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}


variable {n : ℕ} {a K J b H : ℝ} {Y F : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

theorem pressed (ha : 0 < a) (hK : 0 ≤ K) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (h : Spread a w K Y)
    (hf : ∀ z, ∃ i j, b*‖F z‖ ≤ H*(radiusTime x+dist (z i) (z j)^2)) :
    Spread (a/2) w (H*(1+(4/a)^2)*K*w^2) (fun z => (b:ℂ)*(F z*Y z)) := by
  intro z l m
  obtain ⟨i,j,hf⟩ := hf z
  let d := dist (z i) (z j)
  let d' := dist (z l) (z m)
  have he : b*‖F z‖ ≤ H*((1+(4/a)^2)*w^2*Real.exp (a/2*(d/w))) :=
    hf.trans (mul_le_mul_of_nonneg_left
      (Projection.price_exp ha (Real.exp_pos _) (dist_nonneg : 0 ≤ d)) hH)
  have hh : ‖Y z‖ ≤ K/w^(6*n)*Real.exp (-(a/2*(d/w)) + -(a/2*(d'/w))) := by
    rcases le_total d d' with hl|hl
    · refine (h z l m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      change -(a*(d'/w)) ≤ _
      linarith only [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (Real.exp_pos x).le)
        ha.le]
    · refine (h z i j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      change -(a*(d/w)) ≤ _
      linarith only [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (Real.exp_pos x).le)
        ha.le]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,norm_mul,← mul_assoc]
  refine (mul_le_mul he hh (norm_nonneg _) ((mul_nonneg hb (norm_nonneg _)).trans he)).trans_eq ?_
  rw [Real.exp_add,Real.exp_neg (a/2*(d/w))]
  have hh' := mul_inv_cancel₀ (Real.exp_pos (a/2*(d/w))).ne'
  let r := H*(1+(4/a)^2)*K*w^2/w^(6*n)*Real.exp (-(a/2*(d'/w)))
  calc
    _ = r*(Real.exp (a/2*(d/w))*(Real.exp (a/2*(d/w)))⁻¹) := by unfold r; ring
    _ = _ := by rw [hh',mul_one]

theorem price_pair {Y F : Ends (Fin 2) → ℂ} (ha : 0 < a) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hH : 0 ≤ H) (h : Spread a w K Y)
    (hf : ∀ z, ∃ i j, b*‖F z‖ ≤ H*(radiusTime x+dist (z i) (z j)^2))
    (hJ : SpatialCost (a/2/64/16) J) :
    b*‖∫ z, F z*Y z‖ ≤ radiusTime x*(H*(1+(4/a)^2)*K*(1+J)^7) := by
  have hh := (pressed ha hK hb hH h hf).integrate (by positivity)
    (by positivity) (by decide) (by decide) hJ
  rw [show 2*2=4 by decide,mul_div_cancel_right₀ _ (by positivity)] at hh
  rw [← Real.norm_of_nonneg hb,← Complex.norm_real,← norm_mul,← integral_const_mul]
  exact ((norm_integral_le_integral_norm _).trans hh).trans_eq (by unfold radiusTime; ring)

theorem price_triple {Y F : Ends (Fin 3) → ℂ} (ha : 0 < a) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (h : Spread a w K Y)
    (hf : ∀ z, b*‖F z‖ ≤ 1) (hJ : SpatialCost (a/64/16) J) :
    b*‖∫ z, F z*Y z‖ ≤ radiusTime x*(K*(1+J)^7) := by
  have ht : Spread a w K (fun z => (b:ℂ)*(F z*Y z)) := by
    intro z i j
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,norm_mul,← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf z)).trans (h z i j)
  have hh := ht.integrate ha hK (by decide) (by decide) hJ
  rw [show w^(2*3) = w^4*w^2 by ring,← div_div,mul_div_cancel_right₀ _ (by positivity),
    div_le_iff₀ (by positivity),mul_comm _ (w^2)] at hh
  rw [← Real.norm_of_nonneg hb,← Complex.norm_real,← norm_mul,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans hh

end Critical.TwoLoop.Physical.Character
