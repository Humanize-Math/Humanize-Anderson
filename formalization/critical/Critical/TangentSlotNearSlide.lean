import Critical.TangentThermalFront

/-! The restart without the ordinary activation terms is controlled by
heat preimages centered at the two original tested points. -/

noncomputable section
namespace Critical.Shield.Alarm.Thermal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}


open Mass Force
open Method.Vary.Gauge.Board (LocalLeg)


theorem Profile.twin_sub {E : ℝ} (h : Profile u x w C γ) (g : Profile v x w C γ)
    (he : 0 ≤ E) (he' : E ≤ 1) (hd : 0 ≤ D) (hc : ‖u-v‖ ≤ D*E^2) :
    Profile (u-v) x w ((2*C+D)*E) (γ/2) := by
  have hn := h.nn
  have hj : D ≤ 2*C+D := le_add_of_nonneg_left (by positivity)
  have ht := hc.trans (mul_le_mul hj (by nlinarith only [mul_le_mul_of_nonneg_left he' he] : E^2 ≤ E) (sq_nonneg _) (by positivity))
  refine ⟨ht,?_⟩
  intro r hr
  let M := Real.exp (-(γ/2*r))
  have hm : 0 < M := Real.exp_pos _
  rcases le_total E M with hh|hh
  · have hs : Inside (0:H) x (r*w) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy _
      exact hy
    refine close_of_inside hs ?_
    rw [sub_zero]
    exact hc.trans (le_trans (b:=D*E*E) (le_of_eq (by ring))
      (mul_le_mul (mul_le_mul_of_nonneg_right hj he) hh he (by positivity)))
  obtain ⟨f,hf,_,hf'⟩ := h.approx r hr
  obtain ⟨k,hk,_,hk'⟩ := g.approx r hr
  have hi : Inside (f-k) x (r*w) := by
    filter_upwards [hf,hk,Lp.coeFn_sub f k] with y hy hz hy' hd'
    rw [hy',Pi.sub_apply,hy hd',hz hd',sub_zero]
  refine close_of_inside hi ?_
  rw [show u-v-(f-k) = (u-f)-(v-k) by abel]
  refine ((norm_sub_le _ _).trans (add_le_add hf' hk')).trans ?_
  have h₁ : Real.exp (-(γ*r)) = M*M := by
    unfold M
    rw [←Real.exp_add]
    congr 1
    ring
  rw [h₁,←two_mul,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (le_add_of_nonneg_right hd) hh hm.le (by positivity)) hm.le
end Critical.Shield.Alarm.Thermal
