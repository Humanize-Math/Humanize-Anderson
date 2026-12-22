import PaperAlignment.WaveAnchorPair
import PaperAlignment.WaveAnchorScale

/-! The logarithmic collar incurs no fixed power loss. Every selected
mode admits the same eventual power after removing the leading shift. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorRateVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable {α γ A T E X R : ℝ}

def collarWidth (γ N : ℝ) := 4/γ*(1+Real.log N)

theorem collar_width (hγ : 0 < γ) (hn : 0 < N) :
    Real.exp (-(γ/2)*collarWidth γ N) = Real.exp (-2)*N^(-(2:ℝ)) := by
  rw [collarWidth,Real.rpow_def_of_pos hn,←Real.exp_add]
  congr 1
  field_simp
  ring

theorem collar_limit (hγ : 0 < γ) (C A : ℝ) (hα : α < E) (hα' : α < 2) :
    Tendsto (fun N : ℝ => N^α*collarPrice C γ A (collarWidth γ N) (N^(-E)))
      atTop (𝓝 0) := by
  let L := 4/γ
  let H := C*(1+(4/(γ/2))^2)*A*Real.exp (-2)
  have he := sub_pos.mpr hα
  have he' := sub_pos.mpr hα'
  have ht := ((((log_cost 0 he).add ((log_cost 2 he).const_mul (L^2))).add
    ((log_cost 4 he).const_mul (16*L^4))).add ((log_cost 6 he).const_mul
      (16*L^6))).add ((log_cost 0 he').const_mul H)
  simp only [mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hn
  have hx : N^(-(E-α)) = N^α*N^(-E) := by rw [←Real.rpow_add hn];congr 1;ring
  have hy : N^(-(2-α)) = N^α*N^(-(2:ℝ)) := by rw [←Real.rpow_add hn];congr 1;ring
  rw [hx,hy,collarPrice,collar_width hγ hn]
  unfold H L collarWidth
  ring

theorem pair_limit (hγ : 0 < γ) (β C A : ℝ) (k : Grid 4) :
    Tendsto (fun N : ℝ => N^(21/20:ℝ) * pairCost β C γ A (collarWidth γ N)
      (meshRoot N) (incidentAllowance N) (residualAllowance N) k) atTop (𝓝 0) := by
  have hr := collar_limit hγ (4*C) A (by norm_num : (21/20:ℝ) < 11/10) (by norm_num)
  have hx := collar_limit hγ C A (by norm_num : (9/100:ℝ) < 2/5) (by norm_num)
  have hd := log_cost 0 (by norm_num : (0:ℝ) < 87/100)
  let a := Real.exp (4*frequency k)
  let b := ratioCharge k
  let c := readCharge β k
  let d := shiftCharge β k
  have h := ((hr.const_mul (a*scaleCost k)).add
    ((hx.const_mul a).add (hd.const_mul c) |>.const_mul b)).add (hd.const_mul d)
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hn
  have he : N^(9/100:ℝ) = N^(21/20:ℝ)*meshRoot N ^4 := by
    rw [meshRoot,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
    norm_num
  have he' : N^(-(87/100:ℝ)) = N^(9/100:ℝ)*meshRoot N ^4 := by
    rw [meshRoot,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
    norm_num
  rw [he',he]
  unfold pairCost incidentAllowance residualAllowance a b c d
  ring

theorem pair_rate (hγ : 0 < γ) (β C A : ℝ) :
    ∀ᶠ N : ℝ in atTop, 0 < collarWidth γ N ∧ ∀ k ∈ Waves.directions,
      pairCost β C γ A (collarWidth γ N) (meshRoot N) (incidentAllowance N)
        (residualAllowance N) k ≤ 1*N^(-(1/20:ℝ))/N := by
  have h : ∀ᶠ N : ℝ in atTop, ∀ k ∈ Waves.directions,
      N^(21/20:ℝ)*pairCost β C γ A (collarWidth γ N)
        (meshRoot N) (incidentAllowance N) (residualAllowance N) k ≤ 1 :=
    (eventually_all_finset _).mpr (fun k _ =>
      (pair_limit hγ β C A k).eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hh hn
  have hp := zero_lt_one.trans_le hn
  have hl := Real.log_nonneg hn
  refine ⟨by unfold collarWidth; positivity,?_⟩
  intro k hk
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (21/20:ℝ))
  refine (hh k hk).trans_eq ?_
  rw [one_mul,←mul_div_assoc,←Real.rpow_add hp,show (21/20:ℝ) + -(1/20) = 1 by norm_num,
    Real.rpow_one,div_self hp.ne']

end Critical.Shield.Reset.Comparison
end
