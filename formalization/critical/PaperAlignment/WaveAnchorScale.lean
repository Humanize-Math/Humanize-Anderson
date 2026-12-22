import PaperAlignment.WaveAnchorMoments
import PaperAlignment.CommonPowerRate

/-! A single choice of powers works for every fixed positive profile and
every fixed bound on the incident matrix. These constants precede the
choice of a retained section. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorScaleVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

def meshRoot (N : ℝ) := N^(-(6/25:ℝ))
def incidentAllowance (N : ℝ) := N^(-(2/5:ℝ))
def residualAllowance (N : ℝ) := N^(-(11/10:ℝ))

theorem residue_power (β : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) :
    residuePrice β d ≤ residuePrice β 1*d^6 := by
  have hh : d^12 ≤ d^6 := pow_le_pow_of_le_one hd hu (by decide)
  unfold residuePrice
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (4*markCost β)^4 by positivity)]

theorem incident_allow (E C : ℝ) :
    ∀ᶠ N : ℝ in atTop, E*(C*Arc.Scale.price N 2)^2 ≤ incidentAllowance N ^2 := by
  have h := (((log_cost 8 (by norm_num : (0:ℝ) < 1/5)).add
    ((log_cost 0 (by norm_num : (0:ℝ) < 1/5)).const_mul 2)).const_mul (E*C^2))
  simp only [mul_zero,add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)] with N hm hn
  have hp := zero_lt_one.trans_le hn
  have hq : N^(-(1/5:ℝ))*N^((4/5:ℝ)*(-1)) = 1/N := by
    rw [←Real.rpow_add hp,show -(1/5:ℝ) + 4/5*(-1) = -1 by norm_num,
      Real.rpow_neg_one,one_div]
  rw [incidentAllowance,←Real.rpow_mul_natCast hp.le,
    show -(2/5:ℝ)*↑(2:ℕ) = 4/5*(-1) by norm_num, mul_pow,Arc.Scale.price_sq hn]
  refine le_trans ?_ (mul_le_of_le_one_left (Real.rpow_nonneg hp.le ((4/5:ℝ)*(-1))) hm)
  unfold scalar
  push_cast
  apply le_of_eq
  calc
    _ = E*C^2*((1+Real.log N)^8+2)*(1/N) := by ring
    _ = _ := by rw [←hq]; ring

theorem residue_allow (β : ℝ) :
    ∀ᶠ N : ℝ in atTop, residuePrice β (meshRoot N) * incidentAllowance N ^2 ≤
        residualAllowance N ^2 := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/25)).eventually
    (eventually_ge_atTop (residuePrice β 1)),eventually_ge_atTop (1:ℝ)] with N hh hn
  have hp := zero_lt_one.trans_le hn
  have hd : 0 ≤ meshRoot N := by unfold meshRoot; positivity
  have hu : meshRoot N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  refine (mul_le_mul_of_nonneg_right ((residue_power β hd hu).trans
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ meshRoot N ^6))) (sq_nonneg _)).trans_eq ?_
  unfold incidentAllowance residualAllowance meshRoot
  simp only [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
  norm_num

theorem anchor_scale (β E C H : ℝ) :
    ∀ᶠ N : ℝ in atTop, 0 ≤ meshRoot N ∧ meshRoot N ≤ 1 ∧ H/N ≤ meshRoot N ^4 ∧
      0 < incidentAllowance N ∧ 0 < residualAllowance N ∧
      E*(C*Arc.Scale.price N 2)^2 ≤ incidentAllowance N ^2 ∧
      residuePrice β (meshRoot N) * (E*(C*Arc.Scale.price N 2)^2) ≤ residualAllowance N ^2 := by
  filter_upwards [incident_allow E C,residue_allow β,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/25)).eventually (eventually_ge_atTop H),
    eventually_ge_atTop (1:ℝ)] with N hi hr hh hn
  have hp := zero_lt_one.trans_le hn
  refine ⟨by unfold meshRoot; positivity,Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num),
    ?_,by unfold incidentAllowance; positivity,by unfold residualAllowance; positivity,hi,
    (mul_le_mul_of_nonneg_left hi (by unfold residuePrice; positivity)).trans hr⟩
  rw [meshRoot,div_le_iff₀ hp,←Real.rpow_mul_natCast hp.le,←Real.rpow_add_one hp.ne']
  norm_num
  exact hh

end Critical.Shield.Reset.Comparison
end
