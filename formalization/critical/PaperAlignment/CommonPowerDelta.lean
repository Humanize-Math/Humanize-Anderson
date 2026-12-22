import PaperAlignment.CommonPowerCross
import PaperAlignment.CommonPowerLink

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerDeltaTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerDeltaTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



theorem physical_inverse (v : Reference y) (hv : v.heat = y.a) (w : Space Ω) : v.R w = y.G w := by
  have he := v.inverse w
  rw [Reference.operator,hv] at he
  exact he.unique (y.inverse w)

theorem physical_difference (v : Reference y) (hv : v.heat = y.a) (w z : Space Ω) :
    v.R w - v.R z =
      y.a.shortGreen y.s * (y.field w-y.field z) * y.a.shortGreen y.s := by
  have he (ω : Space Ω) : y.G ω - y.a.shortGreen y.s =
      y.a.shortGreen y.s * y.field ω * y.a.shortGreen y.s :=
    Contact.screened_expansion y.frozen_free (y.inverse ω) (y.screened_add ω)
  rw [physical_inverse v hv,physical_inverse v hv,mul_sub,sub_mul,←he,←he,
    sub_sub_sub_cancel_right]

theorem pair_formula (p v : Reference y) (hv : v.heat = y.a) (w z : Space Ω) :
    let A := v.R w - v.R z
    (p.R w-v.R w)-(p.R z-v.R z) = p.R w*marker p*A + A*marker p*p.R z +
      p.R w*marker p*A*marker p*p.R z := by
  refine operator_cross (v.R w) (v.R z) (marker p) (p.R w) (p.R z) ?_ ?_
  · rw [marker,←hv]
    exact (p.inverse_difference v w).symm
  have he := v.inverse_difference p z
  rw [hv,← neg_sub (y.a.L y.s) (p.heat.L y.s),mul_neg,neg_mul] at he
  unfold marker
  exact neg_injective (by rw [←he,neg_sub])

def spread (p v : Reference y) (w : Space Ω) (u : Pair) :=
  paperHeatEntry p.changed zero_lt_one le_rfl w u - paperHeatEntry v.changed zero_lt_one le_rfl w u

theorem spread_formula (p v : Reference y) (hv : v.heat = y.a) (w z : Space Ω) (u : Pair) :
    let V := y.field w-y.field z
    spread p v w u - spread p v z u = ((y.S^3:ℝ):ℂ)*
      (trialKernel (marked p w) (plain y) V u + trialKernel (plain y) (marked p z) V u +
      trialKernel (marked p w) (marked p z) V u) := by
  have hh := pair_formula p v hv w z
  dsimp only at hh ⊢
  rw [spread,spread,p.changed_difference v,p.changed_difference v,←mul_sub,←inner_sub_right,
    ←ContinuousLinearMap.sub_apply,hh,physical_difference v hv]
  simp only [trialKernel,plain,marked,fullLeg,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,y.a.sym_short,marker_sym,measured_sym]

end Comparison
end Critical.Shield.Reset
