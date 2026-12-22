import PaperAlignment.CommonPowerSymbol
import PaperAlignment.CommonPowerFourier

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerLinkTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPowerLinkTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



variable {G : KineticMatrix} {ε : ℝ}

def marker (p : Reference y) := y.a.L y.s - p.heat.L y.s

theorem marker_sym (p : Reference y) (f g : UnitTorusL2) :
    ⟪marker p f,g⟫_ℂ = ⟪f,marker p g⟫_ℂ := by
  rw [marker,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    inner_sub_left,inner_sub_right,y.a.sym_L,p.heat.sym_L]

theorem measured_sym (p : Reference y) (w : Space Ω) (f g : UnitTorusL2) :
    ⟪p.R w f,g⟫_ℂ = ⟪f,p.R w g⟫_ℂ := by
  rw [←p.changed_G]
  exact p.changed.a.sym_screen p.changed.s p.changed.b p.changed.G p.changed.inverse w f g

def marked (p : Reference y) (w : Space Ω) (x : UnitTorus) :=
  y.a.shortGreen y.s (marker p (p.R w (fullLeg y x)))

theorem marker_energy (p : Reference y) (hG : matrixCube G (1/8))
    (ha : y.a.ω = matrixSymbol G) (he : 0 ≤ ε) (hd : ∀ i j, |G i j - p.G i j| ≤ ε)
    (hs : 0 < y.S/16) (f : UnitTorusL2) :
    ‖marker p (y.a.shortGreen y.s f)‖ ≤
      32*Real.sqrt ε * ‖torusFourierHeat (y.S/16) hs.le f‖ := by
  let a (k : Grid 4) : ℂ := ↑((correctionSymbol y.S (y.a.ω k) -
    correctionSymbol y.S (p.heat.ω k))*cutoffGreenSymbol y.S (y.a.ω k))
  refine multiplier_energy (U := marker p * y.a.shortGreen y.s) hs a (by positivity) ?_ ?_ f
  · intro k
    unfold a
    have hu := y.positive
    have hb := power_decay hG p.cube hu he hd k
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (cutoffGreenSymbol_pos hu (y.a.pos k))]
    have hh : |correctionSymbol y.S (y.a.ω k)-correctionSymbol y.S (p.heat.ω k)| ≤
        32*Real.sqrt ε/y.S*Real.exp (-(y.S/16)*frequency k) := by
      rw [ha]
      exact hb
    refine (mul_le_mul hh (cutoffGreenSymbol_le_time (y.a.pos k))
      (cutoffGreenSymbol_pos hu (y.a.pos k)).le (by positivity)).trans_eq ?_
    field_simp
  intro u k
  unfold marker a
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,RealAxis.HeatSymbol.L,
    shortGreen,map_sub,lp.coeFn_sub,Pi.sub_apply,torusFourierMultiplier_repr,
    show time y.s = y.S from rfl,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

end Comparison
end Critical.Shield.Reset
