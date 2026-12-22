import Critical.MeterSensorRadius
import Critical.ScoreHeatSeed
import Critical.JointOffFocus

/-! Selection of the two tail prices for the frozen decisions. They are
uniform over the finite lists and all subsequent mesh refinements. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorCandidateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {α b β : ℝ} {q : Plan β}
open Method.Vary

namespace Method.Vary.Gauge.Board

structure SensorSetup (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B K u : ℝ) : Prop where
  width : max (lockedWidth W φ q.setup.pos B zero_lt_one K (frozenExponent q m.H K))
    ((4*(max 0 (historyExponent m+22)+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose) ≤ m.C
  localized : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K
  large : historyExponent m + 1000 ≤ u
  large' : frozenExponent q m.H K + 234 ≤ u
  motion : Alarm.OffBall.Clipping W φ (256*((frozenExponent q m.H K+1)+11)+10) B
  spatial : Alarm.OffBall.Clipping W φ (64*(max 1 (256*(frozenExponent q m.H K+12)))) B
  spatial_plus : Alarm.OffBall.Clipping W φ (64*((max 1 (256*(frozenExponent q m.H K+12)))+1)) B
  restart : Alarm.OffBall.Clipping W φ (256*((u+1)+2)) B
  earlier : Alarm.OffBall.Clipping W φ (2*(crudePrice m+2)) B
  deep : Alarm.OffBall.Clipping W φ (128*(crudePrice m+2)) B
  base : Alarm.OffBall.Clipping W φ 64 B
  full : Alarm.OffBall.Clipping W φ ((crudePrice m+2)+10) B
  half : Alarm.OffBall.Clipping W φ (crudePrice m+2) (B/2)

end Method.Vary.Gauge.Board

namespace Alarm.Selection.Parameters
open Method.Vary.Gauge
variable (p : Parameters α b β) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (B : ℝ)

def jumpCost := Board.frozenExponent p.referencePlan (p.base φ).H (p.weightBound φ)

theorem candidate_cost (d : Direct.List) (n : ℕ) :
    Board.frozenExponent (p.heatSeed φ W B) (p.heatCandidate φ W B d n).H (p.weightBound φ) =
      p.jumpCost φ := p.heatCandidate_exponent φ W B d n

theorem candidate_crude (d : Direct.List) (n : ℕ) :
    crudePrice (p.heatCandidate φ W B d n) = crudePrice (p.base φ) := by
  have he : (p.heatSeed φ W B).setup.loss.K = p.referencePlan.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  rw [crudePrice,crudePrice,historyExponent,historyExponent,he]
  rfl

theorem candidate_history (d : Direct.List) (n : ℕ) :
    historyExponent (p.heatCandidate φ W B d n) = historyExponent (p.base φ) := by
  have he : (p.heatSeed φ W B).setup.loss.K = p.referencePlan.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  exact congrArg (fun z => amplification (p.heatCandidate φ W B d n) * z) he

theorem candidate_width (d : Direct.List) (n : ℕ) :
    let m := p.heatCandidate φ W B d n
    max (Board.lockedWidth W φ (p.heatSeed φ W B).setup.pos B zero_lt_one (p.weightBound φ)
      (Board.frozenExponent (p.heatSeed φ W B) m.H (p.weightBound φ)))
      ((4*(max 0 (historyExponent m+22)+56)+4)/
        (frozen_ritz (W:=W) (φ:=φ) (B:=B) (p.heatSeed φ W B).setup.pos zero_lt_one
          (p.weightBound φ)).choose_spec.choose) ≤ m.C :=
  p.heatCandidate_slot φ W B d n

theorem sensorSetup :
    ∀ᶠ B in atTop, ∀ (d : Direct.List) (n : ℕ),
      Board.SensorSetup W φ (p.heatCandidate φ W B d n) B (p.weightBound φ) (p.jumpCost φ + 1024) := by
  have hc : 0 ≤ p.jumpCost φ := Board.frozenExponent_nonneg (p.base φ) (p.weightBound φ)
  have he : 0 ≤ crudePrice (p.base φ) + 2 := by
    linarith only [crudePrice_ge (p.base φ),abs_nonneg (p.base φ).badRate]
  have hh : ∀ᶠ B in atTop, OffBall.Clipping W φ (crudePrice (p.base φ)+2) (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (OffBall.clipping W φ he)
  filter_upwards [OffBall.clipping W φ (show 0 ≤ 256*((p.jumpCost φ + 1)+11)+10 by positivity),
    OffBall.clipping W φ (show 0 ≤ 64*(max 1 (256*(p.jumpCost φ+12))) by positivity),
    OffBall.clipping W φ (show 0 ≤ 64*((max 1 (256*(p.jumpCost φ+12)))+1) by positivity),
    OffBall.clipping W φ (show 0 ≤ 256*(((p.jumpCost φ + 1024)+1)+2) by positivity),
    OffBall.clipping W φ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he),
    OffBall.clipping W φ (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) he),
    OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    OffBall.clipping W φ (add_nonneg he (by norm_num : (0:ℝ) ≤ 10)),hh] with B hf hs' hs'' hr hm₁ hm₂ hb hs ht d n
  refine ⟨p.candidate_width φ W B d n,p.heatCandidate_localized φ W B d n,?_,?_,?_,?_,?_,hr,?_,?_,hb,?_,?_⟩
  · have h := Board.frozenExponent_history (p.heatCandidate φ W B d n) (p.weightBound φ)
    rw [p.candidate_cost φ W B d n] at h
    linarith only [h]
  · rw [p.candidate_cost φ W B d n]
    linarith
  · rwa [p.candidate_cost φ W B d n]
  · rwa [p.candidate_cost φ W B d n]
  · rwa [p.candidate_cost φ W B d n]
  · rwa [p.candidate_crude φ W B d n]
  · rwa [p.candidate_crude φ W B d n]
  · rwa [p.candidate_crude φ W B d n]
  · rwa [p.candidate_crude φ W B d n]

end Alarm.Selection.Parameters
end Critical.Shield
