import Critical.MeterSensorCandidate
import Critical.TangentSweepFees

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepCandidateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {b : ℝ}



namespace Parameters
variable (p : Parameters α b β) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (B : ℝ)


open Gauge Gauge.Board

open Gauge.Room

theorem candidate_sweep_cost (d : Direct.List) (n : ℕ) :
    let m := p.heatCandidate φ W B d n
    let a := p.base φ
    (sweepDepth m).val = (sweepDepth a).val ∧
    (sweepDepth m.half).val = (sweepDepth a.half).val ∧
    (sweepDepth m.half.half).val = (sweepDepth a.half.half).val := by
  have he : (p.heatSeed φ W B).setup.loss.K = p.referencePlan.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  have hh : (p.heatSeed φ W B).half.setup.loss.K = p.referencePlan.half.setup.loss.K := he
  have hq : (p.heatSeed φ W B).half.half.setup.loss.K =
      p.referencePlan.half.half.setup.loss.K := he
  dsimp only [sweepDepth]
  refine ⟨?_,?_,?_⟩
  · rw [p.candidate_history φ W B d n]
  · rw [historyExponent,historyExponent,hh]
    rfl
  · rw [historyExponent,historyExponent,hq]
    rfl

theorem candidate_sweep_clipping :
    ∀ᶠ B in atTop, ∀ (d : Direct.List) (n : ℕ),
      let m := p.heatCandidate φ W B d n
      OffBall.Clipping W φ (64*(sweepDepth m).val) B ∧
      OffBall.Clipping W φ (64*(sweepDepth m.half).val) B ∧
      OffBall.Clipping W φ (64*(sweepDepth m.half.half).val) B := by
  let a := p.base φ
  have h (β : ℝ) (q : Plan β) (m : Method q.setup) :
      0 ≤ 64*(sweepDepth m).val :=
    mul_nonneg (by norm_num) (zero_le_one.trans (sweepDepth m).property)
  filter_upwards [OffBall.clipping W φ (h _ _ a),OffBall.clipping W φ (h _ _ a.half),
    OffBall.clipping W φ (h _ _ a.half.half)] with B h₁ h₂ h₃ d n
  obtain ⟨he,hf,hg⟩ := p.candidate_sweep_cost φ W B d n
  dsimp only
  rw [he,hf,hg]
  exact ⟨h₁,h₂,h₃⟩

end Parameters
end Critical.Shield.Alarm.Selection
