import Critical.ScoreHeatScreens
import Critical.SpatialRestartSignal

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCandidateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Gauge.Board

/-- The extra threshold is selected before the gauge, number of trials
and length are chosen. -/
theorem restart_cost (d : Direct.List) (n : ℕ) :
    restartPrice (p.heatCandidate φ W B d n) (p.weightBound φ) =
      restartPrice (p.base φ) (p.weightBound φ) := by
  have he : (p.heatSeed φ W B).setup.loss.K = p.referencePlan.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  unfold restartPrice frozenExponent
  rw [he]
  rfl

theorem restart_clip :
    ∀ᶠ B in atTop, ∀ (d : Direct.List) (n : ℕ),
      OffBall.Clipping W φ (restartPrice (p.heatCandidate φ W B d n) (p.weightBound φ)+2)
        (B/2) := by
  have he := restartPrice_nonneg (p.base φ) (p.weightBound φ)
  have ht := ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const
    (by norm_num : (0:ℝ) < 2)).eventually (OffBall.clipping W φ (add_nonneg he
      (by norm_num : (0:ℝ) ≤ 2)))
  filter_upwards [ht] with B h d n
  rw [p.restart_cost]
  exact h

theorem restart_screens (d : Direct.List) (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ n in atTop,
      let m := p.heatCandidate φ W B d n
      Screens W φ m 2 B (restartPrice m (p.weightBound φ)+13) := by
  obtain ⟨K,hK,hu,h⟩ := capacity p.positive p.tiny
  filter_upwards [finite_scores W φ (p.heatScheme φ W B)
    (restartPrice (p.base φ) (p.weightBound φ)+13) (L:=2) (by norm_num)
    hB hT hK hu (reduced_margin h) (p.heatWidth_nonneg φ W B) d] with n he
  dsimp only
  rw [p.restart_cost]
  exact he

theorem restart_cover (hT : TalentiSharpSobolev4) :
    ∀ᶠ B in atTop, ∀ d : Direct.List, ∀ᶠ n in atTop,
      RestartCover W φ (p.heatCandidate φ W B d n) B (p.weightBound φ) := by
  filter_upwards [p.restart_clip φ W,eventually_gt_atTop 0] with B hc hB d
  filter_upwards [p.restart_screens φ W B d hB hT] with n hn
  exact ⟨hc d n,hn⟩

end Parameters
end Critical.Shield.Alarm.Selection
