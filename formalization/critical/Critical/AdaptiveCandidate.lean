import Critical.SpatialRestartCandidate
import Critical.MeterSensorCandidate
import Critical.TransitFixedReady

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance adaptiveCandidateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem candidate_half_crude (d : Direct.List) (n : ℕ) :
    crudePrice (p.heatCandidate φ W B d n).half = crudePrice (p.base φ).half := by
  have he : (p.heatSeed φ W B).half.setup.loss.K = p.referencePlan.half.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  rw [crudePrice,crudePrice,historyExponent,historyExponent,he]
  rfl

theorem candidate_half_width (d : Direct.List) (n : ℕ) :
    let m := (p.heatCandidate φ W B d n).half
    frozenWidth W φ m B zero_lt_one (p.weightBound φ) ≤ m.C := by
  intro m
  have he : Room.heatReserve m = Room.heatReserve (p.base φ).half := by
    have hh : historyExponent m = historyExponent (p.base φ).half :=
      p.candidate_history φ W B d n
    rw [Room.heatReserve,Room.heatReserve,hh,p.candidate_half_crude φ W B d n]
  have equal {δ δ' e e' : ℝ} (hd : 0 < δ) (hd' : 0 < δ') (he : 0 ≤ e) (he' : 0 ≤ e')
      (h₁ : δ = δ') (h₂ : e = e') :
      (frozen_window W φ hd B zero_lt_one (p.weightBound φ) he).choose =
        (common_window W φ hd' B zero_lt_one (p.weightBound φ) he').choose := by
    subst δ' e'
    rfl
  have h : frozenWidth W φ m B zero_lt_one (p.weightBound φ) =
      uniformWidth W φ (p.base φ).half B zero_lt_one (p.weightBound φ) :=
    equal (p.heatSeed φ W B).half.setup.pos p.referencePlan.half.setup.pos
      (Room.heatReserve_pos m).le (Room.heatReserve_pos (p.base φ).half).le rfl he
  rw [h]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem half_sensor_setup :
    ∀ᶠ B in atTop, ∀ (d : Direct.List) (n : ℕ),
      SensorSetup W φ (p.heatCandidate φ W B d n).half B (p.weightBound φ) (p.jumpCost φ + 1024) := by
  have he : 0 ≤ crudePrice (p.base φ).half + 2 := by
    linarith only [crudePrice_ge (p.base φ).half,abs_nonneg (p.base φ).half.badRate]
  have hh : ∀ᶠ B in atTop, OffBall.Clipping W φ (crudePrice (p.base φ).half+2) (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (OffBall.clipping W φ he)
  filter_upwards [p.sensorSetup φ W,
    OffBall.clipping W φ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he),
    OffBall.clipping W φ (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) he),
    OffBall.clipping W φ (add_nonneg he (by norm_num : (0:ℝ) ≤ 10)),hh] with B hs he hd hf hh d n
  specialize hs d n
  refine ⟨hs.width,hs.localized,hs.large,hs.large',hs.motion,hs.spatial,hs.spatial_plus,hs.restart,
    ?_,?_,hs.base,?_,?_⟩
  · rwa [p.candidate_half_crude φ W B d n]
  · rwa [p.candidate_half_crude φ W B d n]
  · rwa [p.candidate_half_crude φ W B d n]
  · rwa [p.candidate_half_crude φ W B d n]

theorem half_restart_cover (hT : TalentiSharpSobolev4) :
    ∀ᶠ B in atTop, ∀ d : Direct.List, ∀ᶠ n in atTop,
      RestartCover W φ (p.heatCandidate φ W B d n).half B (p.weightBound φ) := by
  filter_upwards [p.restart_clip φ W,eventually_gt_atTop 0] with B hc hB d
  obtain ⟨K,hK,hu,h⟩ := capacity_half p.positive p.tiny
  filter_upwards [finite_scores W φ (p.heatScheme φ W B).half
    (restartPrice (p.base φ) (p.weightBound φ)+13) (L:=2) (by norm_num)
    hB hT hK hu (reduced_margin h) (p.heatWidth_nonneg φ W B) d] with n he
  refine ⟨hc d n,?_⟩
  have he' : restartPrice (p.heatCandidate φ W B d n).half (p.weightBound φ) =
      restartPrice (p.base φ) (p.weightBound φ) := p.restart_cost φ W B d n
  rwa [he']

end Parameters
end Critical.Shield.Alarm.Selection
