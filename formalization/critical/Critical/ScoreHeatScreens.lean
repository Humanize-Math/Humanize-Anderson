import Critical.ScoreHeatCost

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def completeCost := max (Gauge.sourceCost (p.base φ))
  (max (Gauge.sourceCost (p.base φ).half) (Gauge.sourceCost (p.base φ).half.half))

theorem heatSources (d : Direct.List) (n : ℕ) {H : ℝ} (hh : p.completeCost φ ≤ H) :
    let m := p.heatCandidate φ W B d n
    Gauge.HeatSource W φ m B H ∧ Gauge.HeatSource W φ m.half B H ∧
      Gauge.HeatSource W φ m.half.half B H := by
  intro m
  have he : (p.heatSeed φ W B).setup.loss.K = p.referencePlan.setup.loss.K :=
    (plan_cost p.positive p.tiny (p.heatSpread_pos φ W B)).trans
      (plan_cost p.positive p.tiny zero_lt_one).symm
  have hk := p.heatCandidate_localized φ W B d n
  have hs : max (Gauge.uniformWidth W φ (p.base φ) B zero_lt_one (p.weightBound φ))
      (max (Gauge.uniformWidth W φ (p.base φ).half B zero_lt_one (p.weightBound φ))
        (Gauge.uniformWidth W φ (p.base φ).half.half B zero_lt_one (p.weightBound φ))) ≤
      p.probeSpan φ W B := le_max_right _ _
  rw [completeCost,max_le_iff,max_le_iff] at hh
  rw [max_le_iff,max_le_iff] at hs
  refine ⟨?_,?_,?_⟩
  · exact Gauge.HeatSource.resize hh.1 rfl rfl he rfl hs.1 hk
  · exact Gauge.HeatSource.resize hh.2.1 rfl rfl he rfl hs.2.1 hk
  · exact Gauge.HeatSource.resize hh.2.2 rfl rfl he rfl hs.2.2 hk

theorem heatScreens (d : Direct.List) (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ n in atTop,
      let m := p.heatCandidate φ W B d n
      Screens W φ m 2 B (Gauge.crudePrice m + 13) ∧
      Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13) ∧
      Screens W φ m.half.half 2 B (Gauge.crudePrice m.half.half + 13) := by
  let m := p.heatScheme φ W B
  obtain ⟨K,hK,hu,h⟩ := capacity p.positive p.tiny
  obtain ⟨K',hK',hu',h'⟩ := capacity_half p.positive p.tiny
  obtain ⟨K₂,hK₂,hu₂,h₂⟩ := capacity_quarter p.positive p.tiny
  exact (finite_scores W φ m (Gauge.crudePrice m + 13)
    (L := 2) (by norm_num) hB hT hK hu (reduced_margin h) (p.heatWidth_nonneg φ W B) d).and
    ((finite_scores W φ m.half (Gauge.crudePrice m.half + 13)
      (L := 2) (by norm_num) hB hT hK' hu' (reduced_margin h') (p.heatWidth_nonneg φ W B) d).and
      (finite_scores W φ m.half.half (Gauge.crudePrice m.half.half + 13)
        (L := 2) (by norm_num) hB hT hK₂ hu₂ (reduced_margin h₂) (p.heatWidth_nonneg φ W B) d))

end Parameters
end Critical.Shield.Alarm.Selection
