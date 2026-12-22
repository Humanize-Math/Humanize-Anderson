import Critical.GridBounds
import Critical.SweepCandidate
import Critical.MeterTrialSolution
import Critical.TangentSweepGrid
import Critical.SpatialRestartCandidate
import Critical.ScoreHeatAligned
import Critical.TransitGateActual
import Critical.AnnulusFreeRareLimit

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance movingGridCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]


theorem moving_grid_complete {α b β : ℝ} (p : Parameters α b β) (hT : TalentiSharpSobolev4) :
    MovingGrid φ W p := by
  filter_upwards [p.sensorSetup φ W,p.restart_cover φ W hT,p.candidate_sweep_clipping φ W,
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℝ)] with B hs hr hclip hseed hhalf hquarter hB l
  filter_upwards [hr l,calibrated_heat φ W p hT (le_refl _) hB l] with n hcover ht
  let m := p.heatCandidate φ W B l n
  let q := p.heatSeed φ W B
  obtain ⟨hc,h₁,h₂,h₃,_⟩ := ht
  obtain ⟨family⟩ := hc.family
  obtain ⟨hc₁,hc₂,hc₃⟩ := hclip l n
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hstep : β ≤ 10*q.δ := hc.step
  have hg := gate_gauges m hstep hseed
  have hg₂ := gate_gauges m.half (show β/2 ≤ 10*q.half.δ by
    change β/2 ≤ 10*q.δ
    linarith only [hstep,p.positive]) hhalf
  have hg₃ := gate_gauges m.half.half (show β/2/2 ≤ 10*q.half.half.δ by
    change β/2/2 ≤ 10*q.δ
    linarith only [hstep,p.positive]) hquarter
  have h := hs l n
  have hlines := h.trial_lines hcover hB family hc.basis.normalized hT hh hc.gap.le
    p.tiny hg hc.screens Tangent.FreeSum.rare_volume
  have hgrid := h.sweep_grid hcover hB family hc.basis.normalized hT hh hc.half_gap.le
    p.tiny hg hg₂ hg₃ hc.screens h₁ h₂ h₃ hc₁ hc₂ hc₃ hlines
  filter_upwards [hgrid] with R hR
  refine hR.frequently.mono fun J hJ => hJ.frequently.mono fun C hC => ?_
  let θ : ℝ := 1/5000000000
  have hθ : 0 < θ := by unfold θ; norm_num
  obtain ⟨M,hM,c,F,hc',hF,hslots⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (hC θ hθ le_rfl)).exists
  refine ⟨θ,hθ,le_rfl,M,hM,c,hc',F,hF,?_⟩
  intro i _
  refine ⟨⌈2/θ⌉₊,?_,hslots i _⟩
  rw [mul_comm]
  exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)

end Critical.Trajectory.Chart
