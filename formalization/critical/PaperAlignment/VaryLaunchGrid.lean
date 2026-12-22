import Critical.PathTestedMotion
import PaperAlignment.VaryLaunchCalibrated

/-! No matrix-specific assumption on the random field is needed to choose
the clip, heating scheme and the constants in the anisotropic shooting theorem. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsOpeningChartMotionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]


variable {ι : Type*} (l : Filter ι) (x : ι → VaryEndpoint.Frame)

def OpeningInputs : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ Gauge.crudePrice m + 2 ≤ H ∧
    ∃ᶠ j in atTop, OpeningRuns φ W u d s m B (rateAt j) l x

variable {l x}
variable {φ W u d s m}

theorem TestedEstimates.opening_inputs {β : ℝ} {p : Parameters α ρ β} (h : TestedEstimates φ W p)
    (hT : TalentiSharpSobolev4)
    (hx : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    OpeningInputs φ W u p.readout l x := by
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hL : (0:ℝ) ≤ 2 := by norm_num
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  have seeds := (seed_range (β := β) φ (Seed.copy W 0) hL).and
    ((seed_range (β := β/2) φ (Seed.copy W 0) hL).and
      (seed_range (β := β/2/2) φ (Seed.copy W 0) hL))
  have hw := end_windows W φ β
  have hstart := MatrixStart.starting (β := β) W φ hx
  have hbox := calibrate_closed W φ u p.tiny hT
  refine ⟨H,hH,(((h.2.and_eventually (hstart.and hbox)).and_eventually (hw.and (Gauge.supplied W φ))).and_eventually (hc'.and (seeds.and ((eventually_gt_atTop (0:ℝ)).and
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      ((Alarm.OffBall.clipping W φ hH).and (Gauge.exists_large (β := p.readout.s.β) W φ))))))).mono ?_⟩
  rintro b ⟨⟨⟨⟨l,hr⟩,hstart,hbox⟩,hw,hsup⟩,hhalf,⟨hseed,hseed',hseed₂⟩,hb,h₁,h₂,h₃⟩
  obtain ⟨n,⟨G,hs⟩,hc,h₀,h₀',h₀₂,hp,hp₂⟩ :=
    (hr.and_eventually (calibrated_heat φ W p hT hprice hb l)).exists
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.heatCandidate φ W b l n).H := by rw [hc.score]; norm_num
  have hr' := hw _ hc.basis hseed g hh hb hc.step hc.gap.le p.tiny hT h₁
  exact ⟨p.heatSeed φ W b,p.heatCandidate φ W b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,hc.price,calibrated_opening_runs hx (hstart _) (hbox _ _ hc.step hc.gap.le g hh) hc hb p.tiny hT h₁ h₂ (h₃ _ _ hc.step) hseed'
    hseed₂ hp₂ h₀ h₀' h₀₂ hhalf (hr'.mono fun _ hR => hR.mono fun _ hJ {C} => hJ (C := C) h.1)
    hp h.1 hs⟩


end Critical.Trajectory.Chart
