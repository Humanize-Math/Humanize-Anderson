import PaperAlignment.SecantClipped
import PaperAlignment.SecantTested

/-! Retain the clipping bounds in the same choice of the heat method. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance secantInputsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {φ W u d s}


variable {β : ℝ} {a : Seed.Plan β} {m : Method a.setup}

theorem paper_secant_tests (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ α > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ DetectorFields W φ m B α ∧
        SingleDetectorFields W φ m B α ∧ IntegerDetectorFields W φ m B α ∧
        ClosedPowerFields W φ m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B ∧ Gauge.MeasuredSecants W φ m B ∧
        Gauge.TestedSecants W φ m B := by
  obtain ⟨a,b,hr⟩ := ((grid_bounds_complete φ W FixedMass.talenti_sharp_sobolev_four).family
    FixedMass.talenti_sharp_sobolev_four).reference FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,p,_⟩ := hr.exists
  refine ⟨a,p.rate,hr.mono ?_⟩
  rintro β ⟨p₀,he⟩
  refine (he.clipped_joint.and_eventually (Gauge.prepared_secants W φ p₀.tiny)).mono ?_
  rintro B ⟨⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf,hu,hb,hc,hl,hr⟩,hs⟩
  have hp := (dampedFields hf (by linarith only [hu])).power hu hb hd.some hc
  have hv := detector_fields hf hu hb hd.some hc
  have h₀ := Gauge.measured_secants hd.some h₄.normalized h₃ hb h₂ hu hl hr hc
      (hs s m hd.some h₃ h₁ h₂ h₄.normalized hb hl hr hc)
  exact ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hv,hv.single,hv.single.integers,hp.closed hu hb,hu,hb,hc,
    h₀,Gauge.tested_secants hd.some h₄.normalized h₃ hb h₂ hu hl hr hc h₀⟩

end Critical.Trajectory.Chart
