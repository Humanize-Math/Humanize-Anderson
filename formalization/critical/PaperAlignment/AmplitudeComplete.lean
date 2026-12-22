import PaperAlignment.AmplitudeRun
import PaperAlignment.DecayComplete

/-! Talenti is taken directly from FixedMass. The only extra scalar
check on a selected physical board is symmetry of four columns. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance amplitudeActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {φ W u d s m}

theorem TestedEstimates.scalar_strips {β : ℝ} {p : Parameters α ρ β} (h : TestedEstimates φ W p) :
    ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
      β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
      m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ ScalarStrips φ W m B := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  refine (h.2.and_eventually (hc'.and
    ((eventually_gt_atTop (0:ℝ)).and ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      (Gauge.exists_large (β := p.readout.s.β) W φ))))).mono ?_
  rintro b ⟨⟨l,hr⟩,hhalf,hb,h₁,h₃⟩
  obtain ⟨n,⟨G,hs⟩,hc,h₀,_⟩ :=
    (hr.and_eventually (calibrated_heat φ W p hT hprice hb l)).exists
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.heatCandidate φ W b l n).H := by rw [hc.score]; norm_num
  have hs₀ := Gauge.strong_safe g hh hb (h₀.clipping hhalf) hc.gap.le p.tiny hT
    (h₃ _ _ hc.step) hc.screens
  exact ⟨p.heatSeed φ W b,p.heatCandidate φ W b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,Gauge.initial_on_strips W φ _ g.profiles b p.tiny hs₀,
    hs.scalar_strips g (h₀.clipping hhalf) hs₀
      (Gauge.covered g hh hb h₁ hc.gap.le p.tiny hT (h₃ _ _ hc.step) hc.screens)⟩

theorem paper_scalar_strips (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ ScalarStrips φ W m B := by
  obtain ⟨a,b,hr⟩ := motion_complete φ W FixedMass.talenti_sharp_sobolev_four
  refine hr.mono ?_
  rintro β ⟨_,he⟩
  exact he.scalar_strips

#print axioms paper_scalar_strips
end Critical.Trajectory.Chart
