import PaperAlignment.TargetJoint
import PaperAlignment.TargetOpen
import PaperAlignment.MassComparisonInput

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance targetFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000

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


def InputMethods (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (β B δ ε : ℝ) : Prop :=
  ∀ (q q' : Seed.Plan β) (m : Method q.setup) (m' : Method q'.setup),
    Alarm.Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
    Alarm.Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β →
    Gauge.InputComparison W φ m m' B δ ε

theorem paper_open_flow {ε : ℝ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β ∧ β ≤ 1/100000000 ∧
      ∀ᶠ B in atTop, 0 < B ∧ InputMethods W φ β B δ ε ∧
        ∃ (s : Seed.Plan β) (m : Method s.setup),
          β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
          (∀ᶠ L in atTop, Nonempty (Method.Vary.Gauge W φ m B L)) ∧
          ClockFamily W φ m B ∧ Gauge.OpenFlows W φ m B δ ε := by
  let δ := min (ε/16) (1/100000)
  have hδ : 0 < δ := by unfold δ; positivity
  have hξ' : δ ≤ 1/100000 := min_le_right _ _
  have hδ' : δ < 1/200 := by linarith only [hξ']
  have hε : 2*δ+δ ≤ ε/4 := by linarith only [he,show δ ≤ ε/16 from min_le_left _ _]
  refine ⟨δ,hδ,?_⟩
  filter_upwards [parameters (by norm_num : (0:ℝ) < 1/40) (by norm_num)
    (by norm_num : (0:ℝ) < 1/10000) (by norm_num)] with β p
  refine ⟨p.positive,p.tiny,?_⟩
  filter_upwards [target_witness φ W p hδ hξ' hδ' hδ.le,
    Gauge.cross_budgets W φ p.tiny, Gauge.exists_large (β:=β) W φ]
    with B ⟨s,m,h₁,h₂,hd,h₃,hb,hc,h₀,hfamily,hfree,hstrips,horbit,hw⟩ hcross hg
  have full := Gauge.full_secants hb hd.some hfamily h₀ hc hδ hδ hδ' horbit hw
  have jets := Gauge.target_tracks hb hd.some hfamily h₀ hc hδ hδ hδ' hfree hstrips horbit hw
  refine ⟨hb,?_,s,m,h₁,h₂,hd,h₃,hg s m h₁,hc,jets.no_cap hstrips he hε⟩
  intro q q' v v' d hh ha hq d' hh' ha' hq'
  refine Gauge.StripComparison.input ?_ (by linarith only [p.tiny])
  exact (Gauge.mixed_secants hfamily full (hg s m h₁)
    (hcross s q m v hd.some h₃ h₁ h₂ d hh ha hq)
    (hcross s q' m v' hd.some h₃ h₁ h₂ d' hh' ha' hq')).strip he (by linarith only [hε,he])

#print axioms paper_open_flow
end Critical.Trajectory.Chart
