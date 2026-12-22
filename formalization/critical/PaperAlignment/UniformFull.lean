import PaperAlignment.UniformWitness
import PaperAlignment.UniformTracks
import PaperAlignment.TargetFull

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance uniformFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem constant_trial_rates_to_raw {β : ℝ} {a : Seed.Plan β} {m : Method a.setup} {R B : ℝ}
    (h : Gauge.Board.ConstantTrialRates W φ m B R) : Gauge.Board.SafeRawTrialRates W φ m B R := by
  unfold Gauge.Board.ConstantTrialRates at h
  unfold Gauge.Board.SafeRawTrialRates
  filter_upwards [h] with J h θ hθ hθ'
  filter_upwards [h θ hθ hθ'] with M h
  filter_upwards [h] with S ⟨Q,hQ,h⟩
  filter_upwards [h, (tendsto_rpow_atTop (show (0:ℝ) < 1/50 by norm_num)).eventually
    (eventually_ge_atTop Q)] with L ht hl
  exact ht.trial hl

theorem paper_linearized_flow {ε : ℝ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < β ∧ β ≤ 1/100000000 ∧
      ∀ᶠ B in atTop, 0 < B ∧ InputMethods W φ β B δ ε ∧
        ∃ (s : Seed.Plan β) (m : Method s.setup),
          β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
          (∀ᶠ L in atTop, Nonempty (Method.Vary.Gauge W φ m B L)) ∧
          ClockFamily W φ m B ∧ Gauge.NaturalFlows W φ m B ∧ Gauge.OpenFlows W φ m B δ ε := by
  let δ := min (ε/16) (1/100000)
  have hδ : 0 < δ := by unfold δ; positivity
  have hξ' : δ ≤ 1/100000 := min_le_right _ _
  have hδ' : δ < 1/200 := by linarith only [hξ']
  have hε : 2*δ+δ ≤ ε/4 := by linarith only [he,show δ ≤ ε/16 from min_le_left _ _]
  refine ⟨δ,hδ,?_⟩
  filter_upwards [parameters (by norm_num : (0:ℝ) < 1/40) (by norm_num)
    (by norm_num : (0:ℝ) < 1/10000) (by norm_num)] with β p
  refine ⟨p.positive,p.tiny,?_⟩
  filter_upwards [uniform_witness φ W p hδ hξ' hδ' hδ.le,
    Gauge.cross_budgets W φ p.tiny, Gauge.exists_large (β:=β) W φ]
    with B ⟨s,m,h₁,h₂,hd,h₃,hb,_,_,_,hc,h₀,hfamily,hfree,hstrips,horbit,hw⟩ hcross hg
  have hbase := hw.mono fun _ hr => And.intro hr.1 (constant_trial_rates_to_raw hr.2)
  have hall := Gauge.natural_flows hfamily hfree hstrips hw
  have full := Gauge.full_secants hb hd.some hfamily h₀ hc hδ hδ hδ' horbit hbase
  have jets := Gauge.target_tracks hb hd.some hfamily h₀ hc hδ hδ hδ' hfree hstrips horbit hbase
  refine ⟨hb,?_,s,m,h₁,h₂,hd,h₃,hg s m h₁,hc,hall,jets.no_cap hstrips he hε⟩
  intro q q' v v' d hh ha hq d' hh' ha' hq'
  refine Gauge.StripComparison.input ?_ (by linarith only [p.tiny])
  exact (Gauge.mixed_secants hfamily full (hg s m h₁)
    (hcross s q m v hd.some h₃ h₁ h₂ d hh ha hq)
    (hcross s q' m v' hd.some h₃ h₁ h₂ d' hh' ha' hq')).strip he (by linarith only [hε,he])

#print axioms paper_linearized_flow
end Critical.Trajectory.Chart
