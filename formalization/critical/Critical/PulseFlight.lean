import Critical.PulseRuns
import Critical.PathFlightMotion

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance pulseFlightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {κ : ℝ}

open Alarm.Selection

variable {φ W d s m}

theorem PulseSectionRuns.flight {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : PulseSectionRuns φ W d s m B κ hu) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H)
    (h₁' : Gauge.HeatSource W φ m.half B H)
    (h₂' : Gauge.HeatSource W φ m.half.half B H)
    (hk : 0 < κ) (hκ : 8000000*(d.s.β/2) < 3*κ) :
    FlightRuns φ W d s m B hu := by
  have hh := PulseRunsWith.calibrated
    (finish:=fun J R r => Batch.SectionControl W φ m B J R r κ)
    h hc hB hT h₁ hhalf h₃ hseed hseed₂ h₀ h₁' h₂'
  exact (hh.calibrated hc hB hT h₁ hhalf h₃ hseed h₀).flight
    fun _ _ _ he hg => ⟨κ,hk,hκ,Or.inr he,hg⟩

theorem PulseSectionMotionEstimates.flight {α b β : ℝ} {p : Parameters α b β}
    (h : PulseSectionMotionEstimates φ W p κ) (hT : TalentiSharpSobolev4)
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hk : 0 < κ) (hκ : 8000000*(β/2) < 3*κ) :
    FlightEstimates φ W p := by
  refine ⟨hα,Filter.Eventually.frequently ?_⟩
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hh : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  filter_upwards [h,hh,seed_range (β:=β/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    seed_range (β:=β/2/2) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64),
    Gauge.exists_large (β := p.readout.s.β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hB hhalf hseed hseed₂ h₁ h₃ hb
  obtain ⟨l,hl⟩ := hB
  refine ⟨l,(hl.and_eventually (calibrated_heat φ W p hT hprice hb l)).mono ?_⟩
  rintro n ⟨hr,hc,h₀,h₁',h₂',_⟩
  exact hr.flight hc hb hT h₁ hhalf (h₃ _ _ hc.step) hseed hseed₂ h₀ h₁' h₂' hk hκ

end Critical.Trajectory.Chart


