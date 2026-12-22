import Critical.ScorePlan
import Critical.PathShootingMotion

/-! The finite table, spatial separation and clipping-independent
exponent are selected here. The path estimates can be checked for
any admissible choice after these uniform constants are fixed. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance scoreShootingChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


def ScreenedRuns : Prop :=
  ∀ᶠ H : ℝ in atTop, ∃ᶠ B in atTop, ∀ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ → s.δ ≤ d.s.β → Nonempty (Alarm.Family m) → 103 < m.H →
    m.ReadyBasis φ (2+1) B → Gauge.crudePrice m + 2 ≤ H →
    Alarm.Selection.Screens W φ m 2 B (Gauge.crudePrice m + 13) →
    ∃ᶠ l in atTop, ShootingRuns φ W u d s m B (rateAt l)

def ScreenedMotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α : ℝ) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ ScreenedRuns φ W u d

theorem available (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ H : ℝ in atTop, ∀ B : ℝ, 0 < B → ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
      d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
      m.ReadyBasis φ (2+1) B ∧ Gauge.crudePrice m + 2 ≤ H ∧
      Alarm.Selection.Screens W φ m 2 B (Gauge.crudePrice m + 13) := by
  obtain ⟨H,_,hh⟩ := Alarm.Selection.make d.positive hu W φ hT
  filter_upwards [eventually_ge_atTop H] with R hR B hb
  obtain ⟨s,m,hd,hδ,g,hp,ha,hc,hs⟩ := hh B hb
  exact ⟨s,m,hd,hδ,g,hp,ha,hc.trans hR,hs⟩

variable {φ W u d}

theorem ScreenedRuns.shooting (h : ScreenedRuns φ W u d) (hu : d.s.β ≤ 1/100000000)
    (hT : TalentiSharpSobolev4) : ShootingMotionInputs φ W u d := by
  obtain ⟨H,hH,hh,h'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((available φ W d hu hT).and h)).exists
  refine ⟨H,hH,(h'.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_⟩
  rintro B ⟨hr,hb⟩
  obtain ⟨s,m,hd,hδ,g,hp,ha,hc,hs⟩ := hh B hb
  exact ⟨s,m,hd,hδ,g,hp,ha,hc,hs,hr s m hd hδ g hp ha hc hs⟩

theorem ScreenedMotionFamily.shooting (h : ScreenedMotionFamily φ W u)
    (hT : TalentiSharpSobolev4) : ShootingMotionFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨α,d,rfl,hp,hs,hr,h⟩,hu⟩
  exact ⟨α,d,rfl,hp,hs,hr,h.shooting hu hT⟩

end Critical.Trajectory.Chart
