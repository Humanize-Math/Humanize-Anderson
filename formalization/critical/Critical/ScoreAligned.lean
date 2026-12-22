import Critical.ScoreSchedule
import Critical.ScoreShooting

/-! Synchronize the seed constants, readout parameters and finite
probe family at any sufficiently small stopping exponent. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance scoreAlignedChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B β b H : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



open Alarm.Selection

structure Calibrated (B H : ℝ) : Prop where
  step : d.s.β ≤ 10*s.δ
  half_gap : s.δ = d.s.β/2
  increment : s.g = d.s.β
  amplitude : s.M = 24
  power : s.p = 83
  readout : d.δ = s.δ
  loss : d.loss = s.setup.loss
  size : d.C = s.setup.C
  score : m.H = 104
  family : Nonempty (Alarm.Family m)
  basis : m.ReadyBasis φ (2+1) B
  price : Gauge.crudePrice m + 2 ≤ H
  screens : Screens W φ m 2 B (Gauge.crudePrice m + 13)

variable {φ W d s m} in
theorem Calibrated.gap (h : Calibrated φ W d s m B H) : s.δ < d.s.β :=
  h.half_gap.trans_lt (half_lt_self s.beta)

theorem calibrated (p : Alarm.Selection.Parameters α b β) (hT : TalentiSharpSobolev4) :
    ∀ᶠ H : ℝ in atTop, ∀ B : ℝ, 0 < B → ∀ l : Shield.Alarm.Direct.List, ∀ᶠ n in atTop,
      Calibrated φ W p.readout (p.seed φ B) (p.candidate φ B l n) B H := by
  filter_upwards [eventually_ge_atTop (Gauge.crudePrice (p.base φ)+2)] with H hH B hB l
  filter_upwards [p.candidate_screen φ B W l hB hT] with n hn
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,(p.loss φ B).symm,rfl,rfl,
    ⟨Alarm.Selection.family (p.width φ B) l n (p.scheme φ B)⟩,p.candidate_ready φ B l n,?_,hn⟩
  · change β ≤ 10*(β/2)
    linarith only [p.positive]
  · rw [p.candidate_price]
    exact hH

theorem aligned_plan (hα : 0 < α) (ha : 20*α ≤ 1) (hb : 0 < b) (hu : 100*b < α)
    (hT : TalentiSharpSobolev4) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∃ d : LocalPlan (α/2),
      d.s.β = β ∧ d.s.b = b ∧ d.s.ι = β/2000 ∧ d.s.n = 16002 ∧ d.power = 63 ∧
      ∀ᶠ H : ℝ in atTop, ∀ B : ℝ, 0 < B → ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
        Calibrated φ W d s m B H := by
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  filter_upwards [Alarm.Selection.parameters hα ha hb hu] with β p
  refine ⟨p.readout,rfl,rfl,rfl,rfl,rfl,?_⟩
  filter_upwards [calibrated φ W p hT] with H hH B hB
  obtain ⟨n,hn⟩ := (hH B hB l).exists
  exact ⟨p.seed φ B,p.candidate φ B l n,hn⟩

def AlignedRuns (α b β : ℝ) : Prop :=
  ∀ d : LocalPlan (α/2), d.s.β = β → d.s.b = b → d.s.ι = β/2000 →
    d.s.n = 16002 → d.power = 63 →
    ∃ᶠ H : ℝ in atTop, ∃ᶠ B in atTop, ∀ (s : Seed.Plan d.s.β) (m : Method s.setup),
      Calibrated φ W d s m B H → ∃ᶠ l in atTop, ShootingRuns φ W u d s m B (rateAt l)

variable {φ W u}

theorem aligned_motion (hT : TalentiSharpSobolev4) (hα : 0 < α) (ha : 20*α ≤ 1)
    (hb : 0 < b) (hu : 100*b < α)
    (h : ∃ᶠ β in 𝓝[>] (0:ℝ), AlignedRuns φ W u α b β) : ShootingMotionFamily φ W u := by
  refine ⟨α,hα,(h.and_eventually (aligned_plan φ W hα ha hb hu hT)).mono ?_⟩
  rintro β ⟨hr,d,hd,hs,hi,hn,hp,hc⟩
  refine ⟨α,d,hd,hp.ge,le_rfl,ha,?_⟩
  obtain ⟨H,hH,hh,hq⟩ := ((hr d hd hs hi hn hp).and_eventually
    ((eventually_ge_atTop (0:ℝ)).and hc)).exists
  refine ⟨H,hh,(hH.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_⟩
  rintro B ⟨hB,hB'⟩
  obtain ⟨s,m,a⟩ := hq B hB'
  have ht : 103 < m.H := by rw [a.score]; norm_num
  exact ⟨s,m,a.step,a.gap.le,a.family,ht,a.basis,a.price,a.screens,hB s m a⟩

theorem fixed_motion (hT : TalentiSharpSobolev4)
    (h : ∃ᶠ β in 𝓝[>] (0:ℝ), AlignedRuns φ W u (1/1000) (1/1000000) β) :
    ShootingMotionFamily φ W u :=
  aligned_motion (α := 1/1000) (b := 1/1000000) hT (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

end Critical.Trajectory.Chart
