import Critical.MeasuredRuns
import Critical.ScoreAligned

/-! The finite table is selected on the actual schedule. The remaining
hypotheses refer to the measured block estimates, the physical path
profiles and the endpoint comparisons. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance rsMeasuredChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

def TableEstimates {β : ℝ} (p : Parameters α ρ β) : Prop :=
  ∃ᶠ b in atTop, ∃ l : Alarm.Direct.List, ∃ᶠ n in atTop,
    ∃ᶠ k in atTop, MeasuredRuns φ W u p.readout (p.seed φ b)
      (p.candidate φ b l n) b (rateAt k) p.tiny

def MeasuredMotionFamily : Prop :=
  ∃ α b, ∃ᶠ β in 𝓝[>] (0:ℝ), ∃ p : Parameters α b β, TableEstimates φ W u p

variable {φ W u d s m} [StandardBorelSpace Ω] [Nonempty Ω]

theorem calibrated_runs {H : ℝ} (hc : Calibrated φ W d s m B H) (hB : 0 < B)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (h : ∃ᶠ k in atTop, MeasuredRuns φ W u d s m B (rateAt k) hu) :
    ∃ᶠ k in atTop, ShootingRuns φ W u d s m B (rateAt k) := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  refine (h.and_eventually ((uniform_closed W φ m 2 (by norm_num) g hB hT).and
    (gains W φ m g hh hB hc.gap.le hu hT))).mono ?_
  rintro k ⟨hk,hp,hg⟩
  exact hk.shooting hB g (fun J => by obtain ⟨e,he,_⟩ := hp J; exact ⟨e,he⟩) hg

theorem TableEstimates.inputs {β : ℝ} {p : Parameters α ρ β} (h : TableEstimates φ W u p)
    (hT : TalentiSharpSobolev4) : ShootingMotionInputs φ W u p.readout := by
  obtain ⟨H,hH,hh⟩ := ((eventually_ge_atTop (0:ℝ)).and (calibrated φ W p hT)).exists
  refine ⟨H,hH,(h.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_⟩
  rintro b ⟨⟨l,hr⟩,hb⟩
  obtain ⟨n,hs,hc⟩ := (hr.and_eventually (hh b hb l)).exists
  exact ⟨p.seed φ b,p.candidate φ b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,hc.price,hc.screens,calibrated_runs hc hb p.tiny hT hs⟩

theorem MeasuredMotionFamily.shooting (h : MeasuredMotionFamily φ W u)
    (hT : TalentiSharpSobolev4) : ShootingMotionFamily φ W u := by
  obtain ⟨a,b,hr⟩ := h
  obtain ⟨_,p,_⟩ := hr.exists
  refine ⟨a,p.rate,hr.mono ?_⟩
  rintro β ⟨hp,he⟩
  exact ⟨a,hp.readout,rfl,le_refl 63,le_rfl,hp.upper,he.inputs hT⟩

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance rsMeasuredChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_measured_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.MeasuredMotionFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_shooting_motion hT (h.shooting hT)

theorem critical_window_measured_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.MeasuredMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_measured_motion hT h).family

theorem theorem_1_1_from_measured_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.MeasuredMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_measured_motion hT h).change_noise V

end Critical
