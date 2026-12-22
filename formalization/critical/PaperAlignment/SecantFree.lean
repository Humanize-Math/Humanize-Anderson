import PaperAlignment.CommonEndpointPaper
import PaperAlignment.SecantLift
import Critical.TransitLevelFree

/-! Retain the clipping bounds in the same choice of the heat method. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance secantFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def FreeFamily (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method a.setup) (B : ℝ) : Prop :=
  ∀ R : ℝ, ∀ᶠ J in atTop, ∀ᶠ L in atTop, ∀ (v : Gauge W φ m B L)
    {x : Body} {u : ℝ}, Body.Safe β J L x → Method.MeanPath.Interior (v.sample x) P R u →
      v.FreeLevel x

theorem ReferenceEstimates.free_joint {β : ℝ} {p : Parameters α ρ β} (h : ReferenceEstimates φ W p) :
    ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
      β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
      m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ DampedJoint φ W m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B ∧
      Alarm.OffBall.Clipping W φ 64 B ∧ Alarm.OffBall.Clipping W φ (|m.badRate|+12) B ∧
      FreeFamily W φ m B := by
  have hT := FixedMass.talenti_sharp_sobolev_four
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
  refine ((h.2.and_eventually hw).and_eventually (hc'.and (seeds.and ((eventually_gt_atTop (0:ℝ)).and
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      ((Alarm.OffBall.clipping W φ hH).and (Gauge.exists_large (β := p.readout.s.β) W φ))))))).mono ?_
  rintro b ⟨⟨⟨l,hr⟩,hw⟩,hhalf,⟨hseed,hseed',hseed₂⟩,hb,h₁,h₂,h₃⟩
  obtain ⟨n,⟨G,hs⟩,hc,h₀,h₀',h₀₂,hp,hp₂⟩ :=
    (hr.and_eventually (calibrated_heat φ W p hT hprice hb l)).exists
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.heatCandidate φ W b l n).H := by rw [hc.score]; norm_num
  have hr' := hw _ hc.basis hseed g hh hb hc.step hc.gap.le p.tiny hT h₁
  have hs₀ := Gauge.strong_safe g hh hb (h₀.clipping hhalf) hc.gap.le p.tiny hT
    (h₃ _ _ hc.step) hc.screens
  refine ⟨p.heatSeed φ W b,p.heatCandidate φ W b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,Gauge.initial_on_strips W φ _ g.profiles b p.tiny hs₀,
    calibrated_damped hc hb p.tiny hT h₁ h₂ (h₃ _ _ hc.step) hseed'
    hseed₂ hp₂ h₀ h₀' h₀₂ hhalf (hr'.mono fun _ hR => hR.mono fun _ hJ {C} => hJ (C := C) h.1)
    hp h.1 hs,p.tiny,hb,
    clock_family g hh hb hc.gap.le p.tiny,h₁,?_,Gauge.free_levels (h₀.clipping hhalf)
      (Gauge.cores g hh hb hc.gap.le p.tiny hT hc.screens)⟩
  have hh' := Gauge.crudePrice_ge (p.heatCandidate φ W b l n)
  obtain ⟨T,ht⟩ := h₂
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [h₀.clip,hh']) i.length_pos.le))⟩

end Critical.Trajectory.Chart
