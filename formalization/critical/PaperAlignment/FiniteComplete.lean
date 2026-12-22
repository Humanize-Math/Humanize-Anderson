import PaperAlignment.DampedComplete
import PaperAlignment.FiniteCapped

/-! A common concrete screening method with the finite-part and direction estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance clockMainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ClockFamily (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method a.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, CappedClocks W φ m B J R ∧
    ∃ (r : Contact.Rates) (e : Method.TailRange),
      Method.PeelControl W φ a m 2 B J r e ∧
      ∀ v : Rules, ∀ᶠ N in atTop, Gain W φ m B J R (r.height φ β J) N v

theorem clock_family (g : Alarm.Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : a.δ ≤ β) (hu : β ≤ 1/100000000) :
    ClockFamily W φ m B := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨k,hp,hg⟩ := ((uniform_closed W φ m 2 (by norm_num) g hb hT).and
    (gains W φ m g hh hb hδ hu hT)).exists
  filter_upwards [hg] with R hR
  filter_upwards [hR,eventually_ge_atTop (0:ℝ)] with J hJ hj
  obtain ⟨e,he,_⟩ := hp J
  exact ⟨capped_clocks he hb g hj hu hJ,rateAt k,e,he,hJ⟩

theorem ReferenceEstimates.clock_fields {β : ℝ} {p : Parameters α ρ β} (h : ReferenceEstimates φ W p) :
    ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
      β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
      m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ DampedFields W φ m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B := by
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
  exact ⟨p.heatSeed φ W b,p.heatCandidate φ W b l n,hc.step,hc.gap.le,hc.family,by rw [hc.score];norm_num,
    hc.basis,Gauge.initial_on_strips W φ _ g.profiles b p.tiny hs₀,
    dampedFields (calibrated_damped hc hb p.tiny hT h₁ h₂ (h₃ _ _ hc.step) hseed'
    hseed₂ hp₂ h₀ h₀' h₀₂ hhalf (hr'.mono fun _ hR => hR.mono fun _ hJ {C} => hJ (C := C) h.1)
    hp h.1 hs) (by linarith only [p.tiny]),p.tiny,hb,
    clock_family g hh hb hc.gap.le p.tiny⟩

theorem paper_clock_fields (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ α > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ DampedFields W φ m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B := by
  obtain ⟨a,b,hr⟩ := ((grid_bounds_complete φ W FixedMass.talenti_sharp_sobolev_four).family
    FixedMass.talenti_sharp_sobolev_four).reference FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,p,_⟩ := hr.exists
  refine ⟨a,p.rate,hr.mono ?_⟩
  rintro β ⟨_,he⟩
  exact he.clock_fields

end Critical.Trajectory.Chart
