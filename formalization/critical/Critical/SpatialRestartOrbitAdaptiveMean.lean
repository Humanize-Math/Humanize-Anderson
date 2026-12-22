import Critical.SpatialRestartOrbitAdaptiveStrip
import Critical.TransitArcMotionReady
import Critical.TransitArcSpanColumns

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open Shield.Alarm.Mass
open scoped FixedMass
set_option maxHeartbeats 600000

variable {ξ ε κ δ β B N M A : ℝ}


variable {C α γ : ℝ}

theorem MotionWindow.decrease {L H c α' : ℝ} (h : MotionWindow δ B L H c C α ξ N)
    (hp : 0 < α') (ha : α' ≤ α) : MotionWindow δ B L H c C α' ξ N := by
  obtain ⟨D,β,γ,K,F,base,rule,hr,hb⟩ := h
  have he := hb.scale
  refine ⟨D,β,γ,K,F,base,rule,hr,⟨⟨hp,?_,?_,he.large,he.cost,he.price,he.cheap,
    he.distant,he.smaller⟩,?_,ha.trans hb.samples,hb.width,hb.inside,hb.cheap,hb.cost,hb.small⟩⟩
  · linarith only [ha,he.space]
  · linarith only [hp]
  linarith only [ha,hb.space]

theorem MeanWindow.adaptive (hc : 0 ≤ C) (ha : 0 < α) (hx : 0 < ξ) (he : 0 < ε)
    (hu : 512*ε ≤ ξ) : ∀ᶠ N in atTop, MeanWindow β B ξ δ C α N →
      MeanWindow β B ξ δ C (α/N^ε) N := by
  obtain ⟨ρ,hr,hf⟩ := adaptive_strip hc ha hx he hu
  filter_upwards [hf,eventually_ge_atTop (1:ℝ)] with N h hN h₀
  obtain ⟨⟨D,β₀,γ,K,β₁,b,r,w,s⟩,g,_⟩ := h₀
  have hp := zero_lt_one.trans_le hN
  have hl := div_le_self ha.le (Real.one_le_rpow hN he.le)
  refine ⟨⟨D,β₀,γ,K,β₁,b,r,w,⟨by positivity,?_,?_,s.large,s.cost,s.price,s.cheap,
    s.distant,s.smaller⟩⟩,g,ρ/N^ε,by positivity,h⟩
  · linarith only [hl,s.space]
  linarith only [hl,s.base]

end Critical.LinearFlow.Meter

namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitAdaptiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J α α' C ξ R : ℝ} {q : Plan β} {m : Method q.setup}
  [StandardBorelSpace Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem MotionReady.decrease (h : MotionReady W φ m B ξ C α N)
    (hp : 0 < α') (ha : α' ≤ α) : MotionReady W φ m B ξ C α' N := by
  intro A hN s x h₀ y p hl hu hτ
  obtain ⟨u,v,L,H,c,hn,e,g⟩ := h hN h₀ p hl hu hτ
  exact ⟨u,v,L,H,c,hn,e.decrease hp ha,g⟩

omit [Nonempty Ω] in
theorem SpanColumns.decrease (h : SpanColumns W φ m B J R ξ N C α)
    (hn : 1 ≤ N) (ha : α' ≤ α) : SpanColumns W φ m B J R ξ N C α' := by
  intro A s hl hu x hx hk hs y p hz hy hv hτ
  have hh := h s hl hu hx hk hs p hz hy hv hτ
  refine ⟨hh.size,?_⟩
  intro z L hL u hd
  refine (hh.localize z L hL u hd).mono ?_
  have hN := zero_lt_one.trans_le hn
  have ht := RealAxis.HeatSymbol.time_pos (-y)
  have he : 0 < LinearFlow.Meter.legLimit (ξ/4) N := by
    unfold LinearFlow.Meter.legLimit
    positivity
  have hd' : 0 ≤ L := (mul_nonneg he.le (Real.sqrt_nonneg (RealAxis.HeatSymbol.time (-y)))).trans hL
  have hb : 0 < LinearFlow.Meter.blockScale (Real.sqrt (RealAxis.HeatSymbol.time (-y))) :=
    by unfold LinearFlow.Meter.blockScale; positivity
  gcongr

end Critical.Shield.Method.Vary.Gauge.Room

