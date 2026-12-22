import Critical.StripAllInward
import Critical.StripAlong

/-! Estimates at a moving length, uniform on the closed part of the strip. -/
noncomputable section
namespace Critical.Shield.Method.MeanPath
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open OffBall.Source.Scan
variable {a : Course (Space Ω) m} {i j : ℕ} {R A u x y : ℝ}

variable {rates : Contact.Rates}

structure Sound (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R A : ℝ)
    (rates : Contact.Rates) : Prop where
  inward : Inward a P R A
  orders : ∀ {y : ℝ} {j : ℕ}, Through a P y R → Face a y j →
    LowOrders a P j y (coupling a.i.strength a.i.ε) rates

theorem all_sound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop,
      ∀ M ≥ N, ∀ (s : Vary.Gauge W φ m B M) {x : State},
        Trajectory.Body.Safe β J M x →
        Sound (s.sample x) P R ((rateAt l).height φ β J) (rateAt l) := by
  filter_upwards [all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT,
    uniform_closed W φ m 2 (by norm_num) d hb hT] with l hi hp
  filter_upwards [hi] with R hi
  filter_upwards [hi] with J hi
  obtain ⟨e,he,_⟩ := hp J
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hi.and (he 1 zero_lt_one))
  filter_upwards [eventually_ge_atTop D] with N hN
  intro M hm s x hx
  obtain ⟨h₁,h₂⟩ := hD M (hN.trans hm)
  have h := h₁ _ (s.at_length x) (s.valid hx)
  refine ⟨h,?_⟩
  intro y j hs hj
  have hn := hs.near (by linarith only [h.large]) h.gap hj
  exact (h₂ _ (s.at_length x) (s.valid hx) j hj.bound y hj.inside hn
    (h.reliable.2 j hj.bound hn.1)).1

end Critical.Shield.Method.MeanPath
