import Critical.ClockTwistTests

/-! Follow a single tree observation through the covariance and
cumulant estimates. Every reduction preserves its time exactly. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleTimeIntegratedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical



theorem TreeData.trim (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {K L R y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R →
      ∀ p : s.TreeData x K N δ, p.Aligned y rates J →
      ∃ u : s.Trimmed x K N δ, u.Aligned y rates ∧ u.finish = p.finish := by
  filter_upwards [TreeData.certify h hb d hδ,GeneratorData.certify h hb d,
    FourierData.certify h hb d,ModeData.certify h hb d,Resolved.certify h hb d,
    Integrated.certify h hb d] with N h₁ h₂ h₃ h₄ h₅ h₆
  intro K L R y s x hl hu hx hi ht p hp
  obtain ⟨a,ha,ta,_⟩ := h₁ hl hu hx hi ht p hp
  obtain ⟨b,hb',tb,_⟩ := h₂ hl hu hx hi ht a ha
  obtain ⟨c,hc,tc,_⟩ := h₃ hl hu hx hi ht b hb'
  obtain ⟨e,he,te,_⟩ := h₄ hl hu hx hi ht c hc
  obtain ⟨f,hf,tf,_⟩ := h₅ hl hu hx hi ht e he
  obtain ⟨g,hg,tg,_⟩ := h₆ hl hu hx hi ht f hf
  exact ⟨g,hg,tg.trans (tf.trans (te.trans (tc.trans (tb.trans ta))))⟩

end Gauge
end Critical.Shield.Method.Vary
