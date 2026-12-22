import Critical.ClockObservedOperator
/-! Preserve both endpoint time and physical value throughout calibration. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance clockTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem TreeData.keep_value (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {K L R y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R →
      ∀ p : s.TreeData x K N δ, p.Aligned y rates J →
      ∃ u : s.Trimmed x K N δ, u.Aligned y rates ∧ u.finish = p.finish ∧ u.finalValue = p.finalValue := by
  filter_upwards [TreeData.certify h hb d hδ,GeneratorData.certify h hb d,
    FourierData.certify h hb d,ModeData.certify h hb d,Resolved.certify h hb d,
    Integrated.certify h hb d] with N h₁ h₂ h₃ h₄ h₅ h₆
  intro K L R y s x hl hu hx hi ht p hp
  obtain ⟨a,ha,ta,va⟩ := h₁ hl hu hx hi ht p hp
  obtain ⟨b,hb',tb,vb⟩ := h₂ hl hu hx hi ht a ha
  obtain ⟨c,hc,tc,vc⟩ := h₃ hl hu hx hi ht b hb'
  obtain ⟨e,he,te,ve⟩ := h₄ hl hu hx hi ht c hc
  obtain ⟨f,hf,tf,vf⟩ := h₅ hl hu hx hi ht e he
  obtain ⟨g,hg,tg,vg⟩ := h₆ hl hu hx hi ht f hf
  exact ⟨g,hg,tg.trans (tf.trans (te.trans (tc.trans (tb.trans ta)))),
    vg.trans (vf.trans (ve.trans (vc.trans (vb.trans va))))⟩

theorem TreeData.operator_value (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hj : 0 ≤ J) (r : Trajectory.Rules) (hd : r.δ ≤ 1/100) :
    ∀ᶠ N in atTop, ∀ {L R y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R → y < 0 →
      ∀ p : s.TreeData x r.K N r.δ, p.Aligned y rates J →
      ∃ e : TwoLoop.Endpoint, AtPoint e L x ∧
        OperatorReading φ (Seed.copy W 0) e x r.K N r.δ ∧ e.run.time e.run.n = p.finish ∧
          e.run.value e.run.n = p.finalValue := by
  filter_upwards [TreeData.keep_value h hb d r.power,Trimmed.project h hb d hj,
    Projected.residual_window W φ m d.profiles B J hj,
    Projected.centered_initial W φ m B J hj,initial_readings W φ m B J hj,
    eventually_ge_atTop (2:ℝ)] with N hm hp hr hi hv hN
  intro L R y s x hl hu hx hw ht hy p ha
  obtain ⟨a,ha,ta,va⟩ := hm hl hu hx hw ht p ha
  obtain ⟨b,hb',hs,h₁,_,hω,hb₀,tb,vb⟩ := hp hl hu
    (hd.trans (by norm_num : (1:ℝ)/100 ≤ 1/2)) hx hw ht a ha
  obtain ⟨h₂,h₃⟩ := b.windows hb₀
  have hc := b.centered_of_residual hb' hx hN hl hu h₁ hω
    (hd.trans (by norm_num : (1:ℝ)/100 ≤ 1))
    (hr hx b hl hu r.basic.1 r.power hd hw ht hs h₂ h₃)
  obtain ⟨e,he,hf,te,ve⟩ := b.initial hb' hx hN hs hy
    (hi hx b hl r.basic.1 r.power hd hw ht hs hc)
  exact ⟨e,he,hv s hx hl r.basic.1 r.power hd hw ht he hf,te.trans (tb.trans ta),
    ve.trans (vb.trans va)⟩

end Gauge
end Critical.Shield.Method.Vary
