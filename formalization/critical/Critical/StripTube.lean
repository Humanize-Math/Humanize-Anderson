import Critical.StripArc

/-! Working region for the actual solution. Observations from the
whole length interval, including its initial point, use a common set
of numerical thresholds. -/
noncomputable section
namespace Critical.Shield.Method.Vary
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
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

structure Tube (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop where
  mass : 0 < J
  radius : 0 < R
  high : massPrice φ B R < J
  wide : 64*J < N
  scale : 2*(φ.radius+3) < Real.exp N
  gauges : ∀ M ≥ N, Nonempty (Gauge W φ m B M)
  strength : ∀ M ≥ N, ∀ (_v : Gauge W φ m B M) {z : State},
    Trajectory.Body.Safe β J M z → z.2.1 * Real.sqrt M ∈ Ioo Real.pi (2*Real.pi)

theorem tube_eventually (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hj : 0 < J) (hr : 0 < R) (hm : massPrice φ B R < J) :
    ∀ᶠ N in atTop, Tube W φ m B J R N := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hg.and (Gauge.clock_bound W φ q m))
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (64*J),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with N h h' hx
  exact ⟨hj,hr,hm,h',hx,fun M hM => (ht M (h.trans hM)).1,
    fun M hM v _ hz => v.strength_open hz ((ht M (h.trans hM)).2 v hz)⟩

def Active (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R y : ℝ)
    (p : StripChain State (-L) (-N)) (x : State) (j : ℕ) (t : ℝ) :=
  Zone W φ m B (2*J) R y (-t) (p.piece x j t)

def Kept (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R y : ℝ)
    (p : StripChain State (-L) (-N)) (x : State) (j : ℕ) (t : ℝ) :=
  p.Before (Active W φ m B J R y p x) j ∧ Active W φ m B J R y p x j t

theorem CheckAt.zone (h : CheckAt s x J R y i) : Zone W φ m B (2*J) R y L x := by
  refine ⟨?_,s,h.cap⟩
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨h.valid.toInside,h.valid.bound.le,h.valid.clock,h.valid.small⟩

theorem Tube.safe (h : Tube W φ m B J R N) (hn : N ≤ M)
    (hz : Zone W φ m B (2*J) R y M z)
    (hv : Through (v.sample z) P y R) (hf : Face (v.sample z) y i) :
    Trajectory.Body.Safe β J M z := by
  have hh := hz.1
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact v.recover hh (h.scale.trans_le (Real.exp_le_exp.mpr hn)) h.high hv hf

end Critical.Shield.Method.Vary
