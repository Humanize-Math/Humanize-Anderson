import Critical.TransitArcSectionTests
import Critical.TransitArcPrefixProjected
import Critical.FastMeterGrid
import Critical.TransitArcMeasuredPrefix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcLiveReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N




variable {x y : State} {i : Cutoff}


variable {D₀ : ℝ} {g : Gauge W φ m.half B (scale j)}

variable {clock₀ : Meter.ClockExtension}

theorem MassFrame.prefix_shot (f : MassFrame W φ m B J V γ N U κ)
    (v : Gauge W φ m.half B M) (hm : M ∈ Icc (N/2) (4*N)) (hu : γ ≤ 1/4) :
    v.Shot (-γ*N) := by
  exact v.strip_shot (show -M ≤ -γ*N by
    linarith only [hm.1,f.positive,mul_le_mul_of_nonneg_right hu f.positive.le])
    (by linarith only [f.early hm.2,mul_pos s.beta v.pos])

theorem StripRange.live_prefix (h : StripRange W φ m B J γ N)
    (clock₀ : Meter.ClockExtension) (v : Gauge W φ m.half B M)
    (f : MassFrame W φ m B J V γ N U κ) (hm : M ∈ Icc (N/2) (4*N))
    (hx : Trajectory.Body.Safe (d.s.β/2) J M x)
    (hs : 1/Real.sqrt M ≤ (d.s.β/2)/1024) (hu : γ ≤ 1/4) :
    h.live clock₀ M x = clock₀.value N (v.prefixReading (-γ*N) N x 0) := by
  let z := h.nominal M hm
  have hw := (f.safe hm z (w:=(-M,x,0)) (neg_neg M).symm hx).1.self_of_nhds
  have hg := v.room_end hx.toInside (hx.small.trans hs)
  have p := f.prefix_shot v hm hu
  rw [h.live_eq clock₀ hm]
  exact congrArg (clock₀.value N)
    (z.shot.aligned_reading p hw hg (Nat.floor_le v.pos.le) (Nat.floor_natCast _).symm hx N)

def PrefixTests (g : Gauge W φ m.half B (scale j)) (γ N R T D₀ K δ D ξ : ℝ) : Prop :=
  ∀ p z : Record.Box, Ends (d.s.β/2) D₀ j p z →
    0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N) →
    g.PrefixArc R T p z (-γ*N) K N δ D ξ

theorem PrefixTests.sectionTests (ha : PrefixTests g γ N R T D₀ K δ clock₀.D ξ)
    (hc : Meter.Control clock₀.D C) (hk : 0 ≤ K) (hb : Meter.Budget C clock₀.D K N δ ξ)
    (ht : g.Transverse J R A D₀ T) (hw : Window D₀ T (scale j)) (hT : 0 < T) (hj : T < J)
    (f : MassFrame W φ m B J V γ N U κ) (hl : N ≤ scale j) (hm : scale j ≤ 4*N)
    (hs : 1/Real.sqrt (scale j) ≤ (d.s.β/2)/1024) (hu : γ ≤ 1/4) :
    SectionTests g h R T D₀ K δ clock₀ := by
  intro p z e
  by_cases hp : 0 < Meter.arcWeight N j p z (LinearFlow.GridLine.count N)
  · have hm' : scale j ∈ Icc (N/2) (4*N) := ⟨by linarith only [hl,f.positive],hm⟩
    have hr := (ha p z e hp).measured (f.prefix_shot g hm' hu) e hw hT f.positive hs
    apply hr.extended clock₀ hc f.positive hk hb e hw hl hT hj
    intro x hx k
    exact h.live_prefix clock₀ g f hm' hx hs hu
  exact flat_tests ht e f.positive hp _

end Batch
end Critical.Shield.Method.Vary
