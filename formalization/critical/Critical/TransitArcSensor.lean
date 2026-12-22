import Critical.TransitArcPath
import Critical.TransitArcWire

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

def SensorTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V R T : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∃ F : ℝ → State → Fast,
    LocalSpan W φ m B J V r (scale j) F (localPrice κ (scale j)) ∧
    Reproduces W φ m e B J V R T D (scale j) (allowance κ (scale j)) j F ∧
    Reproduces W φ m e.half B J V R T D (scale j) (allowance κ (scale j)) (j+1) F ∧
    ∀ i : Cutoff, 1 ≤ i.length → i.last = j → ∃ Z : Fast, ∀ x,
      Recorded W φ m B J V i.length (Trajectory.Body.entry i x) →
        dist (F i.length (Trajectory.Body.entry i x)) Z ≤ allowance κ (scale j)

theorem SensorTests.trace (h : SensorTests W φ m e B J V R T r κ)
    (hκ : 0 < κ) : TraceTests W φ m e B J V R T r κ := by
  intro D hD
  filter_upwards [h D hD,scale_tendsto.eventually
    (local_span (W := W) (φ := φ) (B := B) (J := J) (V := V) m r hκ)]
    with j ⟨F,hF,hl,hu,ha⟩ hs
  exact ⟨F,hs hF,hl,hu,ha⟩

def SensorBounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∃ (γ : ℝ) (q : Plan γ) (e : Method q.setup) (R T K δ L ξ : ℝ),
    d.s.β ≤ γ ∧ 1 ≤ K ∧ 0 < δ ∧ δ < 1 ∧ 0 < L ∧ 2*ξ+δ < 1/2 ∧
    Ample (K/2) ∧ L ≤ (K/2)/4 ∧ Gauge.FastWindow W φ e B R T ∧
    ZeroCosts W φ e B R T K δ L ξ ∧ SensorTests W φ m e B J V R T r κ


theorem SensorBounds.readings (h : SensorBounds W φ m B J V r κ)
    (hκ : 0 < κ) : ReadTestsAt W φ m B J V r κ := by
  obtain ⟨γ,q,e,R,T,K,δ,L,ξ,hγ,hK,hδ,hu,hL,hξ,ha,h₀,hw,hz,ht⟩ := h
  exact ⟨γ,q,e,R,T,K,δ,L,ξ,hγ,hK,hδ,hu,hL,hξ,ha,h₀,hw,hz,ht.trace hκ⟩

end Batch
end Critical.Shield.Method.Vary
