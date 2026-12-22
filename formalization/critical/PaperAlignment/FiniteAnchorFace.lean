import PaperAlignment.ReferencePower
import PaperAlignment.FiniteCapped
import Critical.Clock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchorFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return

variable {tail : TailRange}

open Reset LinearFlow LinearFlow.Meter Reset.Comparison

def anchorReading (v : Gauge W φ m B M) (x : State) (j : ℕ) (u : ℝ) (z : State) :=
  Frozen.measuredClock (supply P) ((v.sample x).pre j) u z

theorem anchor_solution (hx : Trajectory.Body.Safe β J M x)
    (hj : j < (v.sample x).r.k) (ha : t ∈ (v.sample x).r.arc j) :
    ∃ y : Contact (Space Ω) β, Solution (v.sample x) j t y ∧
      y.a.ω = matrixSymbol (G x) ∧ PreparedEntry y t ∧
      Frozen.measuredMatrix (supply P) y.b (-y.s) x = v.observedMatrix x j t ∧
      Frozen.measuredVar (supply P) y.b (-y.s) x = v.observedVar x j t := by
  obtain ⟨y,hy⟩ := actual_on v hx ⟨hj.le,ha⟩
  have hp : StripChoice W φ m B M x (v.sample x) := .inl ⟨v,rfl⟩
  have he : y.a.ω = matrixSymbol (G x) := by
    rw [hy.symbol]
    have h₀ : (record v.pos x).G = G x := (values v.pos x hx.toInside).2.2
    rw [← h₀]
    rfl
  refine ⟨y,hy,he,hp.prepared hx ⟨hj.le,ha⟩ hy,?_⟩
  obtain ⟨hs,hf,hu⟩ := frozen_data y hx.matrix he
  have h₁ : Frozen.field y.b (-y.s) x = courseField (v.sample x) j t := by
    rw [hu,courseField,hy.symbol,hy.phase,hy.time]
  have hh (k : Grid 4) (z : Space Ω) : Meter.ordinary y.b (radiusTime (-y.s))
      (kinetic x) k z = obs k (courseField (v.sample x) j t z) := by
    rw [Frozen.read hs hf,h₁]
  have hh' : Frozen.measured (supply P) y.b (-y.s) x = v.observedMean x j t := by
    funext k
    exact integral_congr_ae (Filter.Eventually.of_forall (hh k))
  have hc : Meter.ordinary y.b (radiusTime (-y.s)) (kinetic x) 0 =
      Kernel.constant (courseField (v.sample x) j t) := funext (hh 0)
  rw [Frozen.measuredVar,hc,Frozen.measuredMatrix,hh']
  exact ⟨rfl,rfl⟩

end Gauge
end Critical.Shield.Method.Vary
