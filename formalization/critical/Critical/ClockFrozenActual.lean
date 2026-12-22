import Critical.ClockFrozenContact

/-! Directional derivatives for the actual, non-normalized physical readout. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance frozenActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open LinearFlow

structure Differentiated (g : Gauge W φ m B A) (N : ℝ) (w : Input) : Prop where
  matrix : g.frozenMatrix N w w.2.1 = g.scanMatrix (-w.1) w.2.1 (-N/100)
  variance : g.frozenVar N w w.2.1 = g.scanVar (-w.1) w.2.1 (-N/100)
  clock : g.frozenClock N w w.2.1 = g.scanClock (-w.1) w.2.1 (-N/100)
  matrix_deriv : ∀ a : State, ∀ i j,
    HasDerivAt (fun u : ℝ => g.frozenMatrix N w (w.2.1+u • a) i j) (g.matrixShift N w a i j) 0
  variance_deriv : ∀ a : State,
    HasDerivAt (fun u : ℝ => g.frozenVar N w (w.2.1+u • a)) (g.varianceShift N w a) 0
  clock_deriv : ∀ a : State,
    HasDerivAt (fun u : ℝ => g.frozenClock N w (w.2.1+u • a)) (g.clockShift N w a) 0

theorem frozen_actual {w : Input} (g : Gauge W φ m B A)
    (hx : Trajectory.Body.Safe β J (-w.1) w.2.1)
    (hl : A ≤ -w.1) (hu : -w.1 ≤ (⌊A⌋₊:ℝ)+1)
    (h₀ : g.grid.logPoint 0 ≤ -N/100) (h₁ : -N/100 ≤ g.grid.logPoint g.grid.k)
    (hk : ‖kinetic w.2.1‖ < 1/8)
    (hG : matrixCube (g.scanMatrix (-w.1) w.2.1 (-N/100)) (1/32))
    (hp : 0 < g.scanVar (-w.1) w.2.1 (-N/100)) : g.Differentiated N w := by
  let d := g.frozenSample (-w.1) w.2.1 (-N/100)
  let t := -N/100
  obtain ⟨hs,hf,he⟩ := g.frozen_scan hx hl hu h₀ h₁
  have hh (k : Grid 4) (z : Space Ω) : Meter.ordinary d (radiusTime t)
      (kinetic w.2.1) k z = obs k (g.scanField (-w.1) w.2.1 t z) := by
    rw [Frozen.read hs hf,he]
  have hm : Frozen.measuredMatrix (supply P) d t w.2.1 = g.scanMatrix (-w.1) w.2.1 t := by
    have hh' : Frozen.measured (supply P) d t w.2.1 = g.scanMean (-w.1) w.2.1 t := by
      funext k
      exact integral_congr_ae (Filter.Eventually.of_forall (hh k))
    rw [Frozen.measuredMatrix,scanMatrix,hh']
  have hv : Frozen.measuredVar (supply P) d t w.2.1 = g.scanVar (-w.1) w.2.1 t := by
    have hc : Meter.ordinary d (radiusTime t) (kinetic w.2.1) 0 =
        Kernel.constant (g.scanField (-w.1) w.2.1 t) := funext (hh 0)
    rw [Frozen.measuredVar,hc,scanVar]
  have hy : Frozen.measuredClock (supply P) d t w.2.1 = g.scanClock (-w.1) w.2.1 t := by
    rw [Frozen.measuredClock,hm,hv,scanClock]
  refine ⟨hm,hv,hy,?_,?_,?_⟩
  · intro a i j
    rw [matrixShift,← he]
    exact Frozen.matrix_derivative hs hf hk (supply P) a i j
  · intro a
    rw [varianceShift,← he]
    simp only [frozenVar,Frozen.measuredVar,map_add,map_smul]
    exact Frozen.variance_derivative hs hf hk (supply P) a
  · intro a
    rw [clockShift,matrixShift,varianceShift,← he,← hy,← hm,← hv]
    exact Frozen.clock_derivative hs hf hk (supply P) a (hm.symm ▸ hG) (hv.symm ▸ hp)

end Gauge
end Critical.Shield.Method.Vary
