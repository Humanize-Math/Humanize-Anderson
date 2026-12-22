import Critical.TransitArcPrefixTrial
import Critical.FastFaces
import Critical.TransitArcExtendedSection
import Critical.TransitArcPrefixReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTrialZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {A' : ℝ} {F G : State → Coordinates.Kinetic → Fast}

variable {ξ : ℝ} {M₀ : ℝ}

variable {y : ℝ}

theorem PrefixPoints.extended (b : Meter.ClockExtension) (h : v.PrefixPoints R T p z y K N δ b.D ξ) (hc : Meter.Control b.D C)
    (hn : 0 < N) (hk : 0 ≤ K) (hb : Meter.Budget C b.D K N δ ξ)
    (he : Ends β M₀ j p z) (hw : Window M₀ T (scale j)) (_hl : N ≤ scale j)
    (hT : 0 < T) (hj : T < J)
    (q₀ : v.Shot y) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hF : ∀ {x}, Trajectory.Body.Safe β J (scale j) x → ∀ k, G x k = b.value N (v.prefixReading y N x 0)) :
    v.ZeroTests R T p z G K N δ := by
  intro c hc' he' i hi a h₀
  obtain ⟨_,_,_,hr⟩ := prefix_track q₀ he hw hT hs hc' (fun t ht => (he' t ht).1) hi
  have hp : 0 ≤ GridLine.part (count N) *
      Secant.weight N (firstChange j p z) (secondChange p z) := by
    unfold GridLine.part Secant.weight
    positivity
  refine (((h c hc' he' i hi h₀).placed hr hn).extended b hc hn hk hp hb).agree ?_
  intro t ht
  funext k
  have ht' := segment_mem hi ht
  have hs := he.safe hw (by linarith only [q.short] : β ≤ 1) hT hj
    (_,_) ⟨ht',Ioo_subset_Icc_self (he' _ ht').1⟩
  exact (hF hs k).symm

end Gauge
end Critical.Shield.Method.Vary
