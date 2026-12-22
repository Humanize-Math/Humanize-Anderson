import Critical.TransitGateActualRead
import Critical.TransitChord

/-! Separate the remaining aligned comparison and the two partial strips at the cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitGatePartialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


def PartialChord (J A : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let r := q.point (j+1) (z (j+1))
  let y := q.trackMass (q.align φ W d B s m) i x (j+1)
  q.FitPair φ W d B s m J A j (p (j+1)) (z (j+1)) ∧
  (q.physicalMean φ W d B s m (q.radialChoice d B s) (j+1) r.i r.G y =
    q.localMean φ W d B s m (j+1) (p (j+1)) →
    let F := q.physicalMean φ W d B s m (q.radialChoice d B s) j r.i r.G
    let ε := Real.exp (-(8*(2*q.massRate))*scale j)
    |q.localMean φ W d B s m j (p j) - F y| ≤ ε ∧
    (j+1 = i.last → |q.localMean φ W d B s m j (z j) - F r.c| ≤ ε)) ∧
  (j+1 = i.last → ∀ (hi : Record.Corridor i.length i)
      (hx : |x| ≤ q.L*Real.exp (2*i.length)),
    q.HeldMeans φ W d B s m (q.terminalPoint i x hi hx) (q.plan i).base (j+1)
      (p (j+1)) (z (j+1)) (scale j))

variable {q φ W d B s m} {i : Cutoff} {x : ℝ} {j : ℕ}

theorem PartialChord.chord (h : q.PartialChord φ W d B s m J A i x j)
    (hint : j+1 < i.last →
      let y := q.point (j+1) (q.record i x (j+1))
      |q.localMean φ W d B s m j (q.record i x j) -
        q.physicalMean φ W d B s m (q.radialChoice d B s) j y.i y.G y.c| ≤
          Real.exp (-(8*(2*q.massRate))*scale j))
    (hv : j < i.last) : q.Chord φ W d B s m J A i x j := by
  refine ⟨h.1,fun he => ⟨(h.2.1 he).1,?_⟩,h.2.2⟩
  rcases Nat.eq_or_lt_of_le hv with h'|h'
  · exact (h.2.1 he).2 h'
  · exact hint h'

end Critical.Trajectory.Chart
