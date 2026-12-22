import Critical.TransitGateRead
import Critical.TransitFinalTests
import Critical.TransitTurn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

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

open MeanPath


def entrance (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B : ℝ)
    {N : ℝ} (i : Cutoff) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh s.setup N (micro (2+1) B i)) (c : ℝ) :=
  Alarm.physical W φ m (2+1) B N i c (i.y/i.length-1)
    (G := 1) (by intro j k; rw [sub_self,abs_zero]; norm_num) hn r

/-- At the original cutoff use one mesh extending to the first
non-dyadic gauge. Retain the entire dyadic prefix as well, so the
first pre-insertion face can be used for mass interpolation. -/
def GateTests (u U J : ℝ) : Prop :=
  ∀ᶠ i in Cutoff.approach u,
    ∃ (hn : 0 < (⌊i.length⌋₊:ℝ))
      (s₁ : Mesh s.setup (i.stopLength 1) (micro (2+1) B i))
      (s₂ : Mesh s.setup (scale i.last) (micro (2+1) B i)),
      let c := (p.plan f A i).base
      let F := entrance W φ m B i hn s₁
      let R := (3/2)*b.B
      (∀ j ≤ s₁.k, ∀ t ∈ s₁.arc j, |heightAt (F c) P j t| < 4*R*i.variance) ∧
      (∀ j ≤ s₂.k, ∀ t ∈ s₂.arc j,
        |heightAt (entrance W φ m B i hn s₂ c) P j t| ≤ R*i.variance) ∧
      ∀ hi hk,
        let g := p.run i hi hk
        let w := g.gauge 0 (by omega)
        g.Inspected J U c 0 → ∀ a : ℝ, |a| ≤ U →
          let x := c + i.width*a
          |w.mark (g.body 1 x) - m.terminalRead P (F x)| ≤ 1/4

end Batch
end Critical.Shield.Method.Vary

