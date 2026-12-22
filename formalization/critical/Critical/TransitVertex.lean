import Critical.TransitSplit
import Critical.TransitScreen

/-! Sampling the descent at dyadic vertices. The top point comes
from a piece of the first strip. The lower points are nodes of
the remaining strips. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitVertexInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}
    (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) 
    {i : Cutoff} {j : ℕ} {x : ℝ} {D₀ : ℝ}


def vertexState (i : Cutoff) (x : ℝ) (j : ℕ) : State :=
  if h : 1 ≤ i.length ∧ k < i.last then
    let a := p.run i h.1 h.2
    if j = i.last then a.upperState h.1 h.2 x else a.body (i.last+1-j) x
  else Trajectory.Body.base (scale j)

theorem vertex_top (hi : 1 ≤ i.length) (hk : k < i.last) (x : ℝ) :
    p.vertexState i x i.last = (p.run i hi hk).upperState hi hk x := by
  simp only [vertexState,dif_pos (And.intro hi hk),if_true]

theorem vertex_interior (hi : 1 ≤ i.length) (hk : k < i.last) (x : ℝ) (hj : j < i.last) :
    p.vertexState i x j = (p.run i hi hk).body (i.last+1-j) x := by
  simp only [vertexState,dif_pos (And.intro hi hk),if_neg hj.ne]

theorem vertex_continuous (i : Cutoff) (j : ℕ) :
    Continuous (fun x => p.vertexState i x j) := by
  unfold vertexState
  by_cases h : 1 ≤ i.length ∧ k < i.last
  · simp only [dif_pos h]
    by_cases hj : j = i.last
    · simp only [if_pos hj]
      exact (p.run i h.1 h.2).upper_continuous h.1 h.2
    simp only [if_neg hj]
    exact (p.run i h.1 h.2).continuous _
  simp only [dif_neg h]
  exact continuous_const

def snapshot (D₀ : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Record.Box :=
  let z := pack j (p.vertexState i x j) Record.Box.origin
  if j = i.last then Record.Box.screened β D₀ j z else z

theorem snapshot_last (hd : 0 < D₀) (i : Cutoff) (x : ℝ) :
    Record.Box.InRange β D₀ i.last (p.snapshot D₀ i x i.last) := by
  rw [snapshot,if_pos rfl]
  exact Record.Box.screened_range q.beta hd _ _

theorem snapshot_eq (h : Trajectory.Body.Safe β J (scale j) (p.vertexState i x j))
    (hk : j = i.last → ‖kinetic (p.vertexState i x j)‖ ≤ D₀/scale j) :
    state j (p.snapshot D₀ i x j) = p.vertexState i x j := by
  unfold snapshot
  dsimp only
  split
  · rename_i he
    rw [Record.Box.screened_pack h (hk he),pack_id h.toInside]
  exact pack_id h.toInside _

end Batch
end Critical.Shield.Method.Vary
