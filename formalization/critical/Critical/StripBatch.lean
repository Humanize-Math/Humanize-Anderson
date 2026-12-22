import Critical.StripProduce
import Critical.PathShooting

/-! A backward system for all sufficiently late terminal cutoffs.
The grid, ODE fields and recording gauges are chosen before the
shooting mass. No compatibility of the selection in the cutoff is
required. -/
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

open Trajectory (Rules)
structure Batch (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (r : Rules) (k : ℕ) where
  run : ∀ i : Cutoff, 1 ≤ i.length → k < i.last → Descent W φ m B i k
  follows : ∀ i h h', (run i h h').Follows r

namespace Batch
variable {r : Rules} {i : Cutoff} {k : ℕ} {b : MassBox φ}

theorem generate (r : Rules) (hr : ∀ᶠ N in atTop, r.Local N)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)) :
    ∀ᶠ k in atTop, Nonempty (Batch W φ m B r k) := by
  filter_upwards [Descent.produce r hr hg] with k hk
  choose p hp using hk
  exact ⟨⟨p,hp⟩⟩

variable (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)

def plan (i : Cutoff) : Trajectory.Plan :=
  if h : 1 ≤ i.length ∧ k < i.last then
    match f i with
    | some t => t.plan (p.run i h.1 h.2).observations A k
    | none => ⟨0,fun _ _ => 0,(0,0),0⟩
  else ⟨0,fun _ _ => 0,(0,0),0⟩

theorem selected (h : 1 ≤ i.length) (h' : k < i.last) (t : Launch W i b) (he : f i = some t) :
    p.plan f A i = t.plan (p.run i h h').observations A k := by
  rw [plan,dif_pos (And.intro h h'),he]

end Batch
end Critical.Shield.Method.Vary
