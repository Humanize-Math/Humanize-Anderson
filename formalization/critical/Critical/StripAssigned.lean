import Critical.StripBatch
import Critical.StripClose

/-! Derivation of the continuation test of the limit theorem from
the one-mass estimates on the actual ODE solutions. -/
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

open Trajectory (Rules Chart)
namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ} {u A : ℝ} {f : ∀ i, Option (Launch W i b)}

def Estimates (p : Batch W φ m B r k) (u J A : ℝ) (f : ∀ i, Option (Launch W i b)) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ h h', ∀ t : Launch W i b, f i = some t →
    (p.run i h h').Estimates t J A r

theorem assigned (r : Rules) (hp : m.Profiles) (hb : 2*β ≤ 1) (b : MassBox φ) (B J : ℝ) :
    ∀ᶠ k in atTop, ∀ p : Batch W φ m B r k, ∀ (u A : ℝ) (f : ∀ i, Option (Launch W i b)),
      p.Estimates u J A f → ∀ v : Chart, v.plan = p.plan f A →
        v.Continues φ W u q m B J A k f := by
  filter_upwards [Descent.close (W := W) b r hp hb B J] with k hk
  intro p u A f h v he
  filter_upwards [h,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k)] with i hi hl hj
  intro t ht
  have hh := hk i hl hj _ (p.follows i hl hj) t A (hi hl hj t ht)
  exact ⟨_,(congrFun he i).trans (p.selected f A hl hj t ht),hh.passages⟩

end Batch
end Critical.Shield.Method.Vary
