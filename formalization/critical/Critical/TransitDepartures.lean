import Critical.TransitSweep
import Critical.TransitPassage

/-! No survival test on the displaced initial mass is needed.
The midpoint is interior by the next sweep. Uniform displacement
then preserves the initial shooting inequality. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitDeparturesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

variable {u U T H : ℝ} {e : TailRange} {rates : Contact.Rates}
  [StandardBorelSpace Ω] [Nonempty Ω]
open Critical.Shooting

include z in
theorem displaced_launch (data : Tilt.Data W φ m 2 B J T rates e H)
    (hj : b.M < J) (ht : 5*b.B < T) (ha : T ≤ A) (U : ℝ)
    (hf : MeasuredFamily W φ m u B J A b f)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    ∀ᶠ i in Cutoff.approach u, ∀ t : Launch W i b, f i = some t →
      ∀ a : ℝ, |a| ≤ U →
        let x := (p.plan f A i).base+i.width*a
        x ∈ points (b.ends i) ∧ |t.F x| ≤ b.B := by
  let v := p.installed f A z J
  filter_upwards [released_launch data hj ht ha u U,hf,history,
    (v.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k),
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    b.faces (Seed.copy W 0),Trajectory.Plan.corridor b (Seed.copy W 0) U,
    v.terminal_interval φ b (by change (0:ℝ) < 2; norm_num)]
    with i hi ⟨t,he,hm⟩ hist hk hl hface hw ht'
  intro t' he' a hu x
  have he'' := Option.some.inj (he'.symm.trans he)
  subst t'
  let d := hist.some
  have hs := (d.ready hface).1
  have hc : (p.plan f A i).base ∈ points (b.ends i) := by rw [← d.box]; exact hs.1
  have hx : x ∈ points (b.ends i) := by
    rw [← d.box]
    have hh := hw _ d hs a hu
    exact ⟨hh.1.le,hh.2.le⟩
  have hk' : k < i.last := hk
  have h₀ : 0 < (p.plan f A i).k := by
    rw [p.selected f A hl hk' t he]
    change 0 < i.last+1-k
    omega
  have hu' := d.inset hface h₀
  have h₁ : |t.F (p.plan f A i).base| ≤ 17/20*b.B := by
    rw [p.selected f A hl hk' t he] at hu' ⊢
    exact hu'
  exact ⟨hx,hi t hm _ hc (ht' _ hc) h₁ a hu hx (ht' x hx)⟩

end Batch
end Critical.Shield.Method.Vary
