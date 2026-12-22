import Critical.TransitResetSites
import Critical.RecordOriginal
import Critical.TransitAgreement
import Critical.TransitExact
import Critical.TransitGateBounds

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitResetLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem state_law_entry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hx : Inside i.length (Trajectory.Body.entry i x)) :
    stateLaw W φ i.length (Trajectory.Body.entry i x) = physicalLaw φ (Seed.copy W 0) i x := by
  obtain ⟨hc,_,hG⟩ := values i.length_pos _ hx
  rw [stateLaw,dif_pos i.length_pos,Record.Point.identity_law _ _ _ (hG.trans
    (Trajectory.Body.initial i x)),entry_cut i.length_pos hx,hc]
  rfl

theorem installed_law (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j < i.last)
    (hs : p.Cleared z J i x j) :
    let v := p.installed f A z J
    v.vertex φ (Seed.copy W 0) i x j =
      stateLaw W φ (i.stopLength (i.last-j+1))
        ((p.run i hi (hj.trans_lt hl)).body (i.last-j+1) x) := by
  intro v
  have he : v.point j (v.record i x j) = Trajectory.Body.record (scale_pos j)
      (p.vertexState i x j) :=
    (p.installed_point f A z (J := J) hi hj hl.le (fun _ _ => hs.1.toInside)).trans
      ((state_record _ _).symm.trans (congrArg (Trajectory.Body.record (scale_pos j))
        (p.snapshot_eq hs.1 (fun h => False.elim (hl.ne h)))))
  rw [Chart.vertex,if_pos hl,dyadic_index hl,stateLaw,dif_pos (scale_pos j),he,
    p.vertex_interior hi (hj.trans_lt hl) x hl,show i.last+1-j=i.last-j+1 by omega]

end Batch
end Critical.Shield.Method.Vary

