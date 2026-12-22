import Critical.TransitScanRecover

/-! No new assumption on the shooting value is needed at an interior vertex. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitScanMarkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory.Chart MeanPath



variable {rates : Contact.Rates} {t : Launch W i b}

theorem interior_mark
    (hi : 1 ≤ i.length) (hj : k ≤ j) (hl : j+1 < i.last) (he : f i = some t)
    (hH : rates.height φ (d.s.β/2/2) (Outer.threshold φ + 1) + 1 ≤ b.B)
    (ha : 6*b.B ≤ A) (ctrl : Control W φ m 2 B J b.B A k)
    (ht : JumpTest W φ m B (scale (j+1)))
    (hv : (p.installed f A z J).valid i x (j+1))
    (h : (p.installed f A z J).Launches φ W s.half.half m.half.half
      i x (j+1) B (Outer.threshold φ + 1) rates) :
    p.NewMark f A i x j := by
  let v := p.installed f A z J
  have hs := ((p.installed_next f A z hl).mp hv).1.1
  have hc : ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ + 1) rates
      (v.point (j+1) (v.record i x (j+1))) := interior_launch rfl hl h
  rw [p.vertex_record f A z hi (Nat.le_succ_of_le hj) hl hs] at hc
  have hk : k < i.last := by omega
  let g := p.run i hi hk
  let n := i.last-(j+1)
  have hn : n < i.last+1-k := by unfold n;omega
  have hidx : i.last+1-(j+1) = n+1 := by unfold n;omega
  rw [p.vertex_interior hi hk _ hl,hidx] at hs hc
  refine ⟨fun h => (hl.ne h).elim,?_⟩
  rw [p.selected f A hi hk t he,show i.last-j=n+1 by unfold n;omega]
  change |reading (g.observations n x) P b.B A| ≤ b.B
  rw [g.at_step hn,Function.comp_apply]
  exact (g.gauge n hn).scan_reading b.pos.1 hH ha ctrl (dyadic_index hl).symm
    (scale_mono (Nat.le_succ_of_le hj)) ht hs (scale_pos _) hc

end Batch
end Critical.Shield.Method.Vary
