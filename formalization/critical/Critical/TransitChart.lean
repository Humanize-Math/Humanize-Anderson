import Critical.TransitReading

/-! The physical chart of a batch. Validity is a statement
about previously traversed strips and therefore holds at the
original cutoff without a restriction on the launch mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitChartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch

structure Transit where
  D : ℝ
  σ : ℝ
  η : ℝ
  matrix : 0 < D
  decay : 0 < σ
  pos : 0 < η
  small : η < 1

variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

def Cleared (J : ℝ) (i : Cutoff) (x : ℝ) (j : ℕ) : Prop :=
  Trajectory.Body.Safe d.s.β J (scale j) (p.vertexState i x j) ∧
  (j+1 = i.last →
    Trajectory.Body.Safe d.s.β J (scale i.last) (p.vertexState i x i.last) ∧
      ‖kinetic (p.vertexState i x i.last)‖ ≤ z.D/scale i.last)

def template (J : ℝ) : Chart where
  L := 2
  hL := by norm_num
  M j := d.s.absolute j s.δ
  plan := p.plan f A
  record := p.snapshot z.D
  valid i x j := ∀ n, j ≤ n → n < i.last → p.Cleared z J i x n
  rate := α
  massRate := z.σ
  η := z.η

def stamped (J : ℝ) : Chart :=
  let v := p.template f A z J
  {v with record := fun i x j =>
    let w := v.record i x j
    w.writeValue (v.M j) (v.marker φ W d B s m j w)}

def installed (J : ℝ) :=
  p.mount f A (p.laid ((p.stamped f A z J).dimensions α (by norm_num : (0:ℝ) < 2)))

theorem installed_valid (i : Cutoff) (x : ℝ) :
    (p.installed f A z J).valid i x i.last := by
  intro n hn hv
  exact False.elim (not_lt.mpr hn hv)

theorem installed_next (hj : j < i.last) :
    (p.installed f A z J).valid i x j ↔
      p.Cleared z J i x j ∧ (p.installed f A z J).valid i x (j+1) := by
  constructor
  · intro h
    exact ⟨h j le_rfl hj,fun n hn hv => h n (Nat.le_of_succ_le hn) hv⟩
  rintro ⟨hc,hh⟩ n hn hv
  rcases hn.eq_or_lt with rfl | hl
  · exact hc
  exact hh n hl hv

end Batch
end Critical.Shield.Method.Vary
