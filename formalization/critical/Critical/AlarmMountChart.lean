import Critical.AlarmTiltPinMotion
import Critical.StripAdvance

/-! Install the genuine kinetic matrix, strength and mass at the
shooting midpoint. The short observation has its own normalization
and is not identified with the shooting function. The original upper
vertex is kept since the first stopping length is not dyadic. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)
namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}


variable (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
    (v : Chart) {i : Cutoff} {j : ℕ}

private def refit (w : Record.Point (scale j) 2) (z : Record.Box) : Record.Box :=
  let t := (Record.Box.represent (by norm_num : (0:ℝ) ≤ 2) w 0
    (by norm_num : |(0:ℝ)| ≤ 0)).choose
  (t.1,z.2.1,t.2.2)

private theorem refit_point (w : Record.Point (scale j) 2) (z : Record.Box) :
    (refit w z).point j 2 (by norm_num) = w :=
  (Record.Box.represent (by norm_num : (0:ℝ) ≤ 2) w 0
    (by norm_num : |(0:ℝ)| ≤ 0)).choose_spec.1

def centerBody (i : Cutoff) (hi : 1 ≤ i.length) (hk : k < i.last) (j : ℕ) :=
  (p.run i hi hk).body (i.last+1-j) (p.plan f A i).base

def mount : Chart :=
  {v with
    plan := p.plan f A
    L := 2
    hL := by norm_num
    record := fun i x j =>
      if h : 1 ≤ i.length ∧ k < i.last ∧ k ≤ j ∧ j < i.last ∧ x = (p.plan f A i).base then
        refit (record (scale_pos j) (p.centerBody f A i h.1 h.2.1 j)) (v.record i x j)
      else v.record i x j}

theorem mount_read (i : Cutoff) (x : ℝ) (j : ℕ) :
    (p.mount f A v).stored i x j = v.stored i x j := by
  unfold Trajectory.Chart.stored mount
  dsimp only
  split <;> rfl

theorem upper_unchanged (i : Cutoff) (x : ℝ) :
    (p.mount f A v).record i x i.last = v.record i x i.last := by
  simp only [mount,lt_self_iff_false,false_and,and_false,dif_neg,not_false_eq_true]

theorem other_unchanged (i : Cutoff) (x : ℝ) (hx : x ≠ (p.plan f A i).base) (j : ℕ) :
    (p.mount f A v).record i x j = v.record i x j := by
  simp only [mount,hx,and_false,dif_neg,not_false_eq_true]

theorem mounted_point (hi : 1 ≤ i.length) (hk : k < i.last) (hj : k ≤ j) (hl : j < i.last) :
    (p.mount f A v).point j ((p.mount f A v).record i (p.plan f A i).base j) =
      record (scale_pos j) (p.centerBody f A i hi hk j) := by
  unfold Trajectory.Chart.point mount
  dsimp only
  rw [dif_pos (And.intro hi ⟨hk,hj,hl,rfl⟩)]
  exact refit_point _ _

theorem dyadic_index (hl : j < i.last) : i.stopLength (i.last-j+1) = scale j := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show i.last-j ≠ 0 by omega)
  rw [hn,Cutoff.stopLength,show i.last-(n+1) = j by omega]

end Batch
end Critical.Shield.Method.Vary
