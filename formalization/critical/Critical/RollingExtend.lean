import Critical.StripExtendClosed
import Critical.RollingMeter

/-! Continuation on the new schedule at an integer change of
microscopic time. One compares inside an arc only while the larger
cap holds. The incoming face of the next arc is treated separately. -/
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
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {j : ℕ}

def Earlier (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R : ℝ) (j : ℕ) :=
  ∀ i < j, ∀ t ∈ a.r.arc i, |heightAt a P i t| ≤ 5*R*a.i.variance

def Current (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R : ℝ)
    (j : ℕ) (t : ℝ) :=
  ∀ s ∈ Icc (a.r.logPoint j) t, |heightAt a P j s| ≤ 5*R*a.i.variance

structure ExtendGrid (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (y R : ℝ) : Prop where
  cont : ∀ j ≤ a.r.k, ContinuousOn (fun t => heightAt a P j t) (a.r.arc j)
  start : ∀ j ≤ a.r.k, a.r.logPoint j ≤ y → Earlier a P R j →
    |heightAt a P j (a.r.logPoint j)| ≤ 5*R*a.i.variance
  step : ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, t ≤ y → Earlier a P R j → Current a P R j t →
    |heightAt a P j t| ≤ 5*(19/20*R)*a.i.variance

theorem ExtendGrid.one_arc (h : ExtendGrid a P y R) (hr : 0 < R)
    (hj : j ≤ a.r.k) (ht : t ∈ a.r.arc j) (hy : t ≤ y) (he : Earlier a P R j) :
    Current a P R j t := by
  let D := Icc (a.r.logPoint j) t
  let U := fun s => |heightAt a P j s| ≤ 5*R*a.i.variance
  have hh : ContinuousOn (fun s => |heightAt a P j s|) D :=
    ((h.cont j hj).mono (Icc_subset_Icc le_rfl ht.2)).abs
  have hc : IsClosed {s ∈ D | U s} := by
    have heq : {s ∈ D | U s} = Subtype.val '' {s : D | U s} := by
      ext s
      exact ⟨fun h => ⟨⟨s,h.1⟩,h.2,rfl⟩,by
        rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,hw⟩⟩
    rw [heq]
    exact (show IsClosed D from isClosed_Icc).isClosedMap_subtype_val _
      (isClosed_le (continuousOn_iff_continuous_restrict.mp hh) continuous_const)
  refine Trajectory.extend_closed ht.1 hc (h.start j hj (ht.1.trans hy) he) ?_
  intro s hs hp
  have ht' : s ∈ a.r.arc j := ⟨hs.1,hs.2.trans ht.2⟩
  have hlt := (h.step j hj s ht' (hs.2.trans hy) he hp).trans_lt
    (mul_lt_mul_of_pos_right (show 5*(19/20*R) < 5*R by linarith) a.i.variance_pos)
  exact ((hh _ hs).tendsto.eventually (gt_mem_nhds hlt)).mono fun _ hv => hv.le

theorem ExtendGrid.before (h : ExtendGrid a P y R) (hr : 0 < R)
    (hj : j ≤ a.r.k) (hy : a.r.logPoint j ≤ y) : Earlier a P R j := by
  induction j with
  | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ j ih =>
    have hh := Nat.le_of_succ_le hj
    have he := ih hh ((a.r.logPoint_mono (Nat.le_succ j)).trans hy)
    intro i hi t ht
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · exact h.one_arc hr hh ht (ht.2.trans hy) he t (right_mem_Icc.mpr ht.1)
    exact he i hl t ht

theorem ExtendGrid.through (h : ExtendGrid a P y R) (hr : 0 < R) :
    Through a P y (19/20*R) := by
  intro j hj t ht hy
  have he := h.before hr hj (ht.1.trans hy)
  exact h.step j hj t ht hy he (h.one_arc hr hj ht hy he)

end Critical.Shield.Method.Vary
