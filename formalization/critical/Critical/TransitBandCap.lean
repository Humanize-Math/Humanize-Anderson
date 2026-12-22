import Critical.TransitBandGauge
import Critical.TransitReleased

/-! A strict prefix estimate on a longer observation interval
gives endpoint data in the inner part of the shooting band. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBandCapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



variable {s} {A R T : ℝ} {a : Course (Space Ω) m}

private theorem trusted_before (h : Reliable a P T) (hle : R ≤ T)
    (hc : BeforeCap P R a) : priorSafe a P a.r.k := by
  suffices hh : ∀ j ≤ a.r.k, priorSafe a P j from hh _ le_rfl
  intro j hj
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    have hp := ih (Nat.le_of_succ_le hj)
    apply h.2 _ hj
    intro i hi t ht
    have hu : priorSafe a P i := fun n hn => hp n (hn.trans_le (Nat.le_of_lt_succ hi))
    exact (hc i (hi.trans_le hj) hu t ht).trans_le
      (mul_le_mul_of_nonneg_right hle a.i.variance_pos.le)

theorem signal_endpoint (h : Inward a P (8*R) T) (hr : 1 ≤ R)
    (ha : 4*(8*R) ≤ A) (hk : 0 < a.r.k)
    (hc : BeforeCap P (4*((3/2)*R)) a) :
    |reading a P (8*R) A| ≤ 7/8*(8*R) := by
  have hp := trusted_before h.reliable (by linarith only [h.gap,hr]) hc
  have hj : a.r.k-1 < a.r.k := by omega
  have ht := a.r.arc_right (a.r.k-1)
  rw [Nat.sub_add_cancel hk] at ht
  have hu := h.reliable.1 _ le_rfl hp _ hj.le _ ht (a.r.arc_left _)
  have he := hc _ hj (fun i hi => hp _ (hi.trans hj)) _ ht
  have hv := a.i.variance_pos
  have hz : |terminalValue a P| ≤ 7/8*(8*R) := by
    rw [terminalValue,abs_div,abs_of_pos hv,div_le_iff₀ hv]
    linarith only [hu,he,mul_le_mul_of_nonneg_right hr hv.le,
      abs_sub_abs_le_abs_sub (heightAt a P a.r.k (a.r.logPoint a.r.k))
        (heightAt a P (a.r.k-1) (a.r.logPoint a.r.k))]
  rw [Tilt.face_value hc hp (by linarith only [ha,hr]),Cap.clip,
    min_eq_right (by linarith only [hr,(abs_le.mp hz).2]),
    max_eq_right (by linarith only [hr,(abs_le.mp hz).1])]
  exact hz

theorem Works.endpoint (h : s.Works J (8*R)) (hr : 1 ≤ R)
    (ha : 4*(8*R) ≤ A) (hx : Trajectory.Body.Safe β J N x)
    (hc : BeforeCap P (4*((3/2)*R)) (s.sample x)) :
    |s.stopped (8*R) A x| ≤ 7/8*(8*R) :=
  signal_endpoint (h.inward x hx).choose_spec hr ha
    (Tilt.grid_pos (s.start x) (s.mesh x)) hc

end Gauge
end Critical.Shield.Method.Vary
