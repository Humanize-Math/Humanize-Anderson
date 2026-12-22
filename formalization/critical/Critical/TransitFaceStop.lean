import Critical.TransitGateInput

/-! Stop a full physical course at a specified intermediate face or
at the first earlier contact, whichever occurs first. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFaceStopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
namespace MeanPath
variable {R A u y t : ℝ} {a : Course (Space Ω) m} {i j : ℕ}


structure FaceStop (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R : ℝ)
    (j : ℕ) (y : ℝ) (i : ℕ) (t : ℝ) : Prop where
  face : Face a t i
  earlier : i ≤ j
  time : t ≤ y
  past : withinCap a P (4*R*a.i.variance) i
  before : ∀ u ∈ a.r.arc i, u < t → |heightAt a P i u| < 4*R*a.i.variance
  alternative : (i = j ∧ t = y) ∨ 4*R*a.i.variance ≤ |heightAt a P i t|

theorem face_stop_exists (ha : AdmissibleRecord W φ q m 2 B J a) (R : ℝ)
    (hf : Face a y j) : ∃ i t, FaceStop a P R j y i t := by
  obtain ⟨i,t,h⟩ := stop_exists ha (4*R*a.i.variance)
  rcases lt_trichotomy i j with hi|he|hi
  · have hh := h.inside.2.trans ((a.r.logPoint_mono hi).trans hf.inside.1)
    exact ⟨i,t,⟨h.bound,h.inside⟩,hi.le,hh,h.past,h.before,.inr (h.exit (hi.trans_le hf.bound))⟩
  · subst i
    rcases lt_or_ge t y with ht|ht
    · have hj : j < a.r.k := hf.bound.lt_of_ne (by
        intro he
        have hh := (a.r.log_terminal (j+1)).trans_eq (congrArg a.r.logPoint he.symm)
        exact not_le.mpr ht (hf.inside.2.trans (hh.trans h.inside.1)))
      exact ⟨j,t,⟨h.bound,h.inside⟩,le_rfl,ht.le,h.past,h.before,.inr (h.exit hj)⟩
    exact ⟨j,y,hf,le_rfl,le_rfl,h.past,
      fun u hu hx => h.before u hu (hx.trans_le ht),.inl ⟨rfl,rfl⟩⟩
  exact ⟨j,y,hf,le_rfl,le_rfl,fun l hl => h.past l (hl.trans hi),
    fun u hu _ => h.past j hi u hu,.inl ⟨rfl,rfl⟩⟩

namespace FaceStop
variable (h : FaceStop a P R j y i t)
include h

theorem reached (hr : 0 < R)
    (hs : |Cap.clip R (heightAt a P i t / a.i.variance)| ≤ R) :
    i = j ∧ t = y := by
  rcases h.alternative with he|hu
  · exact he
  rw [clip_small hr hs,abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos] at hs
  exact (not_lt.mpr (hu.trans hs) (mul_lt_mul_of_pos_right (by linarith) a.i.variance_pos)).elim

theorem overshoot (hr : Inward a P R A)
    (hc : ∀ l ≤ a.r.k, ContinuousOn (heightAt a P l) (a.r.arc l))
    (h₀ : |heightAt a P 0 (a.r.logPoint 0)| < 4*R*a.i.variance) :
    |heightAt a P i t| ≤ (4*R+1)*a.i.variance := by
  rw [add_mul,one_mul]
  have hp := hr.reliable.2 i h.face.bound (fun l hl u hu => (h.past l hl u hu).trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [hr.large,hr.gap]) a.i.variance_pos.le))
  by_cases hh : 4*R*a.i.variance ≤ |heightAt a P i t|
  · have he : a.r.Earliest (heightAt a P) (4*R*a.i.variance) i t :=
      ⟨h.face.bound,h.face.inside,hh,h.past,h.before⟩
    refine he.height (hc _ h.face.bound) h₀ a.i.variance_pos.le ?_
    rintro l rfl
    exact hr.reliable.1 _ h.face.bound hp l (Nat.le_succ _) _ (a.r.arc_right l) (a.r.arc_left _)
  exact (lt_of_not_ge hh).le.trans (le_add_of_nonneg_right a.i.variance_pos.le)

end FaceStop
end MeanPath
end Critical.Shield.Method
