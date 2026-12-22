import Critical.TransitFaceSweep

/-! A small intermediate signal identifies its original face. Conversely
a strict bound up to the face certifies that the sweep reaches it. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFaceKeepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def CutSignal (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R y u : ℝ) :=
  ∃ i t, FaceStop a P R (a.r.firstFace y) y i t ∧
    u = Cap.clip R (heightAt a P i t / a.i.variance)

namespace CutSignal
variable (h : CutSignal a P R y u)
include h

theorem keep (hr : Inward a P R A) (hf : Face a y (a.r.firstFace y))
    (hu : |u| ≤ R) :
    Through a P y R ∧ u = heightAt a P (a.r.firstFace y) y / a.i.variance ∧
      ∀ l ≤ a.r.k, ∀ t ∈ a.r.arc l, t ≤ y →
        |heightAt a P l t| ≤ (29/20*R)*a.i.variance := by
  obtain ⟨i,t,h,rfl⟩ := h
  have hp : 0 < R := by linarith only [hr.large]
  obtain ⟨hi,ht⟩ := h.reached hp hu
  subst i t
  have he := clip_small hp hu
  rw [he,abs_div,abs_of_pos a.i.variance_pos,div_le_iff₀ a.i.variance_pos] at hu
  have hh := h.through_of_bound hr
    (hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) a.i.variance_pos.le))
  exact ⟨hh,he, Vary.gate_radial hr hh hf
    (hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) a.i.variance_pos.le))⟩

theorem within (hr : 0 < R)
    (hb : ∀ l ≤ a.r.firstFace y, ∀ t ∈ a.r.arc l, t ≤ y →
      |heightAt a P l t| ≤ (7/8*R)*a.i.variance) :
    |u| ≤ 7/8*R := by
  obtain ⟨i,t,h,rfl⟩ := h
  have hl := hb i h.earlier t h.face.inside h.time
  rw [← div_le_iff₀ a.i.variance_pos,← abs_of_pos a.i.variance_pos,← abs_div] at hl
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp hl).2,hr]),
    max_eq_right (by linarith only [(abs_le.mp hl).1,hr])]
  exact hl

end CutSignal
end MeanPath
end Critical.Shield.Method
