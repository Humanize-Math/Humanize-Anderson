import Critical.TransitFineEnergy
import Critical.TransitFineScale
import Critical.TransitCloudProgram

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineRestartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

namespace Slice
variable {Y : Type} [MeasurableSpace Y] {δ τ M E C : ℝ} (a b : Contact Y δ) (z : Y)

theorem filtered_input {ht : 0 < τ} (ha : τ ≤ a.S/16) (hb : τ ≤ b.S/16)
    (hu : Warms ht M (E*M) (a.b.V z - b.b.V z)) (hC : 0 ≤ C) (hE : 0 ≤ E)
    {f : UnitTorusL2} (hf : Prefilter ht C 0 f) :
    Prefilter ht (prepSize a b M C) (E * prepSize a b M C) (returned a b z f) := by
  have hh : ‖f‖ ≤ C := by simpa using hf.norm_input
  have hg : ‖a.G z f‖ ≤ columnSize a C :=
    ((a.G z).le_opNorm _).trans (mul_le_mul (show ‖a.G z‖ ≤ a.S/δ from
      (a.solve z).choose_spec.2) hh (norm_nonneg _) (div_nonneg a.positive.le a.pos.le))
  rw [returned,increment,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply (a.a.L _)]
  refine (hf.sub ((hu _ hg).add ((corr_prefilter a ht ha hg).sub
    (corr_prefilter b ht hb hg)))).mono (by unfold prepSize; exact le_of_eq (by ring)) ?_
  have h₁ := (norm_nonneg _).trans hg
  have h₂ : 0 ≤ 2/a.S + 2/b.S := by have ha₀ := a.positive; have hb₀ := b.positive; positivity
  unfold prepSize
  linarith only [mul_nonneg hE hC,mul_nonneg hE (mul_nonneg h₂ h₁)]

end Slice
open Slice
namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "ht₀" => stamp_pos s i

def inputSize :=
  let T := sandwich (d₀) z v.2.1 V
  t₁ * (‖smoothCell (ht₀) T‖ + 3*leak n₀*‖T‖)

theorem inputSize_nonneg : 0 ≤ h.inputSize hi z v V := by
  have := s.grid.pos (i+1)
  unfold inputSize leak
  positivity

theorem frozen_response {C : ℝ} (hC : 0 ≤ C)
    (ha : 4 ≤ A) (he : leak n₀ ≤ 1) (hl : i ≤ j) {f : UnitTorusL2}
    (hf : Prefilter (ht₀) C 0 f) :
    |h.insertedRate hj z v V f| ≤ (scaleCost q C * 4^(j-i))^2 * h.inputSize hi z v V := by
  have hu : (d₀).S ≤ (c₀).S := by
    rw [h.face_time hi,h.face_time hj]
    exact s.grid.increasing (Nat.succ_le_succ hl) hj
  have hh := warms_arc (hτ:=ht₀) h hl hj.le z (stamp_start s hi)
  rw [h.potential,h.potential] at hh
  have hb : stamp s i ≤ (d₀).S/16 := by rw [h.face_time hi];exact stamp_le s ha
  have h₁ := filtered_input (c₀) (d₀) z (hb.trans (by linarith only [hu])) hb hh hC
    (by unfold leak; positivity) hf
  have h₂ : prepSize (c₀) (d₀) (Shot.price s i j) C ≤ scaleCost q C * 4^(j-i) := by
    rw [prepSize,columnSize,h.face_time hj,h.face_time hi]
    exact prep_bound q hC (s.grid.pos _) (s.grid.increasing (Nat.succ_le_succ hl) hj)
      (scales s hl hj) (price_shift s hj)
  have h₃ := h₁.mono h₂ (mul_le_mul_of_nonneg_left h₂ (by unfold leak; positivity))
  have hd : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage _).trans (h.kinetic_stage _).symm
  have ht := warm_form (c₀) (d₀) z hd hu h₃
    (mul_nonneg (scaleCost_pos q hC) (by positivity)) (by unfold leak; positivity) he v.2.1 V
  rw [h.face_time hj,h.face_time hi] at ht
  exact ht

end Room


end Gauge
end Critical.Shield.Method.Vary
