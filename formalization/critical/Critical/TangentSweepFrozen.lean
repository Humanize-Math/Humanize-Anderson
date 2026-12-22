import Critical.TangentSweepFilter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepFrozenInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def sweepMass :=
  let T := sandwich (d₀) z v.2.1 V
  ‖smoothCell (ht₀) T‖ + 3*leak n₀*‖T‖

theorem sweepMass_nonneg : 0 ≤ h.sweepMass hi z v V := by
  unfold sweepMass leak
  positivity

def sweepCost (s : Gauge W φ m B A) (C : ℝ) :=
  scaleCost q C * ((s.grid.k:ℝ)+1)

theorem sweepCost_nonneg (s : Gauge W φ m B A) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ sweepCost s C := mul_nonneg (scaleCost_pos q hC) (by positivity)

theorem sweep_return {C : ℝ} (hC : 0 ≤ C)
    (ha : 4 ≤ A) (hl : i ≤ j) {f : UnitTorusL2}
    (hf : Prefilter (ht₀) C 0 f) :
    let M := sweepCost s C*(c₀).S/(d₀).S
    Prefilter (ht₀) M (leak n₀*M) (returned (c₀) (d₀) z f) := by
  intro M
  have hu : (d₀).S ≤ (c₀).S := by
    rw [h.face_time hi,h.face_time hj]
    exact s.grid.increasing (Nat.succ_le_succ hl) hj
  have hh := warms_arc (hτ:=ht₀) h hl hj.le z (stamp_start s hi)
  rw [h.potential,h.potential] at hh
  have hb : stamp s i ≤ (d₀).S/16 := by rw [h.face_time hi];exact stamp_le s ha
  have h₁ := filtered_input (c₀) (d₀) z (hb.trans (by linarith only [hu])) hb hh hC
    (by unfold leak; positivity) hf
  have h₂ : prepSize (c₀) (d₀) (Shot.price s i j) C ≤ M := by
    unfold M sweepCost
    rw [prepSize,columnSize,h.face_time hj,h.face_time hi]
    refine sweep_prepare q hC (s.grid.pos _) (s.grid.increasing (Nat.succ_le_succ hl) hj)
      s.grid.k ((price_shift s hj).trans ?_)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj.le))
      (div_nonneg q.setup.nonneg (s.grid.pos _).le)
  exact h₁.mono h₂ (mul_le_mul_of_nonneg_left h₂ (by unfold leak; positivity))

theorem sweep_frozen {C : ℝ} (hC : 0 ≤ C)
    (ha : 4 ≤ A) (he : leak n₀ ≤ 1) (hl : i ≤ j) {f : UnitTorusL2}
    (hf : Prefilter (ht₀) C 0 f) :
    |h.insertedRate hj z v V f| ≤ t₀*((sweepCost s C)^2 * h.sweepMass hi z v V) := by
  have hd : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage _).trans (h.kinetic_stage _).symm
  have hf' := h.sweep_return hj hi z hC ha hl hf
  have ht := sweep_form (c₀) (d₀) z hd hf' hf'
    (sweepCost_nonneg s hC) (by unfold leak; positivity) he v.2.1 V
  rw [h.face_time hj] at ht
  have ha' := s.grid.pos (j+1)
  unfold insertedRate sweepMass
  rw [abs_div,abs_of_pos ha',abs_mul,abs_of_nonneg (sq_nonneg _),div_le_iff₀ ha']
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans ?_
  rw [norm_inner_symm]
  exact ht.trans_eq (by ring)

end Room
end Gauge
end Critical.Shield.Method.Vary
