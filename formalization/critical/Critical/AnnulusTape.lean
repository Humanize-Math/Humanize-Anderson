import Critical.AnnulusHistory
import Critical.AnnulusDeck
import Critical.AnnulusInitial

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def channels (j : ℕ) (i : Fin (j+1)) : Channel :=
  if i.val = 0 then ⟨φ,h.data.i.ε,h.data.i.positive⟩
  else ⟨m.d.φ,Real.sqrt (s.grid.t i),Real.sqrt_pos.mpr (s.grid.pos _)⟩

abbrev Tape (j : ℕ) := Channel.Bundle (h.channels j)

def tape (j : ℕ) := Channel.record W (h.channels j)

def Accurate (j : ℕ) (z : ℕ → Ω) : Prop :=
  ∀ i, (h.tape j z i).val = realSample (Seed.copy W i.val)
    (h.channels j i).φ (h.channels j i).ε z

theorem accurate (j : ℕ) : ∀ᵐ z ∂ν₀, h.Accurate j z :=
  Channel.read_all W (h.channels j)

theorem measured_tape (j : ℕ) : Measurable (h.tape j) :=
  Channel.record_measurable W (h.channels j)

theorem shifts_tape (j : ℕ) : Rich ((ν₀).map (h.tape j)) :=
  Channel.record_rich W (h.channels j)

def injection (j : ℕ) : RealTorusL2 →L[ℝ] h.Tape j :=
  ContinuousLinearMap.pi fun i =>
    if i.val = 0 then (h.channels j i).lift else 0

theorem injection_bound (j : ℕ) :
    ‖h.injection j‖ ≤ ‖tests φ h.data.i.positive‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [injection,ContinuousLinearMap.pi_apply]
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    refine ((h.channels j i).lift.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((h.channels j i).lift_bound.trans ?_) (norm_nonneg _))
    simp [channels,hi]
  rw [if_neg hi,ContinuousLinearMap.zero_apply,norm_zero]
  positivity

variable {z z' : ℕ → Ω} (hz : h.Accurate j z) (hz' : h.Accurate j z')
local notation "Δ" => dist (h.tape j z) (h.tape j z')

set_option maxHeartbeats 96000 in
private theorem bundle_dist {n : ℕ} {a : Fin n → Channel} (x y : Channel.Bundle a)
    (i : Fin n) (u : UnitTorus) : ‖(x i).val u - (y i).val u‖ ≤ dist x y := by
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f:=(x i).val) (g:=(y i).val) u).trans
    (dist_le_pi_dist x y i)

include hz hz' in
theorem tape_dist (i : Fin (j+1)) (x : UnitTorus) :
    |(realSample (Seed.copy W i.val) (h.channels j i).φ (h.channels j i).ε z) x -
      (realSample (Seed.copy W i.val) (h.channels j i).φ (h.channels j i).ε z') x| ≤ Δ := by
  rw [← hz i,← hz' i,← Real.norm_eq_abs]
  exact bundle_dist (a:=h.channels j) (h.tape j z) (h.tape j z') i x

include hz hz' in
theorem tape_aux (i : ℕ) (hi : i < j) (x : UnitTorus) :
    |m.input W s.grid ⌊A⌋₊ i (restore W z) x - m.input W s.grid ⌊A⌋₊ i (restore W z') x| ≤
      s.grid.t (i+1)*((⌊A⌋₊:ℝ)⁻¹*Δ) := by
  have ht := s.grid.pos (i+1)
  have he := h.tape_dist hz hz' ⟨i+1,Nat.succ_lt_succ hi⟩ x
  simp only [channels,Nat.succ_ne_zero,↓reduceIte] at he
  rw [Method.input,Method.input,aux_apply,aux_apply,← mul_sub,abs_mul,
    Real.sq_sqrt ht.le,abs_of_nonneg (by positivity : 0 ≤ (⌊A⌋₊:ℝ)⁻¹*s.grid.t (i+1))]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (⌊A⌋₊:ℝ)⁻¹*s.grid.t (i+1))).trans_eq
    (by ring)

include hz hz' in
theorem tape_initial :
    ‖h.source.V (restore W z) - h.source.V (restore W z')‖ ≤
      ‖coupling h.data.i.strength h.data.i.ε‖*Δ := by
  rw [source,Seed.potential,Seed.potential,restore_field,restore_field]
  refine ((Clipping.initial_lip B h.data.i.strength h.data.i.ε (h.data.c-1)).dist_le_mul
    (φ.sample (Seed.copy W 0) h.data.i.ε z) (φ.sample (Seed.copy W 0) h.data.i.ε z')
    |>.trans ?_) |>.trans' (le_of_eq (dist_eq_norm _ _).symm)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ dist_nonneg).mpr ?_
  intro x
  have he := h.tape_dist hz hz' 0 x
  rw [ContinuousMap.sub_apply,show φ.sample (Seed.copy W 0) h.data.i.ε z x -
    φ.sample (Seed.copy W 0) h.data.i.ε z' x =
      (((φ.sample (Seed.copy W 0) h.data.i.ε z x).re -
        (φ.sample (Seed.copy W 0) h.data.i.ε z' x).re : ℝ):ℂ) by
          apply Complex.ext <;> simp [φ.sample_real],Complex.norm_real,Real.norm_eq_abs]
  exact he

end Room
end Gauge
end Critical.Shield.Method.Vary
