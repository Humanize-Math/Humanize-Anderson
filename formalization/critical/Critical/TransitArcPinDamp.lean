import Critical.TransitArcPinMeasured

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinDampSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

theorem pin_scalar_smooth (T : Op) (hc : 0 ≤ C) (hw : 0 ≤ w) :
    SmoothAt T ((C:ℂ) • (1:Op)) w C := by
  have he : bracket T ((C:ℂ) • (1:Op)) = 0 := by
    rw [bracket,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self]
  constructor
  · refine (norm_smul_le (C:ℂ) (1:Op)).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc ContinuousLinearMap.norm_id_le
  · rw [he,norm_zero]
    positivity
  rw [double,he,bracket,mul_zero,zero_mul,sub_zero,norm_zero]
  positivity

theorem pin_normalize (hc : 0 < C)
    (h : Pinned (modShift (direction i j)) U (mode (-direction i j))
      (Real.sqrt t) (C*(t*A)))
    (hk : ∀ k, Switched i j k → ‖U (mode k)‖ ≤ C*(t*A)) :
    PinWave t i j (((C⁻¹:ℝ):ℂ) • U) A := by
  have he (S R : Op) : bracket S (((C⁻¹:ℝ):ℂ) • R) =
      ((C⁻¹:ℝ):ℂ) • bracket S R := by
    rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]
  have hs {Z : Op} {f : E₀} {b : ℝ} (hz : ‖Z f‖ ≤ C*b) :
      ‖(((C⁻¹:ℝ):ℂ) • Z) f‖ ≤ b := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ C⁻¹),inv_mul_le_iff₀ hc]
    exact hz
  refine ⟨⟨hs h.zero,?_,?_⟩,fun k hu => hs (hk k hu)⟩
  · rw [he]
    exact hs (h.one.trans_eq (mul_left_comm _ _ _))
  rw [double,he,he]
  exact hs (h.two.trans_eq (mul_left_comm _ _ _))

theorem pin_damped (ht : 0 < t) (hu : 0 ≤ A) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : ∀ k, Switched i j k → |entry (mode k) U| ≤ t*A)
    (h : Pinned (modShift (direction i j)) (connector t a s*U)
      (mode (-direction i j)) (Real.sqrt t) (14000000*‖a‖*A))
    (hk : ∀ k, Switched i j k → ‖(connector t a s*U) (mode k)‖ ≤ 14000000*‖a‖*A) :
    PinMeasured t a s i j U A := by
  let C := 14000000*‖a‖/t
  have hc : 0 ≤ C := by unfold C; positivity
  have he := pin_scalar_smooth (modShift (direction i j)) hc (Real.sqrt_nonneg t)
  refine ⟨hl,((C:ℂ) • (1:Op)),?_⟩
  rcases hc.eq_or_lt with hz|hh
  · have h₀ : connector t a s = 0 := norm_le_zero_iff.mp
      ((connector_smooth ht ha hs (direction_bound i j)).zero.trans hz.ge)
    exact ⟨0,by rw [h₀,zero_mul,mul_zero],he,by
      constructor
      · constructor <;> simp [double,bracket] <;> positivity
      · intro k _
        simp only [ContinuousLinearMap.zero_apply,norm_zero]
        positivity⟩
  rw [show 14000000*‖a‖*A = C*(t*A) by unfold C; field_simp; ring] at h hk
  refine ⟨_,?_,he,pin_normalize hh h hk⟩
  rw [smul_mul_assoc,one_mul,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hh.ne',
    Complex.ofReal_one,one_smul]

end Critical.LinearFlow.Meter
