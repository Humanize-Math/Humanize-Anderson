import PaperAlignment.CommonPrescribedMotion

noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPathMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

namespace Exposure

variable {Z : Type} [MeasurableSpace Z] {s δ σ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (a : Exposure Z hₐ s δ) (z : Z)

variable {ν : Measure Z} [IsFiniteMeasure ν] {D : Z → Operator} {M : ℝ}

/-- Deterministic potential bounds and a majorant for the bare jet give a
majorant for the inverse derivative on the whole probability space. -/
theorem motion_dominated (v : State) (hm : ∀ z, ‖a.bare.V z‖ ≤ M)
    {f : Z → ℝ} (hf : MemLp f 128 ν) (hd : ∀ z, ‖D z‖ ≤ f z) :
    ∃ g : Z → ℝ, MemLp g 128 ν ∧ ∀ z, ‖a.motion z v (D z)‖ ≤ g z := by
  let C := 8*‖kinetic v‖ * (1+(1+time s*M)/δ)
  let c := time s / δ
  have ht := time_pos s
  have hδ := a.pos
  refine ⟨fun z => c * (C + c * f z), ((memLp_const C).add (hf.const_mul c)).const_mul c,?_⟩
  intro z
  have h₁ : 8*‖kinetic v‖ * (1+(1+time s*‖a.bare.V z‖)/δ) ≤ C := by
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm z) ht.le)) hδ.le)) (by positivity)
  have h₂ : ‖D z‖ * time s / δ ≤ c * f z :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hd z) ht.le)
      hδ.le).trans_eq (by unfold c; ring)
  refine ((div_le_iff₀ ht).mp (a.motion_bound z v (D z))).trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add h₁ h₂) hδ.le) ht.le).trans_eq ?_
  unfold c
  ring

end Exposure
end Critical.Shield.Prescribed
