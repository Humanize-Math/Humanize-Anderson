import Critical.TangentFlowSpacePairSlot
import Critical.TangentFlowSpaceSensor

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory
open Critical.Shield.Method.Vary.Gauge.Shot.MotionData
set_option maxHeartbeats 480000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "Op" => UnitTorusOperator
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Rotation

variable {X Y : Slot (ℕ → Ω)} {c : ℂ}
  {U v : (ℕ → Ω) → Op} {p q : (ℕ → Ω) → Op × Op}

theorem extend (a : Compensated (P:=P) U v c X Y)
    (R : Op × Op →L[ℝ] Op) (hR : ∀ x, ‖R x‖ ≤ ‖x‖)
    (hp : ∀ z, R (p z) = v z) (hq : ∀ z, R (q z) = sandwich (v z) (U z)) :
    Rotation ν₀ q p c X Y := by
  obtain ⟨hx,hy,D,⟨f⟩,hd⟩ := a
  refine ⟨hx,hy,fun z => (D z).comp R,?_,?_⟩
  · refine ⟨f.read ∘ R,fun z => by rw [Function.comp_apply,hp,f.actual],
      f.smooth.comp R.contDiff,fun z => ?_,?_⟩
    · have h := f.derivative z
      rw [← hp] at h
      exact h.comp (p z) R.hasFDerivAt
    obtain ⟨K,hK,h⟩ := f.bound
    refine ⟨K,hK,fun z => ⟨(h z).1,?_,?_⟩⟩
    · apply ContinuousLinearMap.opNorm_le_bound _ hK
      intro x
      exact ((D z).le_of_opNorm_le (h z).2.1 (R x)).trans
        (mul_le_mul_of_nonneg_left (hR x) hK)
    · intro w
      refine ((h z).2.2 w).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [← hp,← hp,← map_sub]
      exact hR _
  · intro z
    rw [ContinuousLinearMap.comp_apply,hq,hd]

end Rotation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {U v : Ω → E} {X X' Y Y' : Slot Ω} {c : ℂ}

/-- Outside the common event the unrestricted calibration still contributes;
    the discarded derivative is only the physical one. -/
def rotatedGap (F : Set Ω) (X Y X' Y' : Slot Ω) : Slot Ω :=
  ⟨X'.value-Y'.value, (commonGap F X Y).tangent -
    ((X.tangent-X'.tangent)-(Y.tangent-Y'.tangent))⟩

omit [MeasurableSpace Ω] in
theorem rotatedGap_safe {F : Set Ω} {z : Ω} (hz : z ∈ F) :
    (rotatedGap F X Y X' Y').tangent z = X'.tangent z - Y'.tangent z := by
  simp only [rotatedGap,commonGap,Pi.sub_apply,Set.indicator_of_mem hz]
  abel

theorem Rotation.common (x : Rotation μ U v c X X') (y : Rotation μ U v c Y Y')
    {F : Set Ω} (hf : MeasurableSet F) :
    Rotation μ U v c (commonGap F X Y) (rotatedGap F X Y X' Y') := by
  obtain ⟨hx,he,D,⟨f⟩,hp⟩ := x
  obtain ⟨hy,hk,E,⟨g⟩,hq⟩ := y
  refine ⟨Discard.common_ok hx hy hf,congrArg₂ (· - ·) he hk,D-E,⟨f.difference g⟩,?_⟩
  intro z
  simp only [rotatedGap,Pi.sub_apply,ContinuousLinearMap.sub_apply,sub_sub_cancel,hp,hq,mul_sub]

end Critical.Tangent.Cubic
