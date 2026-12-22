import Critical.ContactEighthState
import Critical.ContactQuarterMedium
import Critical.JointOffRoughGrid

/-! The quarter-time anisotropic heat test is a contraction of the
isotropic eighth-time test, including matrices on the cube boundary. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

variable {G : KineticMatrix} (hG : matrixCube G (1/8))
  {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)


open Shield Shield.Alarm
variable {B : ℝ}

theorem eighth_range (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Ω δ),
      y.a = matrixHeat G hG → y.S = w^2 → ∀ z, Decay.Prepared (y.b.V z) w B →
      OffBall.Source.KernelCost y.eighth w C γ (y.field z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Mass.kernel_exponential (by norm_num : (0:ℝ) < 1/8) hd hB
  refine ⟨C,γ,hc,hγ,?_⟩
  intro w hw hu hπ G hG y ha ht z hz x v
  have ht' : y.S/8 = 1/8*w^2 := by rw [ht]; ring
  have ht'' : 4*(y.S/8) ≤ 1 := by rw [ht]; nlinarith only [hw,hu]
  let p := y.medium hG z ha ht
  have he := h hw hu hπ y.eighth ht' ht'' hG p hz x v
  change w^6*‖physicalHeatSmoothedKernel y.eighth p.effective (x,v)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ w^6)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 6 hw.ne')]
  rfl

end Critical.Trajectory.FirstContact.Contact
