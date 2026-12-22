import PaperAlignment.AnchorNorm
import PaperAlignment.PowerSigmaBase
import Critical.LoopAxis

/-! The two scalar Fourier readings and the projection on I and Δ.
The multiplier acts on a heat vector, which belongs to the domain of Δ. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open TwoLoop.Return.Difference
local notation "I" => Grid 4

def first : I := axis 0
theorem first_square : frequency first = (2*Real.pi)^2 := freq_sq 0
theorem origin_square : frequency 0 = 0 := by
  simp [frequency,gridPoint]

def slope (f : I → ℝ) := (f 0 - f first) / (2*Real.pi)^2
def project (f : I → ℝ) (k : I) := f 0 - slope f * frequency k
def residual (f : I → ℝ) (k : I) := f k - project f k

theorem project_origin (f : I → ℝ) : project f 0 = f 0 := by
  simp [project,origin_square]

theorem project_axis (f : I → ℝ) (i : Fin 4) : project f (axis i) = f first := by
  have he : frequency (axis i) = (2*Real.pi)^2 := freq_sq i
  rw [project,slope,he,div_mul_cancel₀ _ (by positivity),sub_sub_cancel]

theorem residual_axes (f : I → ℝ) (h : ∀ i, f (axis i) = f first) :
    residual f 0 = 0 ∧ ∀ i, residual f (axis i) = 0 := by
  simp only [residual,project_origin,project_axis,h,sub_self,implies_true,and_self]

theorem project_idem (f : I → ℝ) : project (project f) = project f := by
  have he : project f first = f first := project_axis f 0
  funext k
  rw [project,project_origin,slope,project_origin,he]
  rfl

/-- This implements Π on the common Fourier domain before smoothing. -/
def projection (f : I → ℝ) (v : UnitTorusDomain) : UnitTorusL2 :=
  (f 0 : ℂ) • (v : UnitTorusL2) - (slope f : ℂ) • bareDomainOperator 0 v

theorem projection_repr (f : I → ℝ) (v : UnitTorusDomain) (k : I) :
    (torusOperatorFourierBasis 1).repr (projection f v) k =
      (project f k : ℂ) * (torusOperatorFourierBasis 1).repr (v:UnitTorusL2) k := by
  rw [projection,map_sub,map_smul,map_smul]
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,bareDomainOperator_repr,
    massiveFrequency,zero_add,project,Complex.ofReal_sub,Complex.ofReal_mul]
  change _ - (slope f : ℂ) * ((frequency k : ℂ) * _) = _
  ring

variable {t : ℝ} (ht : 0 < t)
def projectedKernel (f : I → ℝ) (x : Ends) : ℂ :=
  ⟪physicalHeatVector ht x.1,projection f (physicalHeatDomain ht x.2)⟫_ℂ

def remainder (f : I → ℝ) (E : Ends → ℂ) (z : Relative 1) :=
  E (0,z 0) - projectedKernel ht f (0,z 0)

def F (f : I → ℝ) (E : Ends → ℂ) (r : ℝ) := expense 1 r (remainder ht f E)

theorem F_formula (f : I → ℝ) (E : Ends → ℂ) (r : ℝ) :
    F ht f E r = r^2 * ∫ z : Relative 1, (1 + uvVertexDiameter (Fin.cons 0 z) / r)^8 *
      ‖E (0,z 0) - ⟪physicalHeatVector ht 0,projection f (physicalHeatDomain ht (z 0))⟫_ℂ‖ := by
  unfold F expense ordinaryCumulantNorm scaledCumulantNorm
  norm_num
  rfl

end Critical.Tangent.Anchored
end
