import Critical.BornPair

/-! A one-step trial state absorbs the unscreened linear noise.
The middle inverse only acts on the defect. Each perturbation
of the bare field acts on a vector linear in the Gaussian field. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

namespace Born

section
variable {A : Type*} [Ring A]

theorem trial_identity {R K U : A} (hl : (1-K*U)*R = K) (hr : R*(1-U*K) = K)
    (Y D : A) :
    U+U*R*U-polynomial K Y D =
      (1+Y*K)*(U-Y+D)*(1+K*Y) - Y*K*D*K*Y +
      (U-Y+Y*K*U)*R*(U-Y+U*K*Y) := by
  have he : (U-Y+Y*K*U)*R*(U-Y+U*K*Y) =
      U*R*U - Y*K*U - U*K*Y + Y*K*(1-U*K)*Y := by
    rw [show U-Y+Y*K*U = U-Y*(1-K*U) by noncomm_ring,
      show U-Y+U*K*Y = U-(1-U*K)*Y by noncomm_ring,
      sub_mul,mul_assoc Y (1-K*U),hl,sub_mul,mul_sub,mul_sub,
      ← mul_assoc (U*R) (1-U*K),mul_assoc U R (1-U*K),hr]
    noncomm_ring
  rw [he,polynomial]
  noncomm_ring

end

def trial (K Y : UnitTorusOperator) (f : UnitTorusL2) := f+K (Y f)
def defect (K U Y : UnitTorusOperator) (f : UnitTorusL2) := U (trial K Y f)-Y f

theorem defect_split (K U Y D : UnitTorusOperator) (f : UnitTorusL2) :
    defect K U Y f = (U-Y+D) (trial K Y f) - D (trial K Y f) + Y (K (Y f)) := by
  simp only [defect,trial,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_add]
  abel

theorem trial_pair {R K U Y : UnitTorusOperator} (hl : (1-K*U)*R = K) (hr : R*(1-U*K) = K)
    (hk : ∀ u v, ⟪u,K v⟫_ℂ = ⟪K u,v⟫_ℂ) (hy : ∀ u v, ⟪u,Y v⟫_ℂ = ⟪Y u,v⟫_ℂ)
    (hu : ∀ u v, ⟪u,U v⟫_ℂ = ⟪U u,v⟫_ℂ) (D : UnitTorusOperator)
    (f g : UnitTorusL2) :
    ⟪f,(U+U*R*U-polynomial K Y D) g⟫_ℂ =
      ⟪trial K Y f,(U-Y+D) (trial K Y g)⟫_ℂ -
      ⟪K (Y f),D (K (Y g))⟫_ℂ + ⟪defect K U Y f,R (defect K U Y g)⟫_ℂ := by
  have h₁ (u : UnitTorusL2) : ⟪f,(1+Y*K) u⟫_ℂ = ⟪trial K Y f,u⟫_ℂ := by
    rw [trial,inner_add_left,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply,inner_add_right,hy,hk]
  have h₂ (u : UnitTorusL2) : ⟪f,(U-Y+Y*K*U) u⟫_ℂ = ⟪defect K U Y f,u⟫_ℂ := by
    simp only [defect,trial,map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      hy,hk,hu]
    abel
  have h₃ : (U-Y+U*K*Y) g = defect K U Y g := by
    simp only [defect,trial,map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply]
    abel
  rw [trial_identity hl hr,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    inner_add_right,inner_sub_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    h₁,ContinuousLinearMap.mul_apply _ (U-Y+U*K*Y),
    ContinuousLinearMap.mul_apply (U-Y+Y*K*U) R,h₂,h₃]
  simp only [ContinuousLinearMap.mul_apply,h₃,hy,hk]
  rfl

end Born
end Critical.Trajectory.FirstContact
