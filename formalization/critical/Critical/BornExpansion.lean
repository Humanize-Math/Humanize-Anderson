import Critical.ContactFrozen

/-! Resolvent expansion with all realized insertions held fixed.
The error has an explicit two-sided quartic term. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance quarticFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

namespace Born
variable {A : Type*} [Ring A]

def polynomial (K Y D : A) :=
  Y-D + Y*K*Y - (Y*K*D + D*K*Y) + Y*K*Y*K*Y

def correction (K U Y D : A) :=
  let X := Y-D
  let H := U-X
  H + (H*K*U + X*K*H) + D*K*D +
    ((U-Y)*K*U*K*U + Y*K*(U-Y)*K*U + Y*K*Y*K*(U-Y))

theorem reduction {R K U : A} (h : R-K = K*(U+U*R*U)*K) (Y D : A) :
    U+U*R*U - polynomial K Y D =
      correction K U Y D + (U*K*U)*R*(U*K*U) := by
  have he : R = K+K*(U+U*R*U)*K := by rw [← h,add_sub_cancel]
  calc
    _ = U+U*(K+K*(U+U*R*U)*K)*U-polynomial K Y D := by rw [← he]
    _ = _ := by
      unfold polynomial correction
      dsimp only
      noncomm_ring

end Born

namespace Contact
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)

def bare (z : Ω) := -y.b.V z
def twice (z : Ω) := y.bare z * y.a.shortGreen y.s * y.bare z

theorem return_error (z : Ω) (Y D : UnitTorusOperator) :
    y.field z - Born.polynomial (y.a.shortGreen y.s) Y D =
      Born.correction (y.a.shortGreen y.s) (y.bare z) Y D +
        y.twice z * y.G z * y.twice z := by
  have he : y.bare z+y.bare z*y.G z*y.bare z = y.field z := by
    rw [bare,neg_mul,neg_mul,mul_neg,neg_neg,field]
  rw [← he]
  apply Born.reduction
  rw [he]
  exact screened_expansion y.frozen_free (y.inverse z) (y.screened_add z)

theorem twice_symm (z : Ω) (u v : UnitTorusL2) :
    ⟪y.twice z u,v⟫_ℂ = ⟪u,y.twice z v⟫_ℂ := by
  have hh (u v : UnitTorusL2) : ⟪y.bare z u,v⟫_ℂ = ⟪u,y.bare z v⟫_ℂ := by
    rw [bare,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,inner_neg_left,
      inner_neg_right,y.b.symm]
  simp only [twice,ContinuousLinearMap.mul_apply,hh,y.a.sym_short]

theorem return_pair (z : Ω) (Y D : UnitTorusOperator) (u v : UnitTorusL2) :
    ⟪u,y.field z v⟫_ℂ - ⟪u,Born.polynomial (y.a.shortGreen y.s) Y D v⟫_ℂ =
      ⟪u,Born.correction (y.a.shortGreen y.s) (y.bare z) Y D v⟫_ℂ +
        ⟪y.twice z u,y.G z (y.twice z v)⟫_ℂ := by
  rw [← inner_sub_right,← ContinuousLinearMap.sub_apply,y.return_error,
    ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,y.twice_symm]

end Contact
end Critical.Trajectory.FirstContact
