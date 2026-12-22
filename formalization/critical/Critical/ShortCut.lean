import Critical.ShortScale

/-!
# Localizing the two-radius estimate in §13

The small norm of the smoothed effective potential is needed only
between two spatial cutoffs. The two tails are charged to the exterior
operators, where localization is available before estimating the norm.
-/

noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

private theorem norm_three (X A Y : UnitTorusOperator) :
    ‖X*A*Y‖ ≤ ‖X‖ * ‖A‖ * ‖Y‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- No projection identity is needed for C, so smooth spatial cutoffs
and sharp restrictions are both allowed. -/
theorem cut_bound (X A Y C : UnitTorusOperator) :
    ‖X*A*Y‖ ≤ ‖X‖ * ‖C*A*C‖ * ‖Y‖ +
      (‖X-X*C‖ * ‖Y‖ + ‖X*C‖ * ‖Y-C*Y‖) * ‖A‖ := by
  have he : X*A*Y =
      X*(C*A*C)*Y + ((X-X*C)*A*Y + (X*C)*A*(Y-C*Y)) := by
    simp only [sub_mul,mul_sub,mul_assoc]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (norm_three _ _ _) ((norm_add_le _ _).trans ?_))
  exact (add_le_add (norm_three _ _ _) (norm_three _ _ _)).trans_eq (by ring)

namespace ShortAt
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

private theorem scale_inverse {T : Readout.Hamiltonian} {A : UnitTorusOperator}
    (hw : 0 < w) (hi : IsDomainInverse T A) :
    IsDomainInverse (((w^2:ℝ):ℂ) • T) (ShortLift.R w A) := by
  rw [ShortLift.R,Complex.ofReal_inv]
  exact Readout.scaled_inverse hi (Complex.ofReal_ne_zero.mpr (pow_pos hw 2).ne')

/-- Exact two-radius identity before taking norms. Both inverses are
rescaled in units of w, including the inverse at the larger radius. -/
theorem radius_identity (ha : reference b.p = HeatVectors.a z) (ω : Ω × ℝ) :
    let d := y.random hw h₁ z
    y'.upper ω - d.K' = (1 + y'.upper ω * y.Dstar) * (d.W ω - d.K) * (1 + y.Dstar * d.K') -
      y'.upper ω * y.Ustar y' ω * d.W ω * (1 + y.Dstar * d.K') := by
  let d := y.random hw h₁ z
  let v : ℂ := ((w^2:ℝ):ℂ)
  let s := -Real.log w
  let r := -Real.log (N^(1/50:ℝ)*w)
  let H := reference b.p
  have hK : IsDomainInverse (v • H.screened s H.D) d.K := by
    unfold H
    rw [ha]
    exact scale_inverse hw (HeatVectors.green_inverse z s)
  have hJ : IsDomainInverse (v • H.screened r H.D) d.K' := by
    unfold H
    rw [ha]
    exact scale_inverse hw (HeatVectors.green_inverse z r)
  have hD : y.Dstar = v • (H.L s - H.L r) := rfl
  have hU : y.Ustar y' ω = v • (y'.U ω - y.U ω) := rfl
  have hW : IsDomainInverse (v • y.T ω) (d.W ω) := scale_inverse hw (y.inverse ω)
  have hA : IsDomainInverse (v • y'.T ω) (y'.upper ω) := scale_inverse hw (y'.inverse ω)
  refine short_resolvent_domain hW hA hK hJ ?_ ?_
  · intro u
    rw [LinearMap.smul_apply,LinearMap.smul_apply,y.apply,y'.apply,hD,hU]
    change v • (H.D u + H.L r (u:UnitTorusL2) + y'.U ω (u:UnitTorusL2)) =
      v • (H.D u + H.L s (u:UnitTorusL2) + y.U ω (u:UnitTorusL2)) -
      v • (H.L s (u:UnitTorusL2) - H.L r (u:UnitTorusL2)) +
      v • (y'.U ω (u:UnitTorusL2) - y.U ω (u:UnitTorusL2))
    simp only [smul_add,smul_sub]
    abel
  · intro u
    rw [LinearMap.smul_apply,LinearMap.smul_apply,HeatSymbol.screened_apply,
      HeatSymbol.screened_apply,hD,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,smul_sub,smul_add,smul_add]
    abel

/-- Keeping the middle product intact until applying cut_bound
avoids requiring any small global bound for S V S. -/
theorem smoothCut (ha : reference b.p = HeatVectors.a z) (ω : Ω × ℝ)
    (C : UnitTorusOperator) {T S X Y : UnitTorusOperator}
    (hx : T.adjoint * (1 + y'.upper ω * y.Dstar) * (y.random hw h₁ z).K = X*S)
    (hy : (y.random hw h₁ z).K * (1 + y.Dstar * (y.random hw h₁ z).K') * T = S*Y) :
    let d := y.random hw h₁ z
    ‖T.adjoint * (d.R ω-d.K') * T‖ ≤ ‖T.adjoint * (d.R ω-y'.upper ω) * T‖ +
      ((‖X‖ * ‖C*(S*d.V ω*S)*C‖ * ‖Y‖ +
        (‖X-X*C‖ * ‖Y‖ + ‖X*C‖ * ‖Y-C*Y‖) * ‖S*d.V ω*S‖) +
      ‖T.adjoint * (y'.upper ω * y.Ustar y' ω * d.W ω * (1 + y.Dstar * d.K')) * T‖) := by
  let d := y.random hw h₁ z
  let A := y'.upper ω
  let D₀ := y.Dstar
  let U₀ := y.Ustar y' ω
  have hmid : T.adjoint * ((1 + A*D₀)*(d.K*d.V ω*d.K)*(1 + D₀*d.K')) * T =
      X*(S*d.V ω*S)*Y := by
    calc
      _ = (T.adjoint * (1 + A*D₀) * d.K) * d.V ω * (d.K * (1 + D₀*d.K') * T) := by
        simp only [mul_assoc]
      _ = _ := by
        change T.adjoint * (1 + A*D₀) * d.K = X*S at hx
        change d.K * (1 + D₀*d.K') * T = S*Y at hy
        rw [hx,hy]
        simp only [mul_assoc]
  have hid : A - d.K' = (1 + A*D₀) * (d.W ω - d.K) * (1 + D₀*d.K') -
      A*U₀*d.W ω*(1 + D₀*d.K') := y.radius_identity y' hw h₁ z ha ω
  have he : d.W ω - d.K = d.K*d.V ω*d.K := y.effective hw h₁ z ha ω
  have hsub : T.adjoint * (A-d.K') * T =
      X*(S*d.V ω*S)*Y - T.adjoint * (A*U₀*d.W ω*(1 + D₀*d.K')) * T := by
    rw [hid,he,mul_sub,sub_mul,hmid]
  have ht : T.adjoint * (d.R ω-d.K') * T = T.adjoint * (d.R ω-A) * T +
      (X*(S*d.V ω*S)*Y - T.adjoint * (A*U₀*d.W ω*(1 + D₀*d.K')) * T) := by
    rw [← sub_add_sub_cancel (d.R ω) A d.K',mul_add,add_mul,hsub]
  dsimp only
  rw [ht]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
    (add_le_add (cut_bound _ _ _ _) le_rfl)))

end ShortAt
end Critical.ShortTest

