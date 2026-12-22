import Critical.NodePerturb
import Critical.ScalarAdjust
import Critical.StayOriginal

/-! Transfer of the resolvent difference through the bounded
imaginary potential. We pay the two factors in operator norm. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

open Collar.Node (Update update drive)

private theorem factor_bound {A B : UnitTorusOperator} {σ : ℝ} (hσ : 0 < σ)
    (hu : σ ≤ 1) (h : ‖A‖*‖B‖ ≤ σ⁻¹) : ‖1-A*B‖ ≤ 2*σ⁻¹ := by
  have he : ‖(1:UnitTorusOperator)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [ContinuousLinearMap.one_apply,one_mul]
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (he.trans ((one_le_inv₀ hσ).mpr hu))
    ((norm_mul_le _ _).trans h))

theorem update_diff {R S T U W : UnitTorusOperator} {σ H : ℝ}
    (d : Update R T W σ H) (e : Update S U W σ H)
    (hσ : 0 < σ) (hu : σ ≤ 1) (hw : ‖W‖ ≤ 1) :
    ‖T-U‖ ≤ (2*σ⁻¹)^2*‖R-S‖ := by
  have ht : (1-T*W)*R = T := by
    refine ContinuousLinearMap.ext fun f => ?_
    exact (d.right f).symm
  have hs : S*(1-W*U) = U := by
    refine ContinuousLinearMap.ext fun f => ?_
    change S (f - W (U f)) = U f
    rw [map_sub,← e.left]
  have he : T-U = (1-T*W)*(R-S)*(1-W*U) := by
    rw [mul_sub _ R S,ht,sub_mul,mul_assoc (1-T*W),hs,mul_sub,sub_mul,mul_one,one_mul,mul_assoc]
    abel
  have hl := factor_bound (A := T) (B := W) hσ hu
    ((mul_le_mul d.bounded hw (norm_nonneg _) (inv_nonneg.mpr hσ.le)).trans_eq (mul_one _))
  have hr := factor_bound (A := W) (B := U) hσ hu
    ((mul_le_mul hw e.bounded (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
    hr (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

def absorbHeat (D : UnitTorusOperator) (η : ℝ) :=
  (-(Complex.I*(η:ℂ))) • (D*D)

theorem heat_norm {D : UnitTorusOperator} {η : ℝ} (hd : ‖D‖ ≤ 1) (hη : 0 ≤ η)
    (hu : η ≤ 1) : ‖absorbHeat D η‖ ≤ 1 := by
  refine (norm_smul_le (-(Complex.I*(η:ℂ))) (D*D)).trans ?_
  rw [norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hη]
  have hb := (norm_mul_le D D).trans (mul_le_mul hd hd (norm_nonneg _) zero_le_one)
  exact (mul_le_mul hu hb (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem heated (A : RealAxis.Hamiltonian) (D : UnitTorusOperator) (η σ : ℝ) :
    drive (RealAxis.damp A (Complex.I*(σ:ℂ))) (absorbHeat D η) =
      dual A D η σ := by
  refine LinearMap.ext fun u => ?_
  change A u - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2) +
      (-(Complex.I*(η:ℂ))) • (D*D) u =
    A u - (Complex.I*(η:ℂ)) • (D*D) u - (Complex.I*(σ:ℂ)) • (u:UnitTorusL2)
  rw [neg_smul]
  abel

variable {Ω : Type*} [MeasurableSpace Ω] (b : Modes.Sample Ω)
  {D : UnitTorusOperator} {η σ : ℝ}
  (hp : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ) (hη : 0 ≤ η) (hσ : 0 < σ)
include hp hη hσ

theorem two_norm (x : Ω) : ‖two b D η σ x‖ ≤ σ⁻¹ := by
  have he : ∀ T : RealAxis.Hamiltonian, RealAxis.damp T 0 = T := by
    intro T; simp [RealAxis.damp]
  have hi := line_norm b x hp hη (q := 0) (by simpa using hσ : 0 < σ + (0:ℂ).im)
  simpa only [two,lineOp,he,Complex.zero_im,add_zero] using hi

theorem two_update (x : Ω) :
    Update (b.atDamping σ x) (two b D η σ x) (absorbHeat D η) σ
      (1 + ‖absorbHeat D η‖ * σ⁻¹) := by
  apply update (b.atDamping_spec σ hσ x) _ (two_norm b hp hη hσ x) le_rfl
  rw [heated]
  exact two_inverse b hp hη hσ x

theorem two_change (x : Ω) (c : Modes.Sample Ω)
    (hu : σ ≤ 1) (hd : ‖D‖ ≤ 1) (he : η ≤ 1) :
    ‖two b D η σ x - two c D η σ x‖ ≤
      (2*σ⁻¹)^2*‖b.atDamping σ x - c.atDamping σ x‖ :=
  update_diff (two_update b hp hη hσ x) (two_update c hp hη hσ x)
    hσ hu (heat_norm hd hη he)

end Critical.Trajectory.FirstContact
