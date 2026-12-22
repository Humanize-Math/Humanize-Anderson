import Critical.ContactQuarterRow
import Critical.ContactOriginPrice

/-! Self-adjointness of the centered source and its pairings at both heat times. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000


variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

theorem fluctuation_sym (z : Ω) (u v : UnitTorusL2) :
    ⟪u,(y.rawSource Q b).W z v⟫_ℂ = conj ⟪v,(y.rawSource Q b).W z u⟫_ℂ := by
  let T := potential y.unsmoothed y.S
  have he (ω : Ω) : ⟪u,T ω v⟫_ℂ = conj ⟪v,T ω u⟫_ℂ := by
    rw [inner_conj_symm]
    simp only [T,potential,ContinuousLinearMap.smul_apply,inner_smul_right,
      inner_smul_left,y.unsmoothed.symm,map_neg,Complex.conj_ofReal]
  simp only [Source.W,ContinuousLinearMap.sub_apply,inner_sub_right,map_sub,Source.M_apply,
    ← integral_inner ((y.rawSource Q b).integrable_apply _),← integral_conj]
  exact congrArg₂ (· - ·) (he z) (integral_congr_ae (.of_forall he))

theorem fluctuation_bound (z : Ω) (v : UnitTorusL2) :
    ‖(y.rawSource Q b).W z v‖ ≤ (y.S*(y.S/δ+y.S)+‖(y.rawSource Q b).M‖)*‖v‖ :=
  ((y.rawSource Q b).W z).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (y.raw_bound z) le_rfl)) (norm_nonneg _))

theorem density_quarter (z : Ω) (x v : UnitTorus) :
    y.originDensity Q (le_refl (1/4:ℝ)) z (x,v) =
      ⟪y.quarterVector x,(y.rawSource Q b).W z (y.quarterVector v)⟫_ℂ := by
  rw [← y.origin_eq Q b]
  simp only [density,physicalHeatSmoothedKernel,core,ContinuousLinearMap.mul_apply,
    quarterVector,← y.reserved_symmetric]

theorem density_bridge (z : Ω) (x v : UnitTorus) :
    y.originDensity Q (by norm_num : (0:ℝ) ≤ 1/4) z (x,v) =
      ⟪y.bridgeVector x,(y.rawSource Q b).W z (y.bridgeVector v)⟫_ℂ := by
  rw [← y.origin_eq Q b]
  simp only [density,physicalHeatSmoothedKernel,core,ContinuousLinearMap.mul_apply,
    bridgeVector,← y.reserved_symmetric]

end Critical.Trajectory.FirstContact.Contact
