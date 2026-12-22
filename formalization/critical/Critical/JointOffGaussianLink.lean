import Critical.JointOffGaussianExp
import Critical.AlarmForceConnector
import Critical.JointOffSources

/-! Identification of the residual connector used by the mass flow
with the lattice Gaussian, at every matrix in the kinetic cube. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Gaussian
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 890000

theorem heat_coeff {t : ℝ} (ht : 0 < t) (x : UnitTorus) (k : Grid 4) :
    ⟪physicalHeatVector ht x,torusOperatorMode 1 k⟫_ℂ =
      (Real.exp (-t*frequency k) : ℂ) * torusOperatorModeFn 1 k x := by
  rw [L2.inner_def]
  calc
    _ = ∫ y : UnitTorus, (compactTorusHeat4 1 t (x-y) : ℂ) * torusOperatorModeFn 1 k y := by
      apply integral_congr_ae
      filter_upwards [eventuallyEq_physicalHeatVector ht x,torusOperatorMode_coe (L := 1) k]
        with y hy hk
      rw [hy,hk,RCLike.inner_apply]
      simp [torusHeatKernel,mul_comm,Complex.conj_ofReal]
    _ = ∫ y : UnitTorus, (compactTorusHeat4 1 t y : ℂ) * torusOperatorModeFn 1 k (x-y) := by
      rw [← integral_sub_left_eq_self (fun y : UnitTorus =>
        (compactTorusHeat4 1 t y : ℂ) * torusOperatorModeFn 1 k (x-y)) volume x]
      simp
    _ = _ := by
      simp_rw [torusOperatorModeFn_sub,mul_comm (torusOperatorModeFn 1 k x),← mul_assoc]
      rw [integral_mul_const,compactTorusHeat4_fourierMultiplier 1 ht,neg_mul,
        Complex.ofReal_exp,Complex.ofReal_neg]
      rfl

theorem identity {G : KineticMatrix} (hG : matrixCube G (1/8)) (l : ℝ) (x y : UnitTorus) :
    Mass.Force.kernel (matrixHeat G hG) l (x,y) =
      ((2*Mass.radiusTime l:ℝ):ℂ)*Symbol.kernel (profile G (Real.exp l)) (x,y) := by
  let e := torusOperatorFourierBasis 1
  let u := physicalHeatVector (Mass.Force.eighth l) x
  let v := physicalHeatVector (Mass.Force.eighth l) y
  let R := Mass.Force.residual (matrixHeat G hG) l
  refine (e.tsum_inner_mul_inner u (R v)).symm.trans ?_
  rw [Symbol.kernel,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  change ⟪u,e k⟫_ℂ * ⟪e k,R v⟫_ℂ = _
  rw [← HilbertBasis.repr_apply_apply]
  unfold e R
  rw [Mass.Force.residual,torusFourierMultiplier_repr,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,← inner_conj_symm (torusOperatorMode 1 k) v]
  unfold u v
  rw [heat_coeff,heat_coeff,map_mul,Complex.conj_ofReal]
  let q := Real.exp (-(Mass.radiusTime l/8)*frequency k)
  have he : (q:ℂ)*Mass.Force.residualSymbol (matrixHeat G hG) l k*q =
      ((2*Mass.radiusTime l:ℝ):ℂ)*profile G (Real.exp l) k := by
    unfold Mass.Force.residualSymbol q profile
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [mul_left_comm _ (2*Mass.radiusTime l),mul_assoc,← Real.exp_add,← Real.exp_add]
    change 2*Mass.radiusTime l*Real.exp _ = 2*Mass.radiusTime l*
      Real.exp (-(Mass.radiusTime l)*(matrixSymbol G k - frequency k/4))
    simp only [matrixHeat]
    ring_nf
  change (q:ℂ)*torusOperatorModeFn 1 k x*
      (↑(Mass.Force.residualSymbol (matrixHeat G hG) l k)*((q:ℂ)*conj (torusOperatorModeFn 1 k y))) =
      ((2*Mass.radiusTime l:ℝ):ℂ)*(profile G (Real.exp l) k*torusOperatorModeFn 1 k x*
        conj (torusOperatorModeFn 1 k y))
  linear_combination (torusOperatorModeFn 1 k x*conj (torusOperatorModeFn 1 k y))*he

def link (a : RealAxis.HeatSymbol) (l : ℝ) : Test :=
  ⟨fun z => (Mass.Force.kernel a l z).re,Complex.continuous_re.comp (Mass.Force.kernel_cont a l)⟩

theorem link_bound :
    ∃ D γ : ℝ, 0 ≤ D ∧ 0 < γ ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (l : ℝ), Real.exp l ≤ 1 → 2*Real.pi*Real.exp l ≤ 1 →
      Source.Link (link (matrixHeat G hG) l) (Real.exp l) D γ := by
  obtain ⟨B,γ,hB,hγ,h⟩ := exponential
  refine ⟨2*B,γ,by positivity,hγ,?_⟩
  intro G hG l h₁ h₂ x y
  refine (Complex.abs_re_le_norm (Mass.Force.kernel (matrixHeat G hG) l (x,y))).trans ?_
  rw [identity,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by have := Mass.pos l; positivity)]
  refine (mul_le_mul_of_nonneg_left (h hG (Real.exp_pos _) h₁ h₂ x y)
    (by have := Mass.pos l; positivity)).trans_eq ?_
  unfold Mass.radiusTime Source.edge
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Gaussian
