import PaperAlignment.CommonBoth

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

def wave (k : Grid 4) (p : Pair) :=
  conj (torusOperatorModeFn 1 k p.1) * torusOperatorModeFn 1 k p.2

theorem wave_continuous (k : Grid 4) : Continuous (wave k) :=
  (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn k).comp continuous_fst)).mul
    ((continuous_unitTorusOperatorModeFn k).comp continuous_snd)

def post (y : Contact (Space Ω) β) (hσ : 0 < σ) (hu : σ ≤ 1) :=
  y.a.shortGreen y.s * ((Real.exp (σ*y.S):ℂ) • reserve y.a hσ hu y.positive)

theorem heat_post (y : Contact (Space Ω) β) (k : Grid 4) :
    torusHeatSymbol 1 (peel σ y.S) k • post y hσ hu (torusOperatorMode 1 k) =
      (Real.exp (-(σ*y.S)*(y.a.ω k-1)):ℂ) • torusOperatorMode 1 k := by
  let T := torusFourierHeat (L := 1) (peel σ y.S) (peel_pos hσ y.positive).le
  have he (f : UnitTorusL2) : post y hσ hu (T f) = operated y hσ hu f := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    simp only [post,operated,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,reserve,shortGreen,T,
      torusFourierMultiplier_repr,torusFourierHeat_repr]
    ring
  rw [← map_smul,← torusFourierHeat_apply_unit_mode (peel_pos hσ y.positive).le,he]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [operated_symbol]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← torusOperatorFourierBasis_apply,
    HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  split_ifs with hj
  · subst j; rfl
  · simp

def core (y : Contact (Space Ω) β) (hσ : 0 < σ) (hu : σ ≤ 1) (w : Space Ω) :=
  ContinuousLinearMap.adjoint (post y hσ hu) * y.field w * post y hσ hu

theorem smear (y : Contact (Space Ω) β) (w : Space Ω) (p : Pair) :
    paperHeatEntry y hσ hu w p = ((y.S^3:ℝ):ℂ)*
      physicalHeatSmoothedKernel (peel_pos hσ y.positive) (core y hσ hu w) p := by
  rw [physicalHeatSmoothedKernel,core,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem diagonal (y : Contact (Space Ω) β) (w : Space Ω) (k : Grid 4) :
    (∫ p, wave k p * paperHeatEntry y hσ hu w p ∂ρ) =
      ((y.S^3:ℝ):ℂ)*(Real.exp (-(2*σ*y.S)*(y.a.ω k-1)):ℂ)*
        torusOperatorKernelCoeff (y.field w) k k := by
  simp_rw [smear,wave,mul_left_comm _ ((y.S^3:ℝ):ℂ)]
  rw [integral_const_mul,integral_physicalHeatSmoothedKernel_modePairing,core,
    torusOperatorKernelCoeff,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,mul_assoc (conj _),← inner_smul_right,
    ← map_smul,← inner_smul_left,heat_post, map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc ((Real.exp _):ℂ),← Complex.ofReal_mul,← Real.exp_add,
    ← mul_assoc,torusOperatorKernelCoeff]
  rw [show -(σ*y.S)*(y.a.ω k-1) + -(σ*y.S)*(y.a.ω k-1) = -(2*σ*y.S)*(y.a.ω k-1) by ring]

end Comparison
end Critical.Shield.Reset
