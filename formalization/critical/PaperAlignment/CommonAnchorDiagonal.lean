import PaperAlignment.CommonAnchorFourier

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}
variable {U : Reference y} {V : Reference z}

def anchorCore (U : Reference y) (hσ : 0 < σ) (hu : σ ≤ 1) (w : Space Ω) :=
  ContinuousLinearMap.adjoint (anchorPost U hσ hu) * (U.R w - U.heat.shortGreen y.s) *
    anchorPost U hσ hu

theorem anchor_smear (U : Reference y) (w : Space Ω) (p : Pair) :
    anchorEntry U hσ hu w p = ((y.S^3:ℝ):ℂ)*
      physicalHeatSmoothedKernel (peel_pos hσ y.positive) (anchorCore U hσ hu w) p := by
  rw [physicalHeatSmoothedKernel,anchorCore,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem anchor_diagonal (U : Reference y) (w : Space Ω) (k : Grid 4) :
    (∫ p, wave k p * anchorEntry U hσ hu w p ∂ρ) =
      ((y.S^3:ℝ):ℂ)*(Real.exp (-(2*σ*y.S)*(U.heat.ω k-1)):ℂ)*
        (U.measureAt U.G k w : ℂ) := by
  simp_rw [anchor_smear,wave,mul_left_comm _ ((y.S^3:ℝ):ℂ)]
  rw [integral_const_mul,integral_physicalHeatSmoothedKernel_modePairing,anchorCore,
    torusOperatorKernelCoeff,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,mul_assoc (conj _),← inner_smul_right,
    ← map_smul,← inner_smul_left,anchor_post, map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_mul,← anchor_entry]
  rw [show -(2*σ*y.S)*(U.heat.ω k-1) =
    -(σ*y.S)*(U.heat.ω k-1) + -(σ*y.S)*(U.heat.ω k-1) by ring,Real.exp_add,
    Complex.ofReal_mul]
  ring

theorem anchor_mass (U : Reference y) (w : Space Ω) :
    mass (anchorEntry U hσ hu) w = ((y.S^3:ℝ):ℂ)*(U.measureAt U.G 0 w:ℂ) := by
  have he := anchor_diagonal hσ hu U w 0
  have hh : U.heat.ω 0 = 1 := TwoLoop.Physical.symbol_zero
  simpa only [mass,wave_zero,one_mul,hh,sub_self,mul_zero,
    Real.exp_zero,Complex.ofReal_one,mul_one] using he

end Comparison
end Critical.Shield.Reset
