import PaperAlignment.CommonSwitch

/-! The positive smoothing width can be chosen below 1/100. The mass
term in D is removed from the heat so its Fourier symbol at zero is one. -/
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


open RealAxis RealAxis.HeatSymbol Decay Decay.MatrixLine
open Trajectory.FirstContact.Contact

namespace MatrixSmoothing
variable {σ S v : ℝ} (a : HeatSymbol)

variable (hσ : 0 < σ) (hu : σ ≤ 1) (hS : 0 < S)

theorem reserve_identity (f : UnitTorusL2) :
    torusFourierHeat (L := 1) (peel σ S) (peel_pos hσ hS).le (reserve a hσ hu hS f) =
      Screen.corr a (σ*S) (shift a S (σ*S) f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he : torusHeatSymbol 1 (peel σ S) k =
      (Real.exp (-(peel σ S)*frequency k):ℂ) := by
    rw [torusHeatSymbol,Complex.ofReal_exp]
    change Complex.exp _ = Complex.exp (↑(-(peel σ S)*squareSum (periodicFrequency 1 k)))
    push_cast
    rw [neg_mul]
  have hv := mul_pos hσ hS
  rw [torusFourierHeat_repr,reserve,torusFourierMultiplier_repr,
    Screen.corr_repr a hv,shift_repr a hS hv,he,←mul_assoc,←mul_assoc,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,multiplier,←mul_div_assoc,←mul_div_assoc,
    mul_comm _ (cutoffGreenSymbol (σ*S) _),cutoffGreenSymbol_mul_correctionSymbol hv (a.pos k),
    freeHeatSymbol,←Real.exp_add]
  rw [show -(peel σ S)*frequency k+(peel σ S*frequency k-σ*S*a.ω k) = -(σ*S)*a.ω k by ring]

theorem leg_row {G : KineticMatrix} (hG : matrixCube G (1/8))
    (x : UnitTorus) :
    leg (matrixHeat G hG) hσ hu hS x =
      (Real.exp (σ*S):ℂ) • shift (matrixHeat G hG) S (σ*S)
        (corrVector hG (mul_pos hσ hS) x) := by
  unfold leg
  congr 1
  let a := matrixHeat G hG
  let V := fun x => reserve a hσ hu hS (physicalHeatVector (L := 1) (peel_pos hσ hS) x)
  have hc : Continuous V := (reserve _ _ _ _).continuous.comp (continuous_physicalHeatVector _)
  have hd := corrVector_continuous hG (mul_pos hσ hS)
  apply ext_inner_right ℂ
  intro f
  rw [shift_sym _ hS (mul_pos hσ hS)]
  have he : (fun x => ⟪V x,f⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)]
      ⇑(Screen.corr a (σ*S) (shift a S (σ*S) f)) := by
    rw [←reserve_identity a hσ hu hS]
    simp only [V,reserve_symmetric]
    exact (physicalHeat_apply_eventuallyEq_inner _ _).symm
  exact congrFun (Measure.eq_of_ae_eq (he.trans (corrVector_inner hG (mul_pos hσ hS) _).symm)
    (hc.inner continuous_const) (hd.inner continuous_const)) x

end MatrixSmoothing
end Critical.Shield.Reset
