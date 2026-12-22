import PaperAlignment.CommonHeat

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

def shiftDiff (S v : ℝ) := Screen.corr a v - Screen.corr a S

def shift (S v : ℝ) := 1 - green a v * shiftDiff a S v

theorem shift_repr (hS : 0 < S) (hv : 0 < v) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (shift a S v f) k =
      ((cutoffGreenSymbol v (a.ω k) / cutoffGreenSymbol S (a.ω k):ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr f k := by
  have hh : 1 - cutoffGreenSymbol v (a.ω k) *
      (correctionSymbol v (a.ω k) - correctionSymbol S (a.ω k)) =
      cutoffGreenSymbol v (a.ω k) / cutoffGreenSymbol S (a.ω k) := by
    have he := cutoffGreenSymbol_mul_regularized hv (a.pos k)
    rw [eq_div_iff (cutoffGreenSymbol_pos hS (a.pos k)).ne',
      show 1 - cutoffGreenSymbol v (a.ω k) *
        (correctionSymbol v (a.ω k) - correctionSymbol S (a.ω k)) =
        cutoffGreenSymbol v (a.ω k) * (a.ω k + correctionSymbol S (a.ω k)) by
          linear_combination -he]
    rw [mul_assoc,mul_comm _ (cutoffGreenSymbol S _),cutoffGreenSymbol_mul_regularized hS
      (a.pos k),mul_one]
  rw [←hh,shift,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,green_repr a hv,
    shiftDiff,ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
    Screen.corr_repr a hv,Screen.corr_repr a hS,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_sub,sub_mul,one_mul,mul_assoc,sub_mul]

theorem shift_sym (hS : 0 < S) (hv : 0 < v) (u g : UnitTorusL2) :
    ⟪shift a S v u,g⟫_ℂ = ⟪u,shift a S v g⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (shift a S v u) g,← e.inner_map_map u (shift a S v g),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (shift a S v u) k,e g k⟫_ℂ = ⟪e u k,e (shift a S v g) k⟫_ℂ
  simp only [e,shift_repr a hS hv,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

theorem shift_relation (hS : 0 < S) (hv : 0 < v) (f : UnitTorusL2) :
    green a S (shift a S v f) = green a v f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [green_repr a hS,green_repr a hv,shift_repr a hS hv,←mul_assoc,
    ←Complex.ofReal_mul,mul_div_cancel₀ _ (cutoffGreenSymbol_pos hS (a.pos k)).ne']

end MatrixSmoothing
end Critical.Shield.Reset
