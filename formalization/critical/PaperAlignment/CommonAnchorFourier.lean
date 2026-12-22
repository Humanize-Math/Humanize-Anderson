import PaperAlignment.CommonAnchorKernels
import PaperAlignment.CommonRecenterMatrix

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorFourierFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "e" => torusOperatorMode 1

def anchorPost (U : Reference y) (hσ : 0 < σ) (hu : σ ≤ 1) :=
  (Real.exp (σ*y.S):ℂ) • reserve U.heat hσ hu y.positive

theorem anchor_post (p : Reference y) (k : Grid 4) :
    torusHeatSymbol 1 (peel σ y.S) k • anchorPost p hσ hu (e k) =
      ((Real.exp (-(σ*y.S)*(p.heat.ω k-1))*Reference.coefficient y.S p.G k : ℝ):ℂ) • e k := by
  have he : reserve p.heat hσ hu y.positive (e k) =
      (multiplier p.heat σ y.S k:ℂ) • e k := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext l
    rw [reserve,torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hl : l = k
    · rw [hl]
    rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]
  have hv : torusHeatSymbol 1 (peel σ y.S) k =
      (Real.exp (-(peel σ y.S)*frequency k):ℂ) := by
    rw [torusHeatSymbol,Complex.ofReal_exp]
    change Complex.exp _ = Complex.exp (↑(-(peel σ y.S)*squareSum (periodicFrequency 1 k)))
    push_cast
    rw [neg_mul]
  have hc : cutoffGreenSymbol y.S (p.heat.ω k) * Reference.coefficient y.S p.G k = 1 :=
    cutoffGreenSymbol_mul_regularized y.positive (p.heat.pos k)
  rw [anchorPost,ContinuousLinearMap.smul_apply,hv,he,smul_smul,smul_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,MatrixSmoothing.multiplier,← mul_div_assoc,
    ← Real.exp_add,← Real.exp_add]
  rw [show -(peel σ y.S)*frequency k+σ*y.S+(peel σ y.S*frequency k-σ*y.S*p.heat.ω k) =
    -(σ*y.S)*(p.heat.ω k-1) by ring]
  rw [show ∀ x : ℝ, x / cutoffGreenSymbol y.S (p.heat.ω k) =
    x * Reference.coefficient y.S p.G k from fun x =>
      (div_eq_iff (cutoffGreenSymbol_pos y.positive (p.heat.pos k)).ne').mpr
        (by rw [mul_assoc,mul_comm _ (cutoffGreenSymbol _ _),hc,mul_one])]

theorem anchor_entry (p : Reference y) (w : Space Ω) (k : Grid 4) :
    ((Reference.coefficient y.S p.G k:ℂ)^2) *
      ⟪e k,(p.R w - p.heat.shortGreen y.s) (e k)⟫_ℂ = (p.measureAt p.G k w : ℂ) := by
  have hh : ⟪e k,e k⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,(torusOperatorMode_orthonormal 1).norm_eq_one]
    norm_num
  have he : ((⟪e k,p.R w (e k)⟫_ℂ).re:ℂ) = ⟪e k,p.R w (e k)⟫_ℂ := by
    apply Complex.conj_eq_iff_re.mp
    rw [inner_conj_symm,p.heat.sym_screen y.s y.b p.R p.inverse]
  have hc : (cutoffGreenSymbol (time y.s) (p.heat.ω k):ℂ) *
      (Reference.coefficient y.S p.G k:ℂ) = 1 := by
    rw [← Complex.ofReal_mul,show cutoffGreenSymbol (time y.s) (p.heat.ω k) *
      Reference.coefficient y.S p.G k = 1 from
        cutoffGreenSymbol_mul_regularized y.positive (p.heat.pos k),Complex.ofReal_one]
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,shortGreen_mode,inner_smul_right,
    hh,mul_one,Reference.measureAt,LinearFlow.Meter.diagonal,LinearFlow.Meter.entry,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,he]
  linear_combination -(Reference.coefficient y.S p.G k:ℂ)*hc

end Comparison
end Critical.Shield.Reset
