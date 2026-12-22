import Critical.TransitPointReplay
import Critical.TangentFlowWarmSandwich
import Critical.ScreenTail

/-! Exact restart at the frequency-dependent earlier radius.
The inserted perturbation acts on the earlier full solution. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open RealAxis.HeatSymbol
open Tangent Tangent.Cubic.Warm Tangent.Even
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnIdentityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a b : Contact Z δ) (z : Z)
local notation "I" => Grid 4
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

def planeColumnResidual (k : I) := a.G z (e k) - (shortAt a k:ℂ) • e k

theorem error_as_field (k : I) :
    planeColumnResidual a z k = (shortAt a k:ℂ) • (a.a.shortGreen a.s (a.field z (e k))) := by
  rw [planeColumnResidual,green_plane]
  change ((shortAt a k:ℂ) • (e k + _)) - _ = _
  rw [smul_add,add_sub_cancel_left]
  rfl

theorem error_as_jet (k : I) :
    ordinaryColumn a z k = (((a.base^2)⁻¹:ℝ):ℂ) • planeColumnResidual a z k := by
  rw [ordinaryColumn,planeColumnResidual,ContinuousLinearMap.sub_apply,a.a.shortGreen_mode]
  rfl

private theorem restart_ratio (he : a.a = b.a) (k : I) :
    (1:ℂ) - (shortAt b k:ℂ) *
      (↑(correctionSymbol b.S (b.a.ω k)):ℂ) +
      (shortAt b k:ℂ) * (↑(correctionSymbol a.S (a.a.ω k)):ℂ) =
    ((shortAt b k / shortAt a k : ℝ):ℂ) := by
  have ha : shortAt a k * (a.a.ω k + correctionSymbol a.S (a.a.ω k)) = 1 :=
    cutoffGreenSymbol_mul_regularized a.positive (a.a.pos k)
  have hb : shortAt b k * (b.a.ω k + correctionSymbol b.S (b.a.ω k)) = 1 :=
    cutoffGreenSymbol_mul_regularized b.positive (b.a.pos k)
  norm_cast
  have hr : (shortAt a k)⁻¹ = a.a.ω k + correctionSymbol a.S (a.a.ω k) :=
    inv_eq_of_mul_eq_one_right ha
  rw [div_eq_mul_inv,hr,he]
  linarith only [hb]

theorem column_restart (he : a.b.ref.D = b.b.ref.D) (ha : a.a = b.a) (k : I) :
    planeColumnResidual a z k = ((shortAt a k / shortAt b k : ℝ):ℂ) •
      (planeColumnResidual b z k + a.G z
        (b.a.L b.s (planeColumnResidual b z k) - a.a.L a.s (planeColumnResidual b z k) -
          (a.b.V z-b.b.V z) (b.G z (e k)))) := by
  have hv : a.G z (returned b a z (e k)) = b.G z (e k) :=
    congrArg Subtype.val (returned_lift b a z he.symm (e k))
  have hr := restart_ratio a b ha k
  have ht : ((shortAt b k / shortAt a k : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (short_pos b k) (short_pos a k)).ne'
  apply smul_right_injective H ht
  dsimp only
  rw [smul_smul,← Complex.ofReal_mul,div_mul_div_cancel₀ (short_pos a k).ne',
    div_self (short_pos b k).ne',Complex.ofReal_one,one_smul]
  have hu : ((shortAt b k / shortAt a k : ℝ):ℂ) * (shortAt a k : ℂ) =
      (shortAt b k:ℂ) := by rw [← Complex.ofReal_mul,div_mul_cancel₀ _ (short_pos a k).ne']
  have hb (p : Contact Z δ) :
      p.a.L p.s (e k) = (correctionSymbol p.S (p.a.ω k):ℂ) • (e k) :=
    by rw [← torusOperatorFourierBasis_apply,p.a.L_mode]; rfl
  rw [planeColumnResidual,planeColumnResidual,smul_sub,smul_smul,hu,← hr]
  simp only [returned,increment,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    map_sub,map_add] at hv
  simp only [ContinuousLinearMap.sub_apply,map_sub,map_smul,hb,add_smul,sub_smul,one_smul,mul_smul]
  nth_rw 1 [← hv]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot
