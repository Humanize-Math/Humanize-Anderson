import Critical.TangentThermalPreopening
import Critical.TangentThermalFront

/-! A freely chosen heat ratio in the manuscript range. No default
instance is installed, so a theorem cannot pick a different ratio on
one of its two legs. -/
noncomputable section
namespace Critical
class HeatRatio where
  σ : ℝ
  pos : 0 < σ
  small : σ ≤ 1/32

variable [HeatRatio]
abbrev heatRatio : ℝ := HeatRatio.σ
theorem heatRatio_pos : 0 < heatRatio := HeatRatio.pos
theorem heatRatio_le : heatRatio ≤ 1/32 := HeatRatio.small

namespace Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance heatRatioFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => PAM4D.Grid 4
local notation "Op" => UnitTorusOperator
variable {s : ℝ}

def ratioLeg (s : ℝ) (k : I) := Real.exp (-(s*heatRatio)*frequency k)
theorem ratioLeg_symbol (s : ℝ) (k : I) :
    torusHeatSymbol 1 (s*heatRatio) k = (ratioLeg s k:ℂ) := by
  rw [torusHeatSymbol,ratioLeg,neg_mul,Complex.ofReal_exp,Complex.ofReal_neg]
  rfl

def ratioFactor (a : RealAxis.HeatSymbol) (s : ℝ) (k : I) :=
  s / cutoffGreenSymbol s (a.ω k) * ratioLeg (s/2) k

theorem ratioFactor_bound (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) (k : I) :
    ‖(ratioFactor a s k:ℂ)‖ ≤ (4/heatRatio) := by
  have hp := a.pos k
  have hK := cutoffGreenSymbol_pos hs hp
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : s/cutoffGreenSymbol s (a.ω k) ≤ 2*(1+s*frequency k) := by
    have hr : 1/cutoffGreenSymbol s (a.ω k) = a.ω k + correctionSymbol s (a.ω k) := by
      rw [div_eq_iff hK.ne',mul_comm,cutoffGreenSymbol_mul_regularized hs hp]
    rw [div_eq_mul_inv,← one_div (cutoffGreenSymbol _ _),hr]
    refine (mul_le_mul_of_nonneg_left (add_le_add (a.upper k)
      (correctionSymbol_le_inv_time hs hp)) hs.le).trans ?_
    rw [mul_add,mul_inv_cancel₀ hs.ne']
    linarith only [hu]
  rw [Complex.norm_real,ratioFactor,ratioLeg,Real.norm_of_nonneg (by positivity)]
  have hσ := heatRatio_pos
  have he : 2*(1+s*frequency k) ≤ (4/heatRatio)*Real.exp (s/2*heatRatio*frequency k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (s/2*heatRatio*frequency k)) (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
    linarith only [heatRatio_le]
  refine (mul_le_mul_of_nonneg_right (hx.trans he) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]

def ratioHat (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) : Op :=
  torusFourierMultiplier _ (by have := heatRatio_pos; positivity : (0:ℝ) ≤ (4/heatRatio)) (ratioFactor_bound a hs hu)

theorem ratioHat_norm (a : RealAxis.HeatSymbol) (hs : 0 < s) (hu : s ≤ 1) :
    ‖ratioHat a hs hu‖ ≤ (4/heatRatio) := torusFourierMultiplier_norm_le _ _ _

end Tangent.Cubic.Warm

namespace Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalRatioFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (hu : a.S ≤ 1)

variable (E : Set Z) (M U : Z → Op) (v : State) (c : ℝ)

open Critical.Shield.Alarm

def ratioSource (x : UnitTorus) : H :=
  a.a.screened a.s a.a.D (physicalHeatDomain
    (show 0 < a.S*heatRatio by have ha := a.positive; have hh := heatRatio_pos; positivity) x)

theorem ratioSource_eq {hQ : matrixCube Q (1/8)} (he : a.a = matrixHeat Q hQ)
    (hs : a.S = r^2) {ht : 0 < t} (ht' : t = a.S*heatRatio) (x : UnitTorus) :
    ratioSource a x = Critical.Shield.Alarm.principal (matrixHeat Q hQ) (matrixKinetic Q hQ)
      r ht x := by
  subst t
  have hc : Screen.corr a.a a.S = a.a.L a.s := by
    rw [Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius a.a (Real.exp_pos _),Real.log_exp,neg_neg]
  rw [ratioSource,RealAxis.HeatSymbol.screened_apply,Critical.Shield.Alarm.principal,
    Critical.Shield.Alarm.diagonal,matrixKinetic_eq_heat,← he,← hs,hc]

theorem ratioHat_green (f : H) :
    a.a.shortGreen a.s (ratioHat a.a a.positive hu f) =
      (a.S:ℂ) • torusFourierHeat (a.S/2*heatRatio)
        (by have ha := a.positive; have hh := heatRatio_pos; positivity) f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  rw [RealAxis.HeatSymbol.shortGreen,ratioHat,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    torusFourierHeat_repr,ratioLeg_symbol]
  change (cutoffGreenSymbol a.S (a.a.ω i):ℂ)*((Cubic.Warm.ratioFactor a.a a.S i:ℂ)*_) = _
  rw [Cubic.Warm.ratioFactor,Complex.ofReal_mul,Complex.ofReal_div,← mul_assoc,← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (cutoffGreenSymbol_pos a.positive (a.a.pos i)).ne'),mul_assoc]

theorem ratioHat_green_point (x : UnitTorus) :
    a.a.shortGreen a.s (ratioHat a.a a.positive hu (physicalHeatVector
      (show 0 < a.S/2*heatRatio by have ha := a.positive; have hh := heatRatio_pos; positivity) x)) =
      (a.S:ℂ) • physicalHeatVector (show 0 < a.S*heatRatio by have ha := a.positive; have hh := heatRatio_pos; positivity) x := by
  have ht : 0 < a.S/2*heatRatio := by have ha := a.positive; have hh := heatRatio_pos; positivity
  rw [ratioHat_green,physicalHeatVector_add ht ht]
  congr 2
  ring

theorem ratioHat_source (x : UnitTorus) :
    ratioHat a.a a.positive hu (physicalHeatVector
      (show 0 < a.S/2*heatRatio by have ha := a.positive; have hh := heatRatio_pos; positivity) x) =
      (a.S:ℂ) • ratioSource a x := by
  have hi : Function.Injective (a.a.shortGreen a.s) := by
    intro f g h
    have hu : (⟨a.a.shortGreen a.s f,a.frozen_free.inDomain _⟩ : UnitTorusDomain) =
        ⟨a.a.shortGreen a.s g,a.frozen_free.inDomain _⟩ := Subtype.ext h
    exact (a.frozen_free.apply_inverse f).symm.trans
      ((congrArg (a.a.screened a.s a.a.D) hu).trans (a.frozen_free.apply_inverse g))
  apply hi
  rw [ratioHat_green_point,map_smul,ratioSource,a.frozen_free.inverse_apply]
  rfl
end Shield.Method.Vary.Gauge.Shot

namespace Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Tangent
open scoped FixedMass
local instance heatRatioRoomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ}

def ratioConst := 4/heatRatio*(2/heatRatio)*exists_physicalHeatVector_norm_le_inverse.choose
theorem ratio_const_nonneg : 0 ≤ ratioConst := by
  unfold ratioConst
  have := heatRatio_pos
  have := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  positivity

theorem ratio_source (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖Shot.ratioSource a x‖ ≤ ratioConst/a.S^2 := by
  let t := a.S/2*heatRatio
  have hσ := heatRatio_pos
  have hs := a.positive
  have hp : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; nlinarith only [hu,hs,hσ,heatRatio_le]
  let K := exists_physicalHeatVector_norm_le_inverse.choose
  have hh : ‖physicalHeatVector (L:=1) hp x‖ ≤ K*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 hp hr x
  have hy : a.S * ‖Shot.ratioSource a x‖ ≤ (4/heatRatio)*(K*t⁻¹) := by
    have hg := ((Cubic.Warm.ratioHat a.a a.positive hu).le_of_opNorm_le
      (Cubic.Warm.ratioHat_norm a.a a.positive hu) (physicalHeatVector hp x)).trans
        (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [Shot.ratioHat_source a hu x,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le] at hg
    exact hg
  refine le_of_mul_le_mul_left (hy.trans_eq ?_) hs
  unfold t K ratioConst
  field_simp
  ring

theorem ratio_particle_bound (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖((a.S^2:ℝ):ℂ) • Shot.ratioSource a x‖ ≤ ratioConst := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos a.positive)).mp (ratio_source a hu x)
end Shield.Method.Vary.Gauge.Room
end Critical

