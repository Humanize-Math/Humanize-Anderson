import Critical.ContactBridgeFree
import Critical.AlarmMassGreen

/-! The shorter outer heat can still be factored using ordinary
screening corrections. Write H(t) for the bridge at time t.
The new bridge is H(t/2) (1 - K(t/2) H(t)). -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Decay.MatrixLine
open Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

theorem quarter_correction {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    freeHeatSymbol (t/4) x / cutoffGreenSymbol t x =
      (freeHeatSymbol (t/2/2) x / cutoffGreenSymbol (t/2) x) *
        (1 - cutoffGreenSymbol (t/2) x * (freeHeatSymbol (t/2) x / cutoffGreenSymbol t x)) := by
  have he : freeHeatSymbol t x = freeHeatSymbol (t/2) x * freeHeatSymbol (t/2) x := by
    unfold freeHeatSymbol
    rw [← Real.exp_add]
    congr 1
    ring
  have hk : cutoffGreenSymbol t x = cutoffGreenSymbol (t/2) x *
      (1+freeHeatSymbol (t/2) x) := by
    unfold cutoffGreenSymbol
    rw [he]
    ring
  have ha := cutoffGreenSymbol_pos ht hx
  have hb := cutoffGreenSymbol_pos (half_pos ht) hx
  rw [show t/2/2 = t/4 by ring]
  field_simp
  rw [hk]
  ring

def diff (a : HeatSymbol) (t : ℝ) := Screen.corr a (t/2) - Screen.corr a t
def adjust (a : HeatSymbol) (t : ℝ) := 1 - green a (t/2) * diff a t

variable (a : HeatSymbol) {t : ℝ} (ht : 0 < t)

theorem diff_repr (ht : 0 < t) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (diff a t f) k =
      ((freeHeatSymbol (t/2) (a.ω k) / cutoffGreenSymbol t (a.ω k) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr f k := by
  rw [diff,ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
    Screen.corr_repr a (half_pos ht),Screen.corr_repr a ht,half_correction ht (a.pos k),
    Complex.ofReal_sub,sub_mul]

theorem adjust_repr (ht : 0 < t) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (adjust a t f) k =
      ((1-cutoffGreenSymbol (t/2) (a.ω k) *
        (freeHeatSymbol (t/2) (a.ω k) / cutoffGreenSymbol t (a.ω k)) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr f k := by
  rw [adjust,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
    green_repr a (half_pos ht),diff_repr a ht,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_mul,sub_mul,one_mul,mul_assoc]

theorem adjust_sym (ht : 0 < t) (u v : UnitTorusL2) :
    ⟪adjust a t u,v⟫_ℂ = ⟪u,adjust a t v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (adjust a t u) v,← e.inner_map_map u (adjust a t v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (adjust a t u) k,e v k⟫_ℂ = ⟪e u k,e (adjust a t v) k⟫_ℂ
  simp only [e,adjust_repr a ht,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)

def quarterOperator :=
  torusFourierHeat (L := 1) y.strip y.strip_pos.le * y.reserved (le_refl (1/4:ℝ))

theorem quarter_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (y.quarterOperator f) k =
      ((freeHeatSymbol (y.S/4) (y.a.ω k) / cutoffGreenSymbol y.S (y.a.ω k) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr f k := by
  rw [quarterOperator,ContinuousLinearMap.mul_apply,torusFourierHeat_repr,reserved,
    torusFourierMultiplier_repr,← mul_assoc,y.strip_symbol,← Complex.ofReal_mul,
    remainder,← mul_div_assoc,← Real.exp_add,freeHeatSymbol]
  rw [show -y.strip*frequency k+(y.strip*frequency k+1/4*y.S*y.a.ω k-y.S/2*y.a.ω k) =
    -(y.S/4)*y.a.ω k by ring]

theorem quarter_factor :
    y.quarterOperator = diff y.a (y.S/2) * adjust y.a y.S := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [y.quarter_repr,ContinuousLinearMap.mul_apply,diff_repr _ (half_pos y.positive),
    adjust_repr _ y.positive,← mul_assoc,← Complex.ofReal_mul,quarter_correction y.positive (y.a.pos k)]

end Critical.Trajectory.FirstContact.Contact
