import Critical.ShortLiftSource

/-! Self-adjointness reverses the sign of the exponential weight.
The resulting growing weight controls the weighted norm in Section 13. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Trajectory.FirstContact Decay RealAxis.HeatSymbol
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

variable {δ κ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem grow {y : Contact Ω δ} {ω : Ω} (h : y.WeightedGreen w κ ω)
    (x : UnitTorus) (u : UnitTorusL2) :
    ‖Decay.weight (-radial x w κ) (y.G ω u)‖ ≤
      (2/δ*w^2) * ‖Decay.weight (-radial x w κ) u‖ := by
  let l := radial x w κ
  let v := Decay.weight (-l) (y.G ω u)
  have he : Decay.weight l (Decay.weight (-l) v) = v := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight l)
      (Decay.weight (-l) v),torusMultiplication_coe (unitTorusExponentialWeight (-l)) v]
        with z hz ht
    rw [Decay.weight,hz,Decay.weight,ht,← mul_assoc]
    change (Real.exp (l z):ℂ) * (Real.exp (-(l z)):ℂ) * v z = v z
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  have hg : ‖Decay.weight l (y.G ω (Decay.weight (-l) v))‖ ≤ 2/δ*w^2*‖v‖ :=
    (h x _).trans_eq (congrArg (fun u' => 2/δ*w^2*‖u'‖) he)
  have hd := y.pos
  rcases (norm_nonneg v).eq_or_lt with hz|hz
  · rw [← show ‖Decay.weight (-radial x w κ) (y.G ω u)‖ = ‖v‖ from rfl] at hz
    rw [← hz]; positivity
  apply le_of_mul_le_mul_right _ hz
  calc
    ‖v‖ * ‖v‖ = (⟪v,v⟫_ℂ).re := by rw [← sq]; exact norm_sq_eq_re_inner (𝕜 := ℂ) v
    _ = (⟪u,y.G ω (Decay.weight (-l) v)⟫_ℂ).re := by
      exact congrArg Complex.re ((weight_sym (ψ := -l) (y.G ω u) v).symm.trans
        (y.a.sym_screen y.s y.b y.G y.inverse ω u _))
    _ ≤ _ := (Complex.re_le_norm _).trans ((Contact.inner_weight l u _).trans
      ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans_eq (by ring)))

open OffBall.Source
include hw in
theorem grow_size (hu : w ≤ 1) (hk : 0 < κ) (f : UnitTorusL2) :
    WeightedSize w (2*κ/3/2) f ≤
      factor (2*κ/3) * ‖Decay.weight (-radial 0 w κ) f‖ := by
  let d := 2*κ/3
  let l := -radial 0 w κ
  let v := Decay.weight l f
  have hd : 0 < d := by unfold d; positivity
  have hf := factor_nonneg d
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hf (norm_nonneg v),?_⟩
  rw [mul_pow,← complexL2_integral_norm_sq,← integral_const_mul]
  refine integral_mono_ae ((priced_mem hw (d/2) f).integrable_norm_pow (p := 2) (by decide))
    (((Lp.memLp v).integrable_norm_pow (p := 2) (by decide)).const_mul _) ?_
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight l) f] with x hx
  have hl : -l x ≤ -d*(dist x 0/w) := by
    change - (- (- screeningDistanceWeight 0 w κ x)) ≤ _
    rw [neg_neg]
    refine (neg_le_neg (screeningDistanceWeight_bounds 0 x hw hu hk.le).1).trans_eq ?_
    unfold d
    ring
  have hh : Real.exp (-l x) ≤ factor d * envelope w (d/2) x :=
    (Real.exp_le_exp.mpr hl).trans ((weight_bound hw hd x).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (envelope_pos hw _ _).le
        (weight_small hw x)) hf))
  have hi : (envelope w (d/2) x)⁻¹ ≤ factor d*Real.exp (l x) := by
    rw [Real.exp_neg] at hh
    rw [inv_le_iff_one_le_mul₀ (envelope_pos hw _ _)]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at hh
    exact hh.trans_eq (by ring)
  change ‖priced w (d/2) f x‖^2 ≤ factor d^2 * ‖Decay.weight l f x‖^2
  rw [← mul_pow,Decay.weight,hx,norm_mul,priced,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (envelope_pos hw _ _).le) (norm_nonneg _))]
  change _ ≤ (factor d * (‖(Real.exp (l x):ℂ)‖ * ‖f x‖))^2
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (envelope_pos hw _ _).le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) _

end Probe
end Critical.ShortTest.ShortAt
