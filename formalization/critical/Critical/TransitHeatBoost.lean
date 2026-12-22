import Critical.TransitEndFace
import Critical.TransitHeatPair

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatBoostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset



variable {t : ℝ}

theorem double_pos (ht : 0 < t) : 0 < t/8 := by positivity

private theorem gain (a : RealAxis.HeatSymbol) (ht : 0 < t) (k : Grid 4) :
    ‖((Real.exp (t/8*frequency k)*correctionSymbol t (a.ω k) : ℝ) : ℂ)‖ ≤ 2/t := by
  let x := a.ω k
  have hx : 0 < x := a.pos k
  have hf : 1+frequency k ≤ 2*x := a.lower k
  have he : Real.exp (t/8*frequency k) ≤ Real.exp (t*x/2) := by
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hf ht.le,mul_pos ht hx,ht]
  have hc := correctionSymbol_pos ht hx
  rw [Complex.norm_real,Real.norm_of_nonneg (mul_pos (Real.exp_pos _) hc).le]
  refine (mul_le_mul_of_nonneg_right he hc.le).trans ?_
  have h₁ : correctionSymbol t x * (Real.exp (t*x)-1) = x :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hx))).ne'
  have h₂ := (le_div_iff₀ ht).mp (show correctionSymbol t x ≤ 1/t from
    (correctionSymbol_le_inv_time ht hx).trans_eq (one_div _).symm)
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*x/2))
  rw [mul_right_comm _ t,mul_right_comm (Real.exp _) (correctionSymbol _ _),
    ← Real.exp_add,add_halves]
  linarith only [Real.add_one_le_exp (t*x/2),h₂,congrArg (t*·) h₁]

def boost (a : RealAxis.HeatSymbol) (ht : 0 < t) : UnitTorusOperator :=
  torusFourierMultiplier _ (div_nonneg (by norm_num) ht.le) (gain a ht)

theorem boost_norm (a : RealAxis.HeatSymbol) (ht : 0 < t) : ‖boost a ht‖ ≤ 2/t :=
  torusFourierMultiplier_norm_le _ _ _

theorem heat_boost (a : RealAxis.HeatSymbol) (ht : 0 < t) (f : UnitTorusL2) :
    torusFourierHeat _ (double_pos ht).le (boost a ht f) = Screen.corr a t f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,boost,torusFourierMultiplier_repr,Screen.corr_repr a ht,
    ← mul_assoc,Complex.ofReal_mul,← mul_assoc,torusHeatSymbol,
    Complex.ofReal_exp]
  change Complex.exp (-((↑(t/8*frequency k) : ℂ))) *
    Complex.exp (↑(t/8*frequency k) : ℂ) * _ * _ = _
  rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]


variable {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a b : Contact Y δ) (z : Y)
variable {τ M E F C : ℝ} {hτ : 0 < τ}

theorem earlier (hτ : 0 < τ) (hs : τ ≤ a.S/8) {f : UnitTorusL2}
    (hf : ‖f‖ ≤ F) : Prefilter hτ (2/a.S*F) 0 (a.a.L a.s f) := by
  have hu := heat_prefilter hτ (double_pos a.positive) hs (boost a.a a.positive f)
  rw [heat_boost,a.corr_eq] at hu
  exact hu.mono (((boost a.a a.positive).le_opNorm _).trans (mul_le_mul
    (boost_norm _ _) hf (norm_nonneg _) (div_nonneg (by norm_num) a.positive.le))) le_rfl



/-- Transport a test with an exact heat preimage across a partial insertion.
Only the applied increment must admit a preimage up to a small tail. -/
theorem move_prefilter (ha : τ ≤ a.S/8) (hb : τ ≤ b.S/8)
    {f : UnitTorusL2} (hf : Prefilter hτ C 0 f)
    (hu : Prefilter hτ M E ((a.b.V z - b.b.V z) (a.G z f))) :
    Prefilter hτ (C+(M+(2/a.S+2/b.S)*columnSize a C)) E (returned a b z f) ∧
      ‖a.G z f‖ ≤ columnSize a C := by
  have hc : ‖f‖ ≤ C := by
    obtain ⟨g,hg,hg'⟩ := hf
    rw [sub_eq_zero.mp (norm_le_zero_iff.mp hg')]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))).trans hg
  have hg : ‖a.G z f‖ ≤ columnSize a C :=
    ((a.G z).le_opNorm _).trans (mul_le_mul (show ‖a.G z‖ ≤ a.S/δ from
      (a.solve z).choose_spec.2) hc (norm_nonneg _) (div_nonneg a.positive.le a.pos.le))
  refine ⟨?_,hg⟩
  rw [returned,increment,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply (a.a.L _)]
  exact (hf.sub (hu.add ((earlier a hτ ha hg).sub
    (earlier b hτ hb hg)))).mono (by exact le_of_eq (by ring))
      (by exact le_of_eq (by ring))


end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
