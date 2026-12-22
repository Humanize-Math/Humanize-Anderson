import Critical.TangentThermalGauge
import Critical.AnnulusPointPrice

/-! The two actual readout slots have time t/16 each. Split them in
half before estimating the mean multiplier or its transported difference. -/
noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance tangentThermalSymbolFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}

theorem dressed_thermal (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1)
    (hf : Fourth.Thermal.Estimate t f R) (k : I) :
    Fourth.Thermal.damp t k * |dressed G t f k| ≤ 32/t*(|t*f 0| + ‖project f‖ + Fourth.Thermal.limit t t f) := by
  have hw := window_bound hG ht hu k
  let Z := ‖project f‖
  let W := window G t k
  let m := 1+frequency k
  let E := Fourth.Thermal.limit t t f
  have hE : 0 ≤ E := div_nonneg hf.sharp.pos ht.le
  have hZ : 0 ≤ Z := norm_nonneg _
  have hm : 0 ≤ m := add_nonneg zero_le_one (squareSum_nonneg _)
  have hW : 0 ≤ W := hw.1
  have he : Fourth.Thermal.damp t k * |f k| ≤ |f 0| + 4*Z*m + t*E*m^2 := by
    have hu := hf.read ht k
    rw [Fourth.remainder] at hu
    have hb : |f k| ≤ |f 0| + 4*Z*m + |f k - f 0 - bowl (tensor (project f)) k| := by
      exact (le_of_eq (congrArg abs (by ring :
        f k = f 0 + bowl (tensor (project f)) k + (f k-f 0-bowl (tensor (project f)) k)))).trans
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add le_rfl (bowl_bound _ _))) le_rfl))
    refine (mul_le_mul_of_nonneg_left hb (Fourth.Thermal.pos t k).le).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (by positivity) (Fourth.Thermal.le_one ht.le k)) hu
  have hw₁ : W^2 ≤ 4 := (pow_le_pow_left₀ hW hw.2.1 2).trans_eq (by norm_num)
  have hw₂ : W*(t*W*m) ≤ 8 :=
    (mul_le_mul hw.2.1 hw.2.2 (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hw₃ : (t*W*m)^2 ≤ 16 :=
    (pow_le_pow_left₀ (by positivity) hw.2.2 2).trans_eq (by norm_num)
  rw [dressed,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,abs_mul,abs_of_pos ht]
  change W^2 * _ * t ≤ 32 * (t * |f 0| + Z + E)
  linarith only [mul_le_mul_of_nonneg_right hw₁ (mul_nonneg ht.le (abs_nonneg (f 0))),
    mul_le_mul_of_nonneg_right hw₂ hZ,mul_le_mul_of_nonneg_right hw₃ hE,
    mul_nonneg ht.le (abs_nonneg (f 0)),hE]




variable {T : UnitTorusOperator}

private theorem split_heat (ht : 0 < t) (u : UnitTorus) :
    torusFourierHeat ((t/2)/16) (by positivity)
      (physicalHeatVector (by positivity : 0 < (t/2)/16) u) =
      physicalHeatVector (by positivity : 0 < t/16) u := by
  convert physicalHeatVector_add (by positivity : 0 < (t/2)/16)
    (by positivity : 0 < (t/2)/16) u using 1
  ring

private theorem split_symbol (t : ℝ) (k : I) :
    torusHeatSymbol 1 ((t/2)/16) k * torusHeatSymbol 1 ((t/2)/16) k =
      (Fourth.Thermal.damp t k : ℂ) := by
  have he : torusHeatSymbol 1 ((t/2)/16) k =
      (Real.exp (-((t/2)/16)*frequency k):ℂ) := by
    rw [torusHeatSymbol,neg_mul,Complex.ofReal_exp,Complex.ofReal_neg]
    rfl
  rw [he,← Complex.ofReal_mul,← Real.exp_add,Fourth.Thermal.damp]
  congr 2
  ring

theorem report_thermal (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1)
    (hf : Fourth.Thermal.Estimate t f R)
    (h : ∀ (u : UnitTorusL2) (k : I),
      (torusOperatorFourierBasis 1).repr (T u) k =
        (dressed G t f k:ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (x : UnitTorus × UnitTorus) :
    ‖report ht T x‖ ≤ charge*(|t*f 0|+‖project f‖+Fourth.Thermal.limit t t f) := by
  let c (k : I) := (↑(Fourth.Thermal.damp t k * dressed G t f k):ℂ)
  let A := |t*f 0|+‖project f‖+Fourth.Thermal.limit t t f
  have hc : 0 ≤ 32/t*A := mul_nonneg (by positivity)
    (add_nonneg (by positivity) (Fourth.Thermal.limit_nonnegative _ ht.le _))
  have hs (k : I) : ‖c k‖ ≤ 32/t*A := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Fourth.Thermal.pos t k)]
    exact dressed_thermal hG ht hu hf k
  let Q : UnitTorusOperator := torusFourierHeat ((t/2)/16) (by positivity)
  have he : Q * (T * Q) = torusFourierMultiplier c hc hs := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold Q
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,torusFourierHeat_repr,
      h,torusFourierHeat_repr,torusFourierMultiplier_repr]
    unfold c
    rw [Complex.ofReal_mul,← split_symbol]
    ring
  have hm : report ht T x = (8:ℂ) * report (half_pos ht) (Q * (T * Q)) x := by
    unfold report physicalHeatSmoothedKernel Q
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← torusFourierHeat_inner_symmetric,
      split_heat ht x.1,split_heat ht x.2]
    push_cast
    ring
  obtain ⟨hb,hh⟩ := report_bound.choose_spec
  rw [hm,norm_mul,he,show ‖(8:ℂ)‖ = 8 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((hh (half_pos ht) (by linarith only [hu]) _ x).trans
    (mul_le_mul_of_nonneg_left (torusFourierMultiplier_norm_le c hc hs)
      (mul_nonneg hb (half_pos ht).le))) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  unfold charge A
  field_simp
  ring

theorem projected_thermal (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1)
    {u : ℝ} (h₁ : 0 ≤ u) (h₂ : u ≤ t)
    (he : f = released G t T) (x : UnitTorus × UnitTorus) :
    ‖report ht (projected T) x‖ ≤ charge*
      (|t*f 0|+‖project f‖+Fourth.Thermal.limit u t f) := by
  subst f
  have hp := Fourth.Thermal.Estimate.heat (released_estimate hG ht hu T) h₁
  refine (report_thermal hG ht hu (hp.later h₂) ?_ x).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
      (hp.sharp.later h₂).upper ht.le)) charge_nn)
  intro v k
  rw [projected,torusFourierMultiplier_repr,cancel hG ht]

end Critical.Tangent.Reading

