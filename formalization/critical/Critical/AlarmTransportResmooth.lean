import Critical.AlarmTransportKernel

/-! Exact re-smoothing on one relative coordinate. Both projected
marginals use two outer heat factors, so the additional heat time is
one quarter of the difference of the squared radii. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

def elapsed (x y : ℝ) := (radiusTime y-radiusTime x)/4

theorem elapsed_pos {x y : ℝ} (h : x < y) : 0 < elapsed x y :=
  div_pos (sub_pos.mpr (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr h) (Real.exp_pos _).le
    (by decide : (2:ℕ) ≠ 0))) (by norm_num)

def spread {x y : ℝ} (h : x < y) : UnitTorusOperator :=
  torusFourierHeat (elapsed x y) (elapsed_pos h).le

theorem spread_eq {x y : ℝ} (h : x < y) {f : ℝ → UnitTorusL2} (g : Grid 4 → ℂ)
    (hf : ∀ t k, coeff (f t) k = (fog t k:ℂ)*g k) : spread h (f x) = f y := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [← coeff_eq,← coeff_eq,spread,coeff_heat (elapsed_pos h),hf,hf,← mul_assoc,
    ← Complex.ofReal_mul,fog,fog,← Real.exp_add,elapsed]
  ring_nf

theorem diagonal_spread {x y : ℝ} (h : x < y) :
    spread h (diagonal x) = diagonal y := by
  refine spread_eq (f := diagonal) h (fun _ => 1) ?_
  intro t k
  rw [mul_one]
  exact coeff_diagonal _ _

theorem slot_spread {x y : ℝ} (h : x < y) (a : RealAxis.HeatSymbol) (t : ℝ) :
    spread h (slot a t x) = slot a t y := by
  have he : spread h (green a (radiusTime t) (diagonal x)) =
      green a (radiusTime t) (spread h (diagonal x)) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [spread,torusFourierHeat_repr,green_repr a (pos _),green_repr a (pos _),
      torusFourierHeat_repr,mul_left_comm]
  rw [slot,slot,map_add,map_smul,map_smul,he,diagonal_spread]

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {V : Z → UnitTorusOperator} (hm : Measurable (fun z => V z unitVector))
    {B : ℝ} (hu : ∀ z, ‖V z‖ ≤ B)
include hm hu

theorem two_spread {x y : ℝ} (h : x < y) (b : ℝ) :
    spread h (twoAt μ V b x) = twoAt μ V b y := by
  have he : spread h (covariant μ V x) = covariant μ V y := by
    refine spread_eq (f := covariant μ V) h (fun k => (second μ V k:ℂ)) ?_
    intro t k
    rw [covariant_coeff μ hm hu,Complex.ofReal_mul]
  rw [twoAt,twoAt,diagonalError,diagonalError,map_sub,map_smul,he,diagonal_spread]

theorem three_spread {x y : ℝ} (h : x < y) (a : RealAxis.HeatSymbol) (b t : ℝ) :
    spread h (threeAt μ V a b t x) = threeAt μ V a b t y := by
  have he : spread h (connectedThird μ V x) = connectedThird μ V y := by
    refine spread_eq (f := connectedThird μ V) h (fun k => (component μ V k:ℂ)) ?_
    intro t k
    rw [connected_coeff μ hm hu,Complex.ofReal_mul]
  rw [threeAt,threeAt,map_sub,map_smul,he,slot_spread]

theorem two_zero (hs : ∀ z, ⟪V z unitVector,unitVector⟫_ℂ = ⟪unitVector,V z unitVector⟫_ℂ)
    (y : ℝ) :
    coeff (twoAt μ V (ProbabilityTheory.variance (Kernel.constant V) μ) y) 0 = 0 := by
  have hh : Measurable (Kernel.constant V) :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp hm)
  have he : second μ V 0 = ProbabilityTheory.variance (Kernel.constant V) μ := by
    rw [variance_eq_integral hh.aemeasurable]
    apply integral_congr_ae
    filter_upwards with z
    have hc : ⟪unitVector,V z unitVector⟫_ℂ = (Kernel.constant V z:ℂ) := by
      have hw : conj ⟪unitVector,V z unitVector⟫_ℂ = ⟪unitVector,V z unitVector⟫_ℂ :=
        (inner_conj_symm _ _).trans (hs z)
      have hi := congrArg Complex.im hw
      rw [Complex.conj_im] at hi
      apply Complex.ext
      · rfl
      · rw [Complex.ofReal_im]
        linarith only [hi]
    rw [coeff,inner_sub_right,inner_smul_right,
      show torusOperatorMode 1 0 = unitVector from rfl,inner_self_eq_norm_sq_to_K,
      show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,
      RCLike.ofReal_one,one_pow,mul_one,hc,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hf : fog y 0 = 1 := by simp [fog,frequency,squareSum,periodicFrequency,gridPoint]
  have hd : coeff (diagonal y) 0 = (fog y 0:ℂ) := coeff_diagonal _ _
  rw [twoAt,diagonalError,coeff,inner_sub_right,inner_smul_right,← coeff,← coeff,
    hd,covariant_coeff μ hm hu,he,hf,one_mul,Complex.ofReal_one,mul_one,sub_self]

end Critical.Shield.Alarm.Mass
