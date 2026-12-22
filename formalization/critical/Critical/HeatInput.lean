import Critical.HeatForms
import Critical.ShortActual

/-! A spatial L¹ input at a shorter heat time controls both slots.
An arbitrary weighted L² estimate suffices. The two weight factors
are measured in the original coordinates and account for w². -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

namespace HeatVectors

private theorem price_pos (w : ℝ) (z : Record.Box) (k : Grid 4) :
    0 < price w z k := Real.exp_pos _

def quarter (w : ℝ) (z : Record.Box) : UnitTorusOperator :=
  torusFourierMultiplier (fun k => ((price w z k)⁻¹ : ℝ)) zero_le_one (by
    intro k
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (price_pos _ _ _).le)]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr (div_nonneg
      (mul_nonneg (sq_nonneg _) ((a z).pos k).le) (by norm_num))))

theorem coeff_L1 (u : UnitTorusL2) (k : Grid 4) :
    ‖(torusOperatorFourierBasis 1).repr u k‖ ≤ ∫ x, ‖u x‖ ∂(volume : Measure UnitTorus) := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [torusOperatorMode_coe (L := 1) k] with x hx
  rw [hx,RCLike.inner_apply,norm_mul]
  simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]

theorem input_of_L1 {w B : ℝ} {z : Record.Box} {u : UnitTorusL2}
    (h : (∫ x, ‖quarter w z u x‖ ∂(volume : Measure UnitTorus)) ≤ w^2*B) :
    Input w z u B := by
  intro k
  have he := (coeff_L1 (quarter w z u) k).trans h
  have hp := price_pos w z k
  rw [quarter,torusFourierMultiplier_repr,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp] at he
  exact he.trans_eq (by ring)

/-- The weight need not have a bounded inverse on the enlarged tori. -/
theorem weighted_L1 {w B : ℝ} {v : UnitTorusL2} {χ Z : UnitTorus → ℝ}
    (hχ : MemLp χ 2 (volume : Measure UnitTorus)) (hZ : MemLp Z 2 (volume : Measure UnitTorus))
    (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖v x‖ = ‖χ x‖*‖Z x‖)
    (h₁ : Real.sqrt (∫ x, ‖χ x‖^2) ≤ w^2) (h₂ : Real.sqrt (∫ x, ‖Z x‖^2) ≤ B) :
    (∫ x, ‖v x‖ ∂(volume : Measure UnitTorus)) ≤ w^2*B := by
  have hp : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have ht := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure UnitTorus))
    Real.HolderConjugate.two_two (f := χ) (g := Z) (hp.symm ▸ hχ) (hp.symm ▸ hZ)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at ht
  rw [integral_congr_ae hf]
  exact ht.trans (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (sq_nonneg _))

end HeatVectors

namespace ShortAt
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z

def Weighted (ω : Ω × ℝ) (F : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ Real.exp 1*HeatVectors.traceC*A ≤ F ∧ HeatVectors.traceC*A^2 ≤ F ∧
    (∫ x, ‖HeatVectors.quarter w z ((d₀).V ω (d₀).ψ) x‖ ∂(volume : Measure UnitTorus))
      ≤ w^2*(b.p.g*A)

variable {y hw h₁ z} {ω : Ω × ℝ} {F : ℝ}

theorem Weighted.bounds (h : y.Weighted hw h₁ z ω F) :
    |(d₀).X ω| ≤ b.p.g*F ∧ |(d₀).Q ω| ≤ b.p.g^2*F := by
  obtain ⟨A,hA,hX,hQ,hm⟩ := h
  have hv := HeatVectors.input_of_L1 hm
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le b.param.hn) (1/50:ℝ)
  constructor
  · exact (hv.first hw h₁ (mul_nonneg b.p.g_positive.le hA)).trans ((le_of_eq
      (by ring : _ = b.p.g * (Real.exp 1 * HeatVectors.traceC * A))).trans
      (mul_le_mul_of_nonneg_left hX b.p.g_positive.le))
  · exact (hv.quadratic hw hp).trans ((le_of_eq
      (by ring : _ = b.p.g^2 * (HeatVectors.traceC * A^2))).trans
      (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)))

end ShortAt
end Critical.ShortTest
