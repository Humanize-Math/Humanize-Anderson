import Critical.AlarmColumnRead

/-! Initial near-diagonal bounds by the fourth moments of the
uncentered samples. They need no independence at small distances. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance columnSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance columnSeedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 690000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V U : Z → UnitTorusOperator}



variable {A M x : ℝ}

def charge (V : Z → UnitTorusOperator) (x A : ℝ) (p : UnitTorus) (z : Z) :=
  A * ‖rawSlot x p (V z)‖

theorem charge_int (h : Observable V) (x A : ℝ) (p : UnitTorus) :
    Integrable (fun z => charge V x A p z ^ 4) μ := by
  obtain ⟨B,hB⟩ := h.bound
  let f := physicalHeatVector (show 0 < radiusTime x/8 by have := pos x; positivity) p
  have hm := (((measurable_const (a := A)).mul (raw_meas h.meas x p).norm).pow_const 4)
  refine (integrable_const ((|A| *(‖f‖*(B*‖unitVector‖)))^4)).mono' hm.aestronglyMeasurable
    (.of_forall fun z => ?_)
  unfold charge
  rw [norm_pow,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) _
  exact (norm_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left (((V z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))) (norm_nonneg _))

structure StartFourth (μ : Measure Z) (V : Z → UnitTorusOperator) (x A M : ℝ) : Prop where
  regular : Observable V
  positive : 0 < A
  bound : 0 ≤ M
  center : ∀ p, (∫ z, evaluation μ V x z p ∂μ) = 0
  moment : ∀ p, (∫ z, charge V x A p z ^ 4 ∂μ) ≤ M

def nearSeed (M : ℝ) := (3+M)^3*(1+3*M)

theorem nearSeed_nonneg (hm : 0 ≤ M) : 0 ≤ nearSeed M := by
  unfold nearSeed
  positivity

namespace StartFourth
variable (h : StartFourth μ V x A M)
include h

theorem price (p : UnitTorus) (z : Z) :
    A*‖evaluation μ V x z p‖ ≤ 1+M+charge V x A p z := by
  let F z := rawSlot x p (V z)
  have he : A*‖∫ z, F z ∂μ‖ ≤ 1+M := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) h.positive.le).trans ?_
    have hi := charge_int (μ := μ) h.regular x A p
    have hu : Integrable (charge V x A p) μ := (raw_int h.regular x p).norm.const_mul A
    have hh : (∫ z, charge V x A p z ∂μ) ≤ ∫ z, 1 + charge V x A p z ^ 4 ∂μ := by
      refine integral_mono hu ((integrable_const _).add hi) ?_
      intro y
      let a := charge V x A p y
      rcases le_or_gt a 1 with hl|hl
      · exact hl.trans (le_add_of_nonneg_right (by positivity : 0 ≤ a^4))
      · exact (le_self_pow₀ hl.le (by decide : (4:ℕ) ≠ 0)).trans
          (le_add_of_nonneg_left zero_le_one)
    rw [integral_add (integrable_const _) hi,integral_const,measureReal_univ_eq_one,one_smul] at hh
    rw [← integral_const_mul]
    exact hh.trans (add_le_add le_rfl (h.moment p))
  rw [evaluation_raw h.regular x p (h.center p)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) h.positive.le).trans ?_
  rw [mul_add,add_comm]
  exact add_le_add he le_rfl

theorem joint (p q r : UnitTorus) (F : Z → ℂ) (k : ℕ)
    (hf : ∀ z, A^k * ‖F z‖ ≤
      (1+A*‖evaluation μ V x z p‖)*(1+A*‖evaluation μ V x z q‖)*(1+A*‖evaluation μ V x z r‖)) :
    A^k*‖∫ z, F z ∂μ‖ ≤ nearSeed M := by
  let f (z) := 1 + charge V x A p z^4 + charge V x A q z^4 + charge V x A r z^4
  have hi := charge_int (μ := μ) h.regular x A
  have hm := h.bound
  have ha := h.positive
  have hb : (∫ z, f z ∂μ) ≤ 1+3*M := by
    unfold f
    have i₁ : Integrable (fun z => 1 + charge V x A p z ^ 4) μ := (integrable_const _).add (hi p)
    have i₂ : Integrable (fun z => 1 + charge V x A p z ^ 4 + charge V x A q z ^ 4) μ := i₁.add (hi q)
    rw [integral_add i₂ (hi r),integral_add i₁ (hi q),
      integral_add (integrable_const _) (hi p),integral_const,measureReal_univ_eq_one,one_smul]
    linarith only [h.moment p,h.moment q,h.moment r]
  let g (z) := (3+M)^3*f z/A^k
  have hg : Integrable g μ := (((((integrable_const _).add (hi p)).add (hi q)).add (hi r)).const_mul _).div_const _
  have he : ‖∫ z, F z ∂μ‖ ≤ ∫ z, g z ∂μ := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards with z
    let a := charge V x A p z
    let b := charge V x A q z
    let c := charge V x A r z
    let d := max (max 1 a) (max b c)
    have hd : 1 ≤ d := (le_max_left _ _).trans (le_max_left _ _)
    have hd' := zero_le_one.trans hd
    have h₄ : d^4 ≤ f z := by
      change d^4 ≤ 1+a^4+b^4+c^4
      unfold d
      rcases le_total (max b c) (max 1 a) with h₀|h₀
      · rw [max_eq_left h₀]
        rcases le_total a 1 with h₁|h₁
        · rw [max_eq_left h₁,one_pow]
          linarith only [show 0 ≤ a^4 by positivity,show 0 ≤ b^4 by positivity,show 0 ≤ c^4 by positivity]
        · rw [max_eq_right h₁]
          linarith only [show 0 ≤ b^4 by positivity,show 0 ≤ c^4 by positivity]
      · rw [max_eq_right h₀]
        rcases le_total b c with h₁|h₁
        · rw [max_eq_right h₁]
          linarith only [show 0 ≤ a^4 by positivity,show 0 ≤ b^4 by positivity]
        · rw [max_eq_left h₁]
          linarith only [show 0 ≤ a^4 by positivity,show 0 ≤ c^4 by positivity]
    have hl (u) (hu : charge V x A u z ≤ d) :
        1 + A*‖evaluation μ V x z u‖ ≤ (3+M)*d := by
      linarith only [h.price u z,hu,hd,mul_le_mul_of_nonneg_left hd hm]
    unfold g
    apply (le_div_iff₀' (by positivity : 0 < A^k)).mpr
    refine (hf z).trans ((mul_le_mul (mul_le_mul
      (hl p ((le_max_right _ _).trans (le_max_left _ _)))
      (hl q ((le_max_left _ _).trans (le_max_right _ _))) (by positivity) (by positivity))
      (hl r ((le_max_right _ _).trans (le_max_right _ _))) (by positivity) (by positivity)).trans ?_)
    rw [← sq,← pow_succ,mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hd (by decide : (3:ℕ) ≤ 4)).trans h₄)
      (by positivity)
  unfold g at he
  rw [integral_div,integral_const_mul] at he
  exact ((le_div_iff₀' (by positivity : 0 < A^k)).mp he).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem pair (p q : UnitTorus) :
    A^2*‖pairValue μ (evaluation μ V x) p q‖ ≤ nearSeed M := by
  have ha := h.positive
  refine h.joint p q p _ _ fun z => ?_
  dsimp only
  rw [norm_mul,Complex.norm_conj]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity)))
  exact (show A^2*(‖evaluation μ V x z p‖*‖evaluation μ V x z q‖) =
    (A*‖evaluation μ V x z p‖)*(A*‖evaluation μ V x z q‖) by ring).le.trans
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
      (by positivity) (by positivity))

theorem cubic (p q r : UnitTorus) :
    A^3*‖tripleValue μ (evaluation μ V x) p q r‖ ≤ nearSeed M := by
  have ha := h.positive
  refine h.joint p q r _ _ fun z => ?_
  dsimp only
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul
    (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
    (by positivity) (by positivity)) (le_add_of_nonneg_left zero_le_one)
    (by positivity) (by positivity))
  ring

end StartFourth
end Critical.Shield.Alarm.Mass
