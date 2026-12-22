import Critical.AlarmMassResponse
import Critical.AlarmMassFourth
import Critical.StayGreen

/-! Initial quadratic correction at a physical cutoff. A deterministic
cell estimate is followed by a fourth-moment estimate and the
dependence estimate for an alteration outside a ball. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {w δ κ M R : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus} {f : UnitTorusL2}

structure StartSite (p : Medium a d (w^2) δ) (κ : ℝ) : Prop where
  lower : 0 < w
  upper : w ≤ 1
  gap : 0 < δ
  slope : 0 < κ
  transfer : p.Transfer w κ
  multiplier : ∃ f : C(UnitTorus,ℂ), p.U = -torusMultiplication f
  size : w^2 * ‖p.U‖ ≤ 1/8

def term (b : Cover w) (i : Fin b.n) (p : Medium a d (w^2) δ) :=
  (⟪slice b i (p.U unitVector), p.step.R (p.U unitVector)⟫_ℂ).re/w^2

theorem term_sum (b : Cover w) (p : Medium a d (w^2) δ) (hw : 0 < w) :
    (⟪p.U unitVector,p.step.R (p.U unitVector)⟫_ℂ).re = w^2*∑ i, term b i p := by
  simp only [term,← Finset.sum_div,mul_div_cancel₀ _ (sq_pos_of_pos hw).ne',
    ← Complex.re_sum,← sum_inner,slice_sum]

theorem packing_nonneg (κ : ℝ) : 0 ≤ packing κ := tsum_nonneg fun _ => by unfold shell; positivity

theorem greenCost_nonneg (hd : 0 < δ) (κ C : ℝ) : 0 ≤ greenCost δ κ C :=
  mul_nonneg (green_nonneg hd _ _) (packing_nonneg _)

namespace StartSite
variable (h : StartSite p κ) (b : Cover w) (i : Fin b.n)
include h

theorem commute (u : UnitTorusL2) : slice b i (p.U u) = p.U (slice b i u) := by
  obtain ⟨f,hf⟩ := h.multiplier
  rw [hf]
  exact slice_mul b i f u

theorem amplitude : ‖slice b i (p.U unitVector)‖ ≤ 2 := by
  rw [h.commute]
  refine ((p.U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (slice_unit b i h.lower)
    (norm_nonneg _))).trans ?_
  linarith only [h.size]

theorem bound :
    |term b i p| ≤ localGreen δ κ 1 * ‖slice b i (p.U unitVector)‖ *
      ∑ j, Real.exp (-(2*κ/3)*(dist (b.center i) (b.center j)/w)) *
        ‖slice b j (p.U unitVector)‖ := by
  rw [term,abs_div,abs_of_pos (sq_pos_of_pos h.lower),div_le_iff₀ (sq_pos_of_pos h.lower),
    ← slice_inner b i]
  have hh := ball_sum h.lower h.upper h.gap h.slope h.transfer b (p.U unitVector) (b.center i) 1
  rw [one_mul] at hh
  exact ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((slice_ball b i _).trans hh) (norm_nonneg _)))).trans_eq (by ring)

theorem size_term : |term b i p| ≤ 4 * greenCost δ κ 1 := by
  have hh := ball_uniform h.lower h.upper h.gap h.slope h.transfer b zero_le_two
    (h.amplitude b) (b.center i) 1
  rw [one_mul] at hh
  rw [term,abs_div,abs_of_pos (sq_pos_of_pos h.lower),div_le_iff₀ (sq_pos_of_pos h.lower),
    ← slice_inner b i]
  exact ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (h.amplitude b i) ((slice_ball b i _).trans hh) (norm_nonneg _)
      zero_le_two))).trans_eq (by ring)

theorem distorted :
    ‖slice b i (p.state unitVector)‖ ≤ w^2*(16+2*greenCost δ κ 1) := by
  rw [Medium.state,slice_sub]
  have hh := ball_uniform h.lower h.upper h.gap h.slope h.transfer b zero_le_two
    (h.amplitude b) (b.center i) 1
  rw [one_mul] at hh
  exact ((norm_sub_le _ _).trans (add_le_add (slice_unit b i h.lower)
    ((slice_ball b i _).trans hh))).trans_eq (by ring)

theorem acted (h' : StartSite q κ) :
    ‖slice b i (p.U (q.state unitVector))‖ ≤ (16+2*greenCost δ κ 1)/8 := by
  rw [h.commute]
  refine ((p.U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h'.distorted b i)
    (norm_nonneg _))).trans ?_
  rw [← mul_assoc,mul_comm _ (w^2)]
  have he := greenCost_nonneg h.gap κ 1
  exact (mul_le_mul_of_nonneg_right h.size (by positivity)).trans_eq (by ring)

theorem local_term (h' : StartSite q κ) (hr : w ≤ R)
    (ha : ∀ v, Inside v (b.center i) R → p.U v = q.U v) :
    |term b i p - term b i q| ≤
      (2*remote δ κ 1*((16+2*greenCost δ κ 1)/4))*Real.exp (-(κ/3)*(R/w)) := by
  have he : slice b i (p.U unitVector) = slice b i (q.U unitVector) := by
    rw [h.commute,h'.commute,ha _ ((slice_inside b i _).mono hr)]
  have hg := greenCost_nonneg h.gap κ 1
  have hh (j) : ‖slice b j ((p.U-q.U) (p.state unitVector))‖ ≤
      (16+2*greenCost δ κ 1)/4 := by
    rw [ContinuousLinearMap.sub_apply,slice_sub]
    exact ((norm_sub_le _ _).trans (add_le_add (h.acted b j h)
      (h'.acted b j h))).trans_eq (by ring)
  have hc := state_close h.lower h.upper h.gap h.slope h'.transfer b
    (by positivity : 0 ≤ (16+2*greenCost δ κ 1)/4) (Stay.wave 0) hh ha 1
  rw [one_mul] at hc
  change ballNorm _ _ (q.state unitVector - p.state unitVector) ≤ _ at hc
  rw [term,term,← he,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos h.lower),
    div_le_iff₀ (sq_pos_of_pos h.lower),← Complex.sub_re,← inner_sub_right,
    show p.step.R (p.U unitVector) - q.step.R (q.U unitVector) =
      q.state unitVector - p.state unitVector by unfold Medium.state; abel,
    ← slice_inner b i]
  exact ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (h.amplitude b i) ((slice_ball b i _).trans hc) (norm_nonneg _)
      zero_le_two))).trans_eq (by ring)

end StartSite

theorem term_second {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (b : Cover w) (i : Fin b.n) (p : Z → Medium a d (w^2) δ)
    (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ) (h : ∀ z, StartSite (p z) κ)
    (hm : 0 ≤ M) (hi : ∀ j, Integrable (fun z => ‖slice b j ((p z).U unitVector)‖^4) μ)
    (h₄ : ∀ j, (∫ z, ‖slice b j ((p z).U unitVector)‖^4 ∂μ) ≤ M)
    (hf : Integrable (fun z => term b i (p z)^2) μ) :
    (∫ z, term b i (p z)^2 ∂μ) ≤ greenCost δ κ 1 ^ 2 * M := by
  let c (j) := Real.exp (-(2*κ/3)*(dist (b.center i) (b.center j)/w))
  have hc (j) : 0 ≤ c j := (Real.exp_pos _).le
  have he := fourth_pair (Y := fun j z => ‖slice b j ((p z).U unitVector)‖)
    (F := fun z => term b i (p z)) hc hi h₄ i hf (fun z => (h z).bound b i)
  rw [greenCost,mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hc j)
      (decay_sum b hw hu (by positivity) (b.center i)) 2) (sq_nonneg _)) hm)

end Critical.Shield.Alarm.Mass
