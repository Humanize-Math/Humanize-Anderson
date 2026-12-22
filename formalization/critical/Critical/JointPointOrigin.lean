import Critical.JointPointError
import Critical.JointOffRoughGrid

/-! Point tails at a parent radius for the linear projection of a
screened operator at a mesoscopic cut. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point
open OffBall.Source

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  {μ : Measure Z} [IsProbabilityMeasure μ] {L r t C H M B γ D f : ℝ}

def eval (ht : 0 < t) (r : ℝ) (x y : UnitTorus) (A : UnitTorusOperator) :=
  r^6*(1+dist x y/r)^16*(physicalHeatSmoothedKernel ht A (x,y)).re

theorem eval_measurable (ht : 0 < t) (r : ℝ) (x y : UnitTorus)
    (hm : ∀ u, Measurable fun z => V z u) :
    Measurable (eval ht r x y ∘ V) :=
  (Complex.continuous_re.measurable.comp
    ((innerSL ℂ (physicalHeatVector ht x)).measurable.comp (hm (physicalHeatVector ht y)))).const_mul _

def linear (μ : Measure Z) (V : Z → UnitTorusOperator) (ht : 0 < t)
    (r : ℝ) (x y : UnitTorus) := centeredKernelStatistic μ (eval ht r x y ∘ V)

theorem origin (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {B γ D f : ℝ}, 0 ≤ B → 0 < γ → 0 ≤ D → 0 < f →
    ∀ᶠ L : ℝ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)
      (_φ : UnitTorusMollifier) {r ρ : ℝ}, 0 < r → r ≤ 1 → ρ = L^(-20:ℝ)*r →
      t = ρ^2/16 → (∀ z, KernelCost ht ρ B γ (V z)) →
      k.weight ρ ≤ H → ProbabilityTheory.variance (Kernel.constant V) μ ≤ M/L →
      (∀ ψ, ∃ d : ℝ, 0 ≤ d ∧ d ≤ C*L*ρ ∧
        Nonempty (Patches μ V ht ψ ρ d (C*ρ^2*L^4) (C*ρ^2*L^(-60:ℝ)))) →
      ∀ {z : ℝ}, roughThreshold f L 4 ≤ z → z ≤ 1 →
      ∀ y : UnitTorus, ‖y‖/r ≤ D*(1+|Real.log z|) → ∀ {u : ℝ} (hu : 0 < u),
      u = r^2/16 →
      μ.real {ω | z/4 < |linear μ V hu r 0 y ω|} ≤ 2*Real.exp (-(c*L*z^2)) := by
  obtain ⟨c,hc,h⟩ := clipped_tail hC hH hM
  refine ⟨c,hc,?_⟩
  intro B γ D f hB hγ hD hf
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 20)).pow 2
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    hh.eventually_le_const (by norm_num : (0:ℝ)^2 < 1/2),
    eventually_physicalClippedPointHeatTensor_error_le hD hB hγ hf] with L hn hl he herr
  intro Z _ μ _ V t ht k φ r ρ hr hr' hρ ht' hk hw hm hP z hz hz' y hy u hu hu'
  have hL := zero_lt_one.trans_le hl
  have hρ' : 0 < ρ := by rw [hρ]; positivity
  let s := (1-(L^(-20:ℝ))^2)/16
  have hsd : s ∈ Icc (1/32) (1/16) := by
    change (L^(-20:ℝ))^2 ≤ 1/2 at he
    unfold s
    constructor <;> linarith only [he,sq_nonneg (L^(-20:ℝ))]
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hsd.1
  let ψ := physicalClippedPointHeatTensor hr hs hs y
  let G := physicalFullKernelCellPairing ht V ψ univ
  have hG : Integrable G μ :=
    (integrable_and_exp_centered_physicalFullKernelCellPairing
      ht V k.meas ψ (μ := μ) (B := k.b) (k.bound.mono fun _ hw x y => hw (x,y))).1
  have hdiff : ∀ᵐ ω ∂μ, |(eval hu r 0 y ∘ V) ω - G ω| ≤ z/16 := .of_forall fun ω => by
    have hc := point_error (V := V) hr hρ' hs ht hB hγ ω (hk ω) y
    have heq : r^2*s+t = u := by rw [ht',hρ,hu']; unfold s; ring
    have ht₀ := physicalHeatSmoothedKernel_congr_time
      (add_pos (mul_pos (sq_pos_of_pos hr) hs) ht) hu heq (V ω) 0 y
    have hrq : r/ρ = (L^(-20:ℝ))⁻¹ := by
      have hh := Real.rpow_pos_of_pos hL (-20:ℝ)
      rw [hρ]
      field_simp
      ring
    dsimp only at hc
    rw [ht₀,hrq] at hc
    rw [comp_apply,eval,dist_zero_left]
    exact hc.trans (herr (by decide : 1 ≤ (4:ℕ)) hz hz' (by positivity) hy)
  have hc' := measureReal_centeredKernelStatistic_abs_gt_le_of_ae_approx
    (eval_measurable hu r 0 y k.meas) hG hdiff
  rw [show 4*(z/16) = z/4 by ring,show 2*(z/16) = z/8 by ring] at hc'
  exact hc'.trans (hn k φ hr hr' hρ hw hm hP hs hsd y ((threshold hf hl).trans_le hz) hz')

end Point
end Critical.Shield.Alarm
