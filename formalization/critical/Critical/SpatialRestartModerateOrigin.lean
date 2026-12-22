import Critical.SpatialRestartModerateClip
import Critical.JointPointOrigin
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance moderateOriginFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 660000


namespace Point

variable {L C H M A D r s t t' ρ : ℝ} {Z : Type} [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {V : Z → UnitTorusOperator}


theorem low_threshold {D B γ : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ {z d : ℝ}, 1/L ≤ z → 0 ≤ d → d ≤ D*(1+Real.log L) →
      B*(1+d)^16*((L^(-20:ℝ))⁻¹)^6*Real.exp (-γ*(L^(-20:ℝ))⁻¹) ≤ z/16 := by
  let G := 16*B*(1+2*D)^16
  have hLim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (137:ℝ) γ hγ).const_mul G
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),eventually_ge_atTop (1:ℝ)]
    with L hSmall hL
  intro z d hz hd hDL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hW : 1+d ≤ (1+2*D)*L := by
    have hLlog : 1+Real.log L ≤ 2*L := by linarith only [hL,Real.log_le_self hL₀.le]
    linarith only [hL,hDL,mul_le_mul_of_nonneg_left hLlog hD]
  have hInv : (L^(-20:ℝ))⁻¹ = L^20 := by
    rw [← Real.rpow_neg hL₀.le,neg_neg]
    norm_cast
  have hPow₁ : L ≤ L^20 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (show (1:ℕ) ≤ 20 by decide))
  rw [hInv]
  have hRel : B*((1+2*D)*L)^16*(L^20)^6*Real.exp (-γ*L) =
      (1/L/16)*(G*(L^(137:ℝ)*Real.exp (-γ*L))) := by
    dsimp only [G]
    rw [mul_pow,← pow_mul,show (20:ℕ)*6 = 120 by decide,
      show (137:ℝ) = ((137:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    generalize (1+2*D)^16 = U
    generalize hExp : Real.exp (-γ*L) = V
    have hPow : L^120*L^16 = L^136 := by rw [← pow_add]
    calc
      _ = B*U*(L^120*L^16)*V := by
        generalize L^120 = S
        generalize L^16 = T
        ring
      _ = B*U*L^136*V := by rw [hPow]
      _ = _ := by
        rw [show (137:ℕ)=136+1 by decide,pow_add L 136 1,pow_one]
        generalize L^136 = X
        field_simp [hL₀.ne']
        ring
  calc
    _ ≤ B*((1+2*D)*L)^16*(L^20)^6*Real.exp (-γ*L) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW 16) hB)
          (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hPow₁ (neg_nonpos.mpr hγ.le)))
        (Real.exp_nonneg _) (by positivity)
    _ = _ := hRel
    _ ≤ 1/L/16 := mul_le_of_le_one_right (by positivity) hSmall.le
    _ ≤ _ := div_le_div_of_nonneg_right hz (by norm_num)
open OffBall.Source

theorem moderate_origin (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {B γ D : ℝ}, 0 ≤ B → 0 < γ → 0 ≤ D →
    ∀ᶠ L : ℝ in atTop,
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t : ℝ} {ht : 0 < t} (k : Kernel μ V ht)
      (_φ : UnitTorusMollifier) {r ρ : ℝ}, 0 < r → r ≤ 1 → ρ = L^(-20:ℝ)*r →
      t = ρ^2/16 → (∀ z, KernelCost ht ρ B γ (V z)) →
      k.weight ρ ≤ H → ProbabilityTheory.variance (Kernel.constant V) μ ≤ M/L →
      (∀ ψ, ∃ d : ℝ, 0 ≤ d ∧ d ≤ C*L*ρ ∧
        Nonempty (Patches μ V ht ψ ρ d (C*ρ^2*L^4) (C*ρ^2*L^(-60:ℝ)))) →
      ∀ {z : ℝ}, 1/L ≤ z → z ≤ 1 →
      ∀ y : UnitTorus, ‖y‖/r ≤ D*(1+Real.log L) → ∀ {u : ℝ} (hu : 0 < u),
      u = r^2/16 → ∀ {R : ℝ}, 1 ≤ R → R ≤ L → R ≤ Real.exp (‖y‖/r) →
      μ.real {ω | z/4 < |linear μ V hu r 0 y ω|} ≤ 2*Real.exp (-(c*(L*R)*z^2)) := by
  obtain ⟨c,hc,h⟩ := moderate_clipped hC hH hM
  refine ⟨c,hc,?_⟩
  intro B γ D hB hγ hD
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 20)).pow 2
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    hh.eventually_le_const (by norm_num : (0:ℝ)^2 < 1/2),
    low_threshold hD hB hγ] with L hn hl he herr
  intro Z _ μ _ V t ht k φ r ρ hr hr' hρ ht' hk hw hm hP z hz hz' y hy u hu hu' R hr₁ hr₂ hr₃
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
    exact hc.trans (herr hz (by positivity) hy)
  have hc' := measureReal_centeredKernelStatistic_abs_gt_le_of_ae_approx
    (eval_measurable hu r 0 y k.meas) hG hdiff
  rw [show 4*(z/16) = z/4 by ring,show 2*(z/16) = z/8 by ring] at hc'
  exact hc'.trans (hn k φ hr hr' hρ hw hm hP hs hsd y ((one_div_pos.mpr hL).trans_le hz) hz' hr₁ hr₂ hr₃)

end Point
end Critical.Shield.Alarm
