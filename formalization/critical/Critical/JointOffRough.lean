import Critical.JointOffFlow
import FixedMass.PhysicalNonlinearFlowKernel
import FixedMass.NonlinearProductMoments

/-! The two endpoint envelopes in the actual nonlinear increment.
The rough coefficient is truncated by the deterministic decay bound.
Only the real part of each entry is used. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000

variable {b c t w A D H : ℝ} {M : Test} {x y : UnitTorus}

def loss (b : ℝ) := (1+16/b)^16

theorem loss_nonneg (b : ℝ) : 0 ≤ loss b := by unfold loss; positivity

theorem edge_polynomial (hb : 0 < b) (hw : 0 < w) (x y : UnitTorus) :
    edge b w x y ≤ loss b*physicalNonlinearWeight w (dist x y) := by
  let d := dist x y/w
  have hd : 0 ≤ d := div_nonneg dist_nonneg hw.le
  have hu : 1 + d ≤ (1+16/b)*Real.exp (b*d/16) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have hj : 16/b*(b*d/16) = d := by field_simp; ring
    linarith only [hj,div_nonneg (by norm_num : (0:ℝ) ≤ 16) hb.le,mul_nonneg hb.le hd]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+d) hu 16
  rw [mul_pow,← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(b*d/16) = b*d by push_cast; ring] at hp
  change Real.exp (-b*d) ≤ loss b*((1+d)^16)⁻¹
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hp

def raw (ht : 0 < t) (V : UnitTorusOperator) : Test :=
  ⟨fun z => (physicalHeatSmoothedKernel ht V z).re,
    Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht V)⟩

def row (ht : 0 < t) (w B : ℝ) (V : UnitTorusOperator) (x : UnitTorus) :=
  min B (physicalRoughKernelSupremum ht w V x)

theorem row_nonneg (ht : 0 < t) (hw : 0 < w) (hD : 0 ≤ D) (V : UnitTorusOperator)
    (x : UnitTorus) : 0 ≤ row ht w D V x :=
  le_min hD (physicalRoughKernelSupremum_nonneg ht hw V x)

/- Restrict the two row inequalities from FixedMass.PhysicalNonlinearFlowKernel to this connector. -/
private theorem physicalHeatSmoothedKernel_norm_reverse_of_symmetric {t : ℝ} (ht : 0 < t)
    {V : UnitTorusOperator} (hV : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht V (x,y)‖ = ‖physicalHeatSmoothedKernel ht V (y,x)‖ := by
  change ‖⟪physicalHeatVector ht x,V (physicalHeatVector ht y)⟫_ℂ‖ =
    ‖⟪physicalHeatVector ht y,V (physicalHeatVector ht x)⟫_ℂ‖
  rw [← hV (physicalHeatVector ht x) (physicalHeatVector ht y),
    ← inner_conj_symm,Complex.norm_conj]

private theorem physicalHeatSmoothedKernel_norm_le_rough_product {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (V : UnitTorusOperator) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤
      (physicalRoughKernelSupremum ht r V x/r^6)*physicalNonlinearWeight r (dist x y) := by
  have h := (physicalRoughKernelSupremum_le_iff ht hr V x).1
    (le_refl (physicalRoughKernelSupremum ht r V x)) x (Metric.mem_closedBall_self (by positivity)) y
  change r^6*(1+dist x y/r)^16*‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤ _ at h
  unfold physicalNonlinearWeight
  rw [← div_eq_mul_inv,div_div]
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm _ (r^6*(1+dist x y/r)^16)] using h)

theorem row_bound (ht : 0 < t) (hw : 0 < w) (hb : 0 < b) (hh : 0 ≤ H)
    (V : UnitTorusOperator) (hs : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ)
    (he : ∀ x y, |raw ht V (x,y)| ≤ H*w⁻¹^6*edge b w x y) (x y : UnitTorus) :
    let W := physicalNonlinearWeight w (dist x y)
    let R := row ht w (H*loss b) V
    |raw ht V (x,y)| ≤ R x/w^6*W ∧ |raw ht V (x,y)| ≤ R y/w^6*W := by
  intro W R
  have h₀ : |raw ht V (x,y)| ≤ H*loss b/w^6*W :=
    (he x y).trans ((mul_le_mul_of_nonneg_left (edge_polynomial hb hw x y)
      (by positivity)).trans_eq (by unfold W; rw [inv_pow]; ring))
  have h₁ : |raw ht V (x,y)| ≤ physicalRoughKernelSupremum ht w V x/w^6*W :=
    (Complex.abs_re_le_norm _).trans (physicalHeatSmoothedKernel_norm_le_rough_product ht hw V x y)
  have h₂ : |raw ht V (x,y)| ≤ physicalRoughKernelSupremum ht w V y/w^6*W := by
    refine (Complex.abs_re_le_norm _).trans
      ((physicalHeatSmoothedKernel_norm_reverse_of_symmetric ht hs x y).trans_le ?_)
    unfold W
    rw [dist_comm]
    exact physicalHeatSmoothedKernel_norm_le_rough_product ht hw V y x
  constructor
  · unfold R row
    rcases min_choice (H*loss b) (physicalRoughKernelSupremum ht w V x) with h|h
    · rwa [h]
    · rwa [h]
  · unfold R row
    rcases min_choice (H*loss b) (physicalRoughKernelSupremum ht w V y) with h|h
    · rwa [h]
    · rwa [h]

theorem triple_envelope (hc : 0 < c) (hb : 0 < b) (hd : 0 ≤ D) (hh : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w t : ℝ}, 0 < w → ∀ (ht : 0 < t) {M : Test}, Link M w D c →
    ∀ V : UnitTorusOperator, (∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ) →
    (∀ x y, |raw ht V (x,y)| ≤ H*w⁻¹^6*edge b w x y) → ∀ x y,
    let R := row ht w (H*loss b) V
    |w^6*(1+dist x y/w)^16*triple M (raw ht V) (x,y)| ≤ B*(R x*R y) := by
  obtain ⟨C,hC,hConv⟩ := exists_integral_physicalNonlinearWeight_convolution_le
  have h₀ := loss_nonneg c
  have h₁ := loss_nonneg b
  refine ⟨D*loss c*C^2,by positivity,?_⟩
  intro w t hw ht M hm V hs he x y R
  letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
  let W (p : space) := physicalNonlinearWeight w (dist p.1 p.2)
  have hwc : Continuous W := continuous_physicalNonlinearWeight_dist hw
  have hr (u) : 0 ≤ R u := row_nonneg ht hw (by positivity) V u
  have hr' := row_bound ht hw hb hh V hs he
  have hm' (p : space) : |M p| ≤ D*loss c*w⁻¹^2*W p :=
    (hm p.1 p.2).trans ((mul_le_mul_of_nonneg_left (edge_polynomial hc hw p.1 p.2)
      (by positivity)).trans_eq (by unfold W; ring))
  have hp : 0 < (1+dist x y/w)^16 := by positivity
  have h := abs_integral_triple_kernel_le volume (raw ht V) M (raw ht V) W
    (raw ht V).continuous M.continuous (raw ht V).continuous hwc
    (fun p => physicalNonlinearWeight_nonneg _ _) (div_nonneg (hr x) (by positivity))
    (by positivity : 0 ≤ D*loss c*w⁻¹^2) (div_nonneg (hr y) (by positivity))
    (by positivity : 0 ≤ C*w^4) x y (fun u => (hr' x u).1) hm' (fun v => (hr' v y).2) (hConv hw)
  rw [abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg hw.le 6) hp.le)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w^6*(1+dist x y/w)^16)).trans_eq ?_
  unfold W physicalNonlinearWeight
  dsimp only
  field_simp [hw.ne',hp.ne']
  ring

end Critical.Shield.Alarm.OffBall.Source
