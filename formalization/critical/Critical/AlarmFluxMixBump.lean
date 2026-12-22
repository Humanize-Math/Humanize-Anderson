import Critical.AlarmFluxTranslation
import FixedMass.PhysicalHeatDomainApproximation
import FixedMass.PhysicalKernelCellPairing

/-! Scale-correct first difference of a heat probe. This comes from
the translation loss in its autocorrelation and a heat time split. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixBumpInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {t r H : ℝ}

theorem domain_price (ht : 0 < t) (hu : t + t ≤ 1) (hH : 0 ≤ H)
    (h : ∀ {s : ℝ} (hs : 0 < s), s ≤ 1 → ∀ x : UnitTorus,
      ‖physicalHeatVector hs x‖ ≤ H*s⁻¹) (p : UnitTorus) :
    ‖bareDomainOperator 1 (physicalHeatDomain ht p)‖ ≤ 36*H*(t⁻¹)^2 := by
  have ht' : t ≤ 1 := by linarith only [hu,ht]
  have h₁ := h ht ht' p
  have h₂ : ‖physicalHeatVector (add_pos ht ht) p‖ ≤ H*t⁻¹ :=
    (h (add_pos ht ht) hu p).trans (mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (add_pos ht ht) ht).mpr (by linarith only [ht])) hH)
  have he := norm_bareDomainOperator_physicalHeatDomain_sub_difference (m := 1) ht ht p
  have hg := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have norm_le_norm_sub_add (u v : UnitTorusL2) : ‖u‖ ≤ ‖u-v‖+‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u-v) v
  have hl := (norm_le_norm_sub_add (bareDomainOperator 1 (physicalHeatDomain ht p))
    (((1:ℝ):ℂ) • physicalHeatVector ht p + physicalHeatDifference ht ht p)).trans
    (add_le_add he (norm_add_le _ _))
  rw [Complex.ofReal_one,one_smul,physicalHeatDifference,norm_smul,← Complex.ofReal_inv,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹)] at hl
  refine hl.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (h (half_pos ht) (by linarith only [ht,ht']) p) (by positivity))
    (add_le_add h₁ (mul_le_mul_of_nonneg_left hg (by positivity)))).trans ?_)
  refine le_trans (b := 34*H*(t⁻¹)^2 + H*t⁻¹) (le_of_eq ?_) ?_
  · field_simp
    ring
  have hg' := mul_le_mul_of_nonneg_left ((one_le_inv₀ ht).mpr ht') (by positivity : 0 ≤ H*t⁻¹)
  linarith only [hg',show 0 ≤ H*(t⁻¹)^2 by positivity]

theorem vector_lip (ht : 0 < t) (hH : 0 ≤ H) (p l : UnitTorus)
    (hu : ‖physicalHeatVector ht l‖ ≤ H*t⁻¹)
    (hd : ‖bareDomainOperator 1 (physicalHeatDomain ht l)‖ ≤ 36*H*(t⁻¹)^2) :
    ‖physicalHeatVector ht p - physicalHeatVector ht l‖ ≤
      12*H*dist p l*(t⁻¹/Real.sqrt t) := by
  let f := physicalHeatVector ht l
  have hc := (neg_le_abs _).trans (correlation_bound (physicalHeatDomain ht l) (p-l))
  change -((⟪torusTranslationIsometry (p-l) f,f⟫_ℂ).re - ‖f‖^2) ≤
    2*‖p-l‖^2*(‖f‖*_) at hc
  have he : physicalHeatVector ht p = torusTranslationIsometry (p-l) f := by
    unfold f
    rw [physicalHeatVector_translate,sub_add_cancel]
  have hh := hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul hu hd (norm_nonneg _)
    (by positivity)) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,norm_sub_sq (𝕜 := ℂ),(torusTranslationIsometry _).norm_map,
    dist_eq_norm,mul_pow,div_pow,Real.sq_sqrt ht.le]
  change ‖f‖^2 - 2* (⟪torusTranslationIsometry (p-l) f,f⟫_ℂ).re + ‖f‖^2 ≤ _
  rw [div_eq_mul_inv]
  linarith only [hh]

theorem heat_pair (ht : 0 < t) (x p : UnitTorus) :
    (⟪physicalHeatVector ht x,physicalHeatVector ht p⟫_ℂ).re =
      compactTorusHeat4 1 (t+t) (x-p) := by
  have hh : ⟪physicalHeatVector ht x,physicalHeatVector ht p⟫_ℂ =
      (compactTorusHeat4 1 (t+t) (x-p) : ℂ) := by
    rw [L2.inner_def,← compactTorusHeat4_semigroup 1 ht ht x p,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [eventuallyEq_physicalHeatVector ht x,eventuallyEq_physicalHeatVector ht p]
      with y hx hp
    rw [hx,hp,RCLike.inner_apply,torusHeatKernel,torusHeatKernel,Complex.ofReal_mul]
    change (compactTorusHeat4 1 t (p-y):ℂ) * star (compactTorusHeat4 1 t (x-y):ℂ) = _
    rw [Complex.star_def,Complex.conj_ofReal,show p-y = -(y-p) by abel,
      compactTorusHeat4_even,mul_comm]
  rw [hh,Complex.ofReal_re]

def bump (t : ℝ) (x p : UnitTorus) := compactTorusHeat4 1 t (x-p)

theorem bump_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r s : ℝ}, 0 < r → r^2/16 ≤ s → s ≤ 1 →
      ∀ x p l : UnitTorus, |bump s x p| ≤ C/r^4 ∧
        |bump s x p - bump s x l| ≤ C/r^4 * (dist p l/r) := by
  obtain ⟨H,hH,h⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨12*32^2*8*H^2,by positivity,?_⟩
  intro r s hr hs hu x p l
  let t := s/2
  have ht : 0 < t := by unfold t; nlinarith only [hr,hs]
  have he : t+t = s := add_halves _
  have ht' : t+t ≤ 1 := he.trans_le hu
  have hm : t ≤ 1 := by linarith only [ht,ht']
  have hi : t⁻¹ ≤ 32/r^2 := by
    rw [inv_eq_one_div,div_le_div_iff₀ ht (by positivity)]
    unfold t
    linarith only [hs]
  have hj : (Real.sqrt t)⁻¹ ≤ 8/r := by
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) hr]
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_mul,mul_pow,Real.sq_sqrt ht.le]
    unfold t
    nlinarith only [hs,sq_nonneg r]
  have he' (q) : bump s x q = (⟪physicalHeatVector ht x,physicalHeatVector ht q⟫_ℂ).re := by
    rw [heat_pair,he]; rfl
  have hp (q) := (h ht hm q).trans (mul_le_mul_of_nonneg_left hi hH)
  rw [he',he',← Complex.sub_re,← inner_sub_right]
  constructor
  · refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul (hp _) (hp _) (norm_nonneg _) (by positivity)).trans ?_))
    field_simp
    rw [show r^2*r^2=r^4 by ring]
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg H]) (by positivity)
  have hb := vector_lip ht hH p l (h ht hm l) (domain_price ht ht' hH h l)
  rw [div_eq_mul_inv] at hb
  have hd := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hi hj (by positivity) (by positivity)) (by positivity))
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (hp _) hd (norm_nonneg _) (by positivity)).trans_eq ?_))
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

