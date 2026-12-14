import FixedMass.RareMorrey
import FixedMass.ScreeningPhysicalScaleGap

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareComparableGapUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_local_bare_gap_of_comparable_earlier_radius {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ R c : ℝ, 1 ≤ R ∧ 0 < c ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (U W : ScreeningPotentialSection Ω) (p : Ω) (z : UnitTorus)
        {r s : ℝ} (hr : 0 < r) (hs : 0 < s), R*r ≤ s → s ≤ A*R*r → s ≤ 1 → 2*Real.pi*s ≤ 1 →
        (∀ x, W.value (p,x) ≤ U.value (p,x)) → physicalScreeningGapAt m hm hs δ (U.operator p) →
        ∀ w : UnitTorusDomain,
          (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ unitGaugeCube z r 4 → (w : UnitTorusL2) x = 0) →
          c*r⁻¹^2*‖(w : UnitTorusL2)‖^2 ≤
            (⟪(w : UnitTorusL2),boundedPerturbedDomainOperator m (-W.operator p) w⟫_ℂ).re := by
  obtain ⟨B,hB,hMain⟩ := exists_local_bare_gap_of_earlier_screened_gap hm
  let R := 1+32*B/δ
  let c := δ*(A*R)⁻¹^2/2
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨R,c,hR,by dsimp only [c]; positivity,?_⟩
  intro Ω _ U W p z r s hr hs hRS hSR hs₁ hsPi hMono hGap w hw
  let E := unitGaugeCube z r 4
  have hSub : E ⊆ closedBall z r := by
    have hh := unitGaugeCube_subset_closedBall z hr (show (0:ℝ) ≤ 4 by norm_num)
    have hS : Real.sqrt (4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    simpa only [hS,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hh
  have hVol : (volume : Measure UnitTorus).real E ≤ (2*r)^4 := by
    have hh := (measure_mono hSub).trans (unitTorus_volume_closedBall_le z hr.le)
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*r)^4)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have hRpow : 32*B/δ ≤ R^4 := (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hR (by decide))
  have hRmul : 32*B ≤ δ*R^4 := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp hRpow
  have hVol' : B/s^6*(volume : Measure UnitTorus).real E ≤ δ*s⁻¹^2/2 := by
    refine (mul_le_mul_of_nonneg_left hVol (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ R*r) hRS 4) hδ.le
    rw [mul_pow,← mul_assoc] at h
    have he := (mul_le_mul_of_nonneg_right hRmul (pow_nonneg hr.le 4)).trans h
    rw [inv_pow]
    have hs6 : 0 < s^6 := pow_pos hs _
    rw [show B/s^6*(2*r)^4 = (B*(2*r)^4)/s^6 by ring]
    apply (div_le_iff₀ hs6).mpr
    calc
      _ = (32*B*r^4)/2 := by ring
      _ ≤ (δ*s^4)/2 := div_le_div_of_nonneg_right he (by norm_num)
      _ = δ*(s^2)⁻¹/2*s^6 := by field_simp [hs.ne'] <;> ring
  have hGap' (w : UnitTorusDomain) : δ*s⁻¹^2*‖(w : UnitTorusL2)‖^2 ≤
      (⟪(w : UnitTorusL2),screenedOperator m (s^2) hm (sq_pos_of_pos hs) (U.operator p) w⟫_ℂ).re := by
    have he := hGap w
    change (δ/(s^2))*‖(w : UnitTorusL2)‖^2 ≤ _ at he
    simpa only [div_eq_mul_inv,inv_pow] using he
  have hLocal := hMain hs hs₁ hsPi U W p E (measurableSet_unitGaugeCube z r 4)
    hMono hGap' hVol' w hw
  have hCoeff : c*r⁻¹^2 ≤ δ*s⁻¹^2/2 := by
    calc
      _ = δ*(A*R*r)⁻¹^2/2 := by dsimp only [c]; rw [mul_inv_rev,mul_pow]; ring
      _ ≤ _ := by gcongr
  exact (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)).trans hLocal

end FixedMass
