import FixedMass.ScreeningCorrectionKernelDecay
import PAM4D.PeriodLiftSchur
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform second weighted moment of the actual free-correction kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

private theorem torus_periodCell_majorant {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r)
    (V : UnitTorus → ℝ) (hV : ∀ x, 0 ≤ V x)
    (z : Coordinates 4) (hz : z ∈ periodCell (n := 4) 1)
    (hNear : V (torusProjection4 1 (z - fun _ => 1 / 2)) ≤ B / r ^ 6)
    (hFar : dist (torusProjection4 1 (z - fun _ => 1 / 2)) 0 ^ 8 *
      V (torusProjection4 1 (z - fun _ => 1 / 2)) ≤ B * r ^ 2) :
    V (torusProjection4 1 (z - fun _ => 1 / 2)) *
      dist (torusProjection4 1 (z - fun _ => 1 / 2)) 0 ^ 2 ≤
      (125 * B / r ^ 4) * periodLiftDecay 3 (r⁻¹ • (z - fun _ => 1 / 2)) := by
  let c : Coordinates 4 := fun _ => 1 / 2
  let x := torusProjection4 1 (z - c)
  let d := dist x (0 : UnitTorus)
  let K := V x
  let P := bracketSq (r⁻¹ • (z - c))
  let T := max 1 (d / r)
  have hK : 0 ≤ K := hV x
  have hd : 0 ≤ d := dist_nonneg
  have hT₁ : 1 ≤ T := le_max_left _ _
  have hT₀ := zero_le_one.trans hT₁
  have hz' : ∀ i : Fin 4, z i ∈ Ico (0 : ℝ) 1 := by
    rw [periodCell_eq_pi zero_lt_one] at hz
    exact fun i => hz i (mem_univ i)
  have hCoord (i : Fin 4) : |(z - c) i| ≤ d := by
    have hAbs : |(z - c) i| ≤ 1 / 2 := by
      apply abs_le.mpr
      change -(1 / 2) ≤ z i - 1 / 2 ∧ z i - 1 / 2 ≤ 1 / 2
      exact ⟨by linarith only [(hz' i).1], by linarith only [(hz' i).2]⟩
    have hN := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero (x := (z - c) i)).2
      (by simpa only [abs_one] using hAbs)
    rw [← hN]
    have h := (dist_pi_le_iff hd).1 (show dist x 0 ≤ d from le_rfl) i
    simpa only [Pi.zero_apply, dist_zero_right, x, torusProjection4] using h
  have hP₀ : 0 < P := by dsimp only [P, bracketSq]; positivity
  have hP : P ≤ 5 * T ^ 2 := by
    have hSq (i : Fin 4) : ((r⁻¹ • (z - c)) i) ^ 2 ≤ T ^ 2 := by
      have h := (mul_le_mul_of_nonneg_left (hCoord i) (inv_nonneg.mpr hr.le)).trans
        (by rw [← div_eq_inv_mul]; exact le_max_right _ _ : r⁻¹ * d ≤ T)
      have hAbs : |(r⁻¹ • (z - c)) i| ≤ T := by
        simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)] using h
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    have hSum : (∑ i : Fin 4, ((r⁻¹ • (z - c)) i) ^ 2) ≤ 4 * T ^ 2 := by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hSq i)
    have hT₂ := pow_le_pow_left₀ zero_le_one hT₁ 2
    change 1 + (∑ i : Fin 4, ((r⁻¹ • (z - c)) i) ^ 2) ≤ _
    nlinarith only [hSum,hT₂]
  have hP₃ : P ^ 3 ≤ 125 * T ^ 6 := by
    have h := pow_le_pow_left₀ hP₀.le hP 3
    convert h using 1
    ring
  have hD : K * d ^ 2 * T ^ 6 ≤ B / r ^ 4 := by
    by_cases h : d ≤ r
    · have hT : T = 1 := max_eq_left ((div_le_iff₀ hr).2 (by simpa only [one_mul] using h))
      rw [hT, one_pow, mul_one]
      calc
        _ ≤ (B / r ^ 6) * r ^ 2 := mul_le_mul hNear (pow_le_pow_left₀ hd h 2) (sq_nonneg _)
          (div_nonneg hB (pow_nonneg hr.le _))
        _ = _ := by field_simp [hr.ne']; ring
    · have hT : T = d / r := max_eq_right ((le_div_iff₀ hr).2 (by simpa only [one_mul] using le_of_lt (lt_of_not_ge h)))
      rw [hT, div_pow]
      calc
        _ = (d ^ 8 * K) / r ^ 6 := by ring
        _ ≤ (B * r ^ 2) / r ^ 6 := div_le_div_of_nonneg_right hFar (pow_nonneg hr.le _)
        _ = _ := by field_simp [hr.ne']; ring
  have hEnd : (K * d ^ 2) * P ^ 3 ≤ 125 * B / r ^ 4 := by
    calc
      _ ≤ (K * d ^ 2) * (125 * T ^ 6) := mul_le_mul_of_nonneg_left hP₃ (mul_nonneg hK (sq_nonneg _))
      _ = 125 * (K * d ^ 2 * T ^ 6) := by ring
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hD (by norm_num)
  change K * d ^ 2 ≤ (125 * B / r ^ 4) * P⁻¹ ^ 3
  rwa [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP₀ _)]

/-- A near-diagonal bound and a uniform eighth-order tail bound give
the physical second weighted moment. -/
theorem exists_torusSecondMoment_le_of_power_bounds :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {B r : ℝ}, 0 ≤ B → 0 < r →
      ∀ V : UnitTorus → ℝ, Continuous V → (∀ x, 0 ≤ V x) →
      (∀ x, V x ≤ B / r ^ 6 ∧ dist x 0 ^ 8 * V x ≤ B * r ^ 2) →
      (∫ x : UnitTorus, V x * dist x 0 ^ 2) ≤ E * B := by
  let g : Coordinates 4 → ℝ := periodLiftDecay 3
  have hg : Integrable g := periodLiftDecay_integrable (by norm_num : (4 : ℝ) < 2 * 3)
  have hg₀ (z : Coordinates 4) : 0 ≤ g z := periodLiftDecay_nonneg z
  let E := 125 * ∫ z : Coordinates 4, g z
  refine ⟨E,mul_nonneg (by positivity) (integral_nonneg hg₀),?_⟩
  intro B r hB hr V hVcont hV hBounds
  let c : Coordinates 4 := fun _ => 1 / 2
  let F (x : UnitTorus) := V x * dist x 0 ^ 2
  have hFc : Continuous F :=
    hVcont.mul ((continuous_dist.comp (continuous_id.prodMk continuous_const)).pow 2)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMP : MeasurePreserving (fun z : Coordinates 4 => torusProjection4 1 (z - c)) (periodMeasure4 1) volume := by
    have h := (measurePreserving_sub_right (volume : Measure UnitTorus) (torusProjection4 1 c)).comp
      (torusProjection4_measurePreserving 1)
    simpa only [Function.comp_def, torusProjection4_sub] using h
  let G (z : Coordinates 4) := (125 * B / r ^ 4) * g (r⁻¹ • (z - c))
  let gScaled (z : Coordinates 4) := g (r⁻¹ • z)
  have hgi : Integrable gScaled := (integrable_comp_smul_iff volume g (inv_ne_zero hr.ne')).2 hg
  have hShift := measurePreserving_sub_right (volume : Measure (Coordinates 4)) c
  have hGi : Integrable G := ((hShift.integrable_comp hgi.aestronglyMeasurable).2 hgi).const_mul _
  have hG₀ (z : Coordinates 4) : 0 ≤ G z := mul_nonneg (div_nonneg (by positivity) (pow_nonneg hr.le _)) (hg₀ _)
  have hI : (∫ x, F x) = ∫ z : Coordinates 4, F (torusProjection4 1 (z - c)) ∂periodMeasure4 1 := by
    have ha := hFi.aestronglyMeasurable
    rw [← hMP.map_eq] at ha ⊢
    exact integral_map hMP.measurable.aemeasurable ha
  change (∫ x, F x) ≤ E * B
  rw [hI]
  calc
    _ ≤ ∫ z : Coordinates 4, G z ∂periodMeasure4 1 := by
      refine integral_mono_ae ((hMP.integrable_comp hFi.aestronglyMeasurable).2 hFi) hGi.integrableOn ?_
      have hMem : ∀ᵐ z ∂periodMeasure4 1, z ∈ periodCell (n := 4) 1 :=
        ae_restrict_mem (periodCell_measurable zero_lt_one)
      filter_upwards [hMem] with z hz
      exact torus_periodCell_majorant hB hr V hV z hz
        (hBounds (torusProjection4 1 (z - c))).1
        (hBounds (torusProjection4 1 (z - c))).2
    _ ≤ ∫ z : Coordinates 4, G z :=
      integral_mono_measure Measure.restrict_le_self (.of_forall hG₀) hGi
    _ = E * B := by
      dsimp only [G,E]
      rw [integral_const_mul]
      have hTrans := MeasurePreserving.integral_comp'
        (f := MeasurableEquiv.addRight (-c)) (measurePreserving_add_right volume (-c)) gScaled
      change (∫ z : Coordinates 4, g (r⁻¹ • (z + -c))) = ∫ z : Coordinates 4, g (r⁻¹ • z) at hTrans
      simp only [← sub_eq_add_neg] at hTrans
      rw [hTrans, Measure.integral_comp_inv_smul_of_nonneg volume g hr.le]
      rw [show Module.finrank ℝ (Coordinates 4) = 4 from by simp [Coordinates, Module.finrank_pi], smul_eq_mul]
      field_simp [hr.ne']
      ring

theorem exists_freeCorrectionKernel_secondMoment_bound {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      freeCorrectionKernel_secondMoment m (r ^ 2) ≤ B := by
  obtain ⟨B,hB,hBounds⟩ := exists_freeCorrectionKernel_pointwise_bounds hm
  obtain ⟨E,hE,hMoment⟩ := exists_torusSecondMoment_le_of_power_bounds
  refine ⟨E * B,mul_nonneg hE hB,?_⟩
  intro r hr hr₁ hStep
  exact hMoment hB hr (fun x => ‖freeCorrectionKernel m (r ^ 2) (x,0)‖)
    (((continuous_freeCorrectionKernel hm (pow_pos hr 2)).comp (continuous_id.prodMk continuous_const)).norm)
    (fun _ => norm_nonneg _) (hBounds hr hr₁ hStep)

end FixedMass
