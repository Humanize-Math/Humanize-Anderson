import PAM4D.TorusUVDilation
import PAM4D.EndpointAnchoredNorm

/-!
# Exact normalized anchored norm under ultraviolet dilation
-/

open Function MeasureTheory Set Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)

theorem torusUVDilation_endpointWeight (hε : 0 < ε) {I : Type*} [Finite I]
    (p : ℕ) (x : I → U) :
    endpointWeight ε p (torusUVDilation L ε ∘ x) = endpointWeight 1 p x := by
  let e := torusUVDilation L ε
  have hDiam : Metric.diam (Set.range (e ∘ x)) = ε * Metric.diam (Set.range x) := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hε.le Metric.diam_nonneg)
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rw [Function.comp_apply, Function.comp_apply, torusUVDilation_dist hε]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded
        (Set.mem_range_self i) (Set.mem_range_self j)) hε.le
    · have h : Metric.diam (Set.range x) ≤ Metric.diam (Set.range (e ∘ x)) / ε := by
        apply Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hε.le)
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        rw [le_div_iff₀ hε, mul_comm, ← torusUVDilation_dist (L := L) hε]
        exact Metric.dist_le_diam_of_mem (Set.finite_range (e ∘ x)).isBounded
          (Set.mem_range_self i) (Set.mem_range_self j)
      simpa only [mul_comm ε] using (le_div_iff₀ hε).mp h
  unfold endpointWeight spatialWeight
  change ENNReal.ofReal ((1 + Metric.diam (Set.range (e ∘ x)) / ε) ^ (p : ℝ)) = _
  rw [hDiam, mul_div_cancel_left₀ _ hε.ne', div_one]

theorem torusUVDilation_array_measurePreserving (hε : 0 < ε) (I : Type*) [Fintype I] :
    MeasurePreserving (fun x : I → U ↦ torusUVDilation L ε ∘ x)
      ((ENNReal.ofReal (ε ^ 4)) ^ Fintype.card I • (volume : Measure (I → U)))
      (volume : Measure (I → T)) := by
  let a := ENNReal.ofReal (ε ^ 4)
  let μ : Measure U := volume
  let ν : Measure T := volume
  haveI : IsFiniteMeasure (a • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hPi : Measure.pi (fun _ : I ↦ a • μ) = a ^ Fintype.card I • (volume : Measure (I → U)) := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply, smul_eq_mul, volume_pi, Measure.pi_pi]
    simp only [μ, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h := measurePreserving_pi (fun _ : I ↦ a • μ) (fun _ : I ↦ ν)
    (fun _ ↦ torusUVDilation_measurePreserving (L := L) hε)
  rw [hPi, ← volume_pi] at h
  exact h

set_option maxHeartbeats 850000 in
theorem endpointAnchoredNorm_uvDilation (hε : 0 < ε) {I : Type*} [Fintype I]
    (p : ℕ) {a : ℂ} {F : (I → T) → ℂ} {G : (I → U) → ℂ}
    (hF : Measurable F) (hG : Measurable G) (hScale : ∀ x, F (torusUVDilation L ε ∘ x) = a * G x) :
    endpointAnchoredNorm ε p F =
      ((ENNReal.ofReal (ε ^ 4)) ^ (Fintype.card I - 1) * ‖a‖ₑ) * endpointAnchoredNorm 1 p G := by
  let e := torusUVDilation L ε
  let J := (ENNReal.ofReal (ε ^ 4)) ^ (Fintype.card I - 1)
  have hSlice (i : I) (x : U) : endpointAnchoredSlice ε p F i (e x) = J * ‖a‖ₑ * endpointAnchoredSlice 1 p G i x := by
    let M := (volume : Measure (OtherEndpoint i → U))
    let A (z : OtherEndpoint i → T) := endpointWeight ε p (fillEndpoint i (e x) z) * ‖F (fillEndpoint i (e x) z)‖ₑ
    let B (z : OtherEndpoint i → U) := endpointWeight 1 p (fillEndpoint i x z) * ‖G (fillEndpoint i x z)‖ₑ
    have hMeasFill {L : ℝ} [Fact (0 < L)] (x : PAMTorus L) :
        Measurable (fun z : OtherEndpoint i → PAMTorus L ↦ fillEndpoint i x z) :=
      (measurable_fillEndpoint i).comp (measurable_const.prodMk measurable_id)
    have hA : Measurable A := ((endpointWeight_measurable ε p i).comp (hMeasFill (e x))).mul
      (hF.comp (hMeasFill (e x))).enorm
    have hB : Measurable B := ((endpointWeight_measurable 1 p i).comp (hMeasFill x)).mul
      (hG.comp (hMeasFill x)).enorm
    have hCount : Fintype.card (OtherEndpoint i) = Fintype.card I - 1 := Fintype.card_subtype_compl _
    have hPres := torusUVDilation_array_measurePreserving (L := L) hε (OtherEndpoint i)
    rw [hCount] at hPres
    have hFill (z : OtherEndpoint i → U) : fillEndpoint i (e x) (e ∘ z) = e ∘ fillEndpoint i x z := by
      funext j
      by_cases hj : j = i <;> simp only [fillEndpoint, Function.comp_apply, dif_pos, dif_neg, hj, dite_false]
    have hEq (z : OtherEndpoint i → U) : A (e ∘ z) = ‖a‖ₑ * B z := by
      simp only [A, B, hFill, e, torusUVDilation_endpointWeight hε, hScale, enorm_mul]
      ac_rfl
    change (∫⁻ z, A z) = J * ‖a‖ₑ * ∫⁻ z, B z
    rw [← hPres.lintegral_comp hA, lintegral_smul_measure]
    change J * (∫⁻ z, A (e ∘ z)) = _
    simp only [hEq, lintegral_const_mul _ hB, mul_assoc]
  unfold endpointAnchoredNorm
  simp_rw [ENNReal.mul_iSup]
  apply iSup_congr
  intro i
  rw [← e.toEquiv.iSup_comp (g := endpointAnchoredSlice ε p F i)]
  exact iSup_congr (hSlice i)

end PAM4D
