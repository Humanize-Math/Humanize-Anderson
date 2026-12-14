import FixedMass.ScreeningPhysicalGap

/-! Dirichlet localization and rescaling of the physical patch forms. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

theorem unitTorusH10_ae_eq_zero_off {G : Set UnitTorus} (hG : MeasurableSet G)
    {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusH10 G) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ G → p.1 x = 0 := by
  classical
  let a : UnitTorus → ℂ := Gᶜ.indicator fun _ => 1
  have ha : Measurable a := measurable_const.indicator hG.compl
  have hB (x : UnitTorus) : ‖a x‖ ≤ 1 := by
    by_cases hx : x ∈ G
    · simp [a, hx]
    · simp [a, hx]
  let K := boundedTorusMultiplication ha.aestronglyMeasurable (.of_forall hB)
  have hK (u : UnitTorusL2) : ⇑(K u) =ᵐ[(volume : Measure UnitTorus)] fun x => a x * u x :=
    boundedTorusMultiplication_coe _ _ u
  have hClosed : IsClosed {u : UnitTorusH1Ambient | K u.1 = 0} :=
    isClosed_eq (K.continuous.comp continuous_fst) continuous_const
  have hZero : K p.1 = 0 := closure_minimal (s := {u | ∃ (F : C(UnitTorus, ℂ))
      (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))),
      tsupport (F : UnitTorus → ℂ) ⊆ G ∧ u = unitTorusSmoothGraph F hF}) (by
    rintro u ⟨F,hF,hSupp,rfl⟩
    change K (torusInitialDataL2 F) = 0
    apply Lp.ext
    filter_upwards [hK (torusInitialDataL2 F), ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
      (volume : Measure UnitTorus) F, Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx hF' h0
    rw [hx, h0]
    change a x * torusInitialDataL2 F x = 0
    rw [show torusInitialDataL2 F x = F x from hF']
    by_cases h : x ∈ G
    · simp [a, h]
    · have hFx : F x = 0 := by
        by_contra hn
        exact h (hSupp (subset_closure (show x ∈ Function.support (F : UnitTorus → ℂ) from hn)))
      rw [hFx, mul_zero]) hClosed hp
  have hEq := hK p.1
  rw [hZero] at hEq
  filter_upwards [hEq, Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx h0
  intro hOff
  have hMem : x ∈ Gᶜ := hOff
  have hz : a x * p.1 x = (0 : ℂ) := hx.symm.trans (h0.trans rfl)
  simpa only [a, Set.indicator_of_mem hMem, one_mul] using hz

private theorem unitTorusFourier_smul (c : ℂ) (u : UnitTorusL2) (k : Grid 4) :
    unitTorusFourier (c • u) k = c * unitTorusFourier u k := by
  unfold unitTorusFourier
  rw [map_smul]
  rfl

private theorem unitTorusSmoothGraph_smul (c : ℂ) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)))
    (hCF : ContDiff ℝ ∞ (fun x => (c • F) (torusProjection4 1 x))) :
    unitTorusSmoothGraph (c • F) hCF = c • unitTorusSmoothGraph F hF := by
  have hFirst : (unitTorusSmoothGraph (c • F) hCF).1 = c • (unitTorusSmoothGraph F hF).1 := by
    change torusInitialDataL2 (c • F) = c • torusInitialDataL2 F
    rw [torusInitialDataL2, map_smul]
    rfl
  apply Prod.ext
  · exact hFirst
  · funext j
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    change unitTorusFourier ((unitTorusSmoothGraph (c • F) hCF).2 j) k =
      unitTorusFourier (c • (unitTorusSmoothGraph F hF).2 j) k
    rw [unitTorusSmoothGraph_mem (c • F) hCF j k, unitTorusFourier_smul,
      unitTorusSmoothGraph_mem F hF j k, hFirst, unitTorusFourier_smul]
    ring

theorem unitTorusH10_smul_mem (c : ℂ) {G : Set UnitTorus} {p : UnitTorusH1Ambient}
    (hp : p ∈ unitTorusH10 G) : c • p ∈ unitTorusH10 G := by
  let D : Set UnitTorusH1Ambient := {u | ∃ (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x))),
      tsupport (F : UnitTorus → ℂ) ⊆ G ∧ u = unitTorusSmoothGraph F hF}
  have hCont : Continuous (fun u : UnitTorusH1Ambient => c • u) := continuous_const.smul continuous_id
  have hClosed : IsClosed ((fun u : UnitTorusH1Ambient => c • u) ⁻¹' closure D) :=
    isClosed_closure.preimage hCont
  have hD : D ⊆ (fun u : UnitTorusH1Ambient => c • u) ⁻¹' closure D := by
    rintro p ⟨F,hF,hSupp,rfl⟩
    apply subset_closure
    have hCF : ContDiff ℝ ∞ (fun x => (c • F) (torusProjection4 1 x)) := by
      change ContDiff ℝ ∞ (fun x => c * F (torusProjection4 1 x))
      exact contDiff_const.mul hF
    refine ⟨c • F,hCF, ?_, (unitTorusSmoothGraph_smul c F hF hCF).symm⟩
    apply (closure_mono ?_).trans hSupp
    intro x hx
    by_contra hn
    exact hx (by simp [show F x = 0 from not_not.mp hn])
  exact closure_minimal hD hClosed hp

theorem graphScreenedEnergy_smul {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (c : ℂ) (p : UnitTorusH1Ambient) :
    graphScreenedEnergy m τ hm hτ U (c • p) = ‖c‖ ^ 2 * graphScreenedEnergy m τ hm hτ U p := by
  have hFree : graphFreeEnergy m (c • p) = ‖c‖ ^ 2 * graphFreeEnergy m p := by
    change m * ‖c • p.1‖ ^ 2 + (∑ j : Fin 4, ‖c • p.2 j‖ ^ 2) =
      ‖c‖ ^ 2 * (m * ‖p.1‖ ^ 2 + ∑ j : Fin 4, ‖p.2 j‖ ^ 2)
    simp only [norm_smul, mul_pow, ← Finset.mul_sum]
    ring
  let V := freeCorrection m τ hm hτ - U
  have hInner : (⟪c • p.1, V (c • p.1)⟫_ℂ).re = ‖c‖ ^ 2 * (⟪p.1, V p.1⟫_ℂ).re := by
    rw [map_smul, inner_smul_left, inner_smul_right]
    have h : conj c * (c * ⟪p.1,V p.1⟫_ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪p.1,V p.1⟫_ℂ := by
      rw [Complex.sq_norm, ← Complex.mul_conj]
      ring
    rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change graphFreeEnergy m (c • p) + (⟪c • p.1,V (c • p.1)⟫_ℂ).re =
    ‖c‖ ^ 2 * (graphFreeEnergy m p + (⟪p.1,V p.1⟫_ℂ).re)
  rw [hFree,hInner,mul_add]

private theorem unitTorusWeakGradientGraph_eq_zero {p : UnitTorusH1Ambient}
    (hp : p ∈ unitTorusWeakGradientGraph) (h0 : p.1 = 0) : p = 0 := by
  apply Prod.ext
  · exact h0
  · funext j
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    change unitTorusFourier (p.2 j) k = unitTorusFourier 0 k
    rw [hp j k, h0]
    simp [unitTorusFourier]

/-- Physical patch estimate on the full zero-extended form domain,
with localization and normalization derived from the Dirichlet graph. -/
theorem physicalScreeningAdvance_patch_gap {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (hc : Measurable c) (sample : Ω)
    (hWidth : 0 ≤ q.width) (hδ : 0 < q.delta) (hδSmall : 3 * q.delta ≤ 2)
    (hMarks : ∀ j, ((c sample).2 j).2 ≤ 1) {y : UnitTorus} {p : UnitTorusH1Ambient}
    (hp : p ∈ unitTorusH10 (Metric.closedBall y (q.width / 8)))
    (hBefore : (q.delta / q.radius ^ 2) * ‖p.1‖ ^ 2 ≤ graphScreenedEnergy m (q.radius ^ 2) hm
      (pow_pos q.radius_pos 2) (U.operator sample) p) :
    (4 * q.delta / q.radius ^ 2) * ‖p.1‖ ^ 2 ≤ graphScreenedEnergy m (q.radius ^ 2) hm
      (pow_pos q.radius_pos 2) ((U.advance m hm q c hc).operator sample) p := by
  let τ := q.radius ^ 2
  have hτ : 0 < τ := pow_pos q.radius_pos 2
  by_cases h0 : p.1 = 0
  · have hp0 := unitTorusWeakGradientGraph_eq_zero (unitTorusH10_subset_graph _ hp) h0
    rw [hp0]
    simp [graphScreenedEnergy, graphFreeEnergy]
  · let a : ℂ := ((‖p.1‖⁻¹ : ℝ) : ℂ)
    have hNorm : ‖a‖ * ‖p.1‖ = 1 := by
      have hPos := norm_pos_iff.mpr h0
      rw [show ‖a‖ = ‖p.1‖⁻¹ from by simp [a, abs_of_nonneg (inv_nonneg.mpr hPos.le)],
        inv_mul_cancel₀ hPos.ne']
    have hSq : ‖a‖ ^ 2 * ‖p.1‖ ^ 2 = 1 := by rw [← mul_pow, hNorm, one_pow]
    let v : unitTorusRayleighTest (Metric.closedBall y (q.width / 8)) :=
      ⟨a • p, unitTorusH10_smul_mem a hp, by change ‖a • p.1‖ = 1; rw [norm_smul, hNorm]⟩
    have hLoc : ∀ᵐ x ∂(volume : Measure UnitTorus), v.1.1 x ≠ 0 →
        x ∈ Metric.closedBall y (q.width / 8) :=
      (unitTorusH10_ae_eq_zero_off Metric.isClosed_closedBall.measurableSet v.2.1).mono
        (fun _ hx hne => not_not.mp (mt hx hne))
    have hBefore' : q.delta / τ ≤ graphScreenedEnergy m τ hm hτ (U.operator sample) v.1 := by
      change _ ≤ graphScreenedEnergy m τ hm hτ (U.operator sample) (a • p)
      rw [graphScreenedEnergy_smul]
      have h := mul_le_mul_of_nonneg_left hBefore (sq_nonneg ‖a‖)
      rw [mul_left_comm, hSq, mul_one] at h
      exact h
    have hAfter := physicalScreeningAdvance_unit_patch_gap m hm q U c hc sample hWidth hδ hδSmall hMarks v hLoc hBefore'
    change 4 * q.delta / τ ≤ graphScreenedEnergy m τ hm hτ ((U.advance m hm q c hc).operator sample) (a • p) at hAfter
    rw [graphScreenedEnergy_smul] at hAfter
    have h := mul_le_mul_of_nonneg_right hAfter (sq_nonneg ‖p.1‖)
    rw [mul_right_comm, hSq, one_mul] at h
    exact h

end FixedMass
