import FixedMass.ScreeningComparisonGeometry
import FixedMass.ScreeningComparisonForm
import FixedMass.ScreeningWeightCube

/-! Uniform comparison of screened resolvents under local agreement. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000

universe u

private theorem compare_sections_on_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (U V : ScreeningPotentialSection Ω) (sample sample' : Ω)
    {E : Set UnitTorus}
    (hAgree : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∈ E → V.value (sample',x) = U.value (sample,x))
    (χ : C(UnitTorus, ℂ)) (hχ : ∀ x ∉ E, χ x = 0) (f : UnitTorusL2) :
    V.operator sample' (torusMultiplication χ f) = U.operator sample (torusMultiplication χ f) := by
  apply Lp.ext
  filter_upwards [V.operator_coe sample' (torusMultiplication χ f),
    U.operator_coe sample (torusMultiplication χ f),torusMultiplication_coe χ f,hAgree] with x h₁ h₂ h₃ h'
  rw [h₁,h₂,h₃]
  by_cases hx : x ∈ E
  · rw [h' hx]
  · rw [hχ x hx,zero_mul,mul_zero,mul_zero]

private theorem screeningComparison_form_pos
    {Ω : Type*} [MeasurableSpace Ω] {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hδ : 0 < δ) (U : ScreeningPotentialSection Ω) (sample : Ω)
    (hGap : physicalScreeningGapAt m hm hr δ (U.operator sample)) (u : UnitTorusDomain) :
    ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (screeningComparisonPotential U sample r) u⟫_ℂ).re := by
  have h := screeningComparisonPotential_coercive hm hr hδ U sample hGap u
  have hPos := nonneg_of_mul_nonneg_right ((sq_nonneg ‖(u : UnitTorusL2)‖).trans h) (sq_pos_of_pos hr)
  have hr₂ : r ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hr.le hr₁ 2
  exact h.trans (mul_le_of_le_one_left hPos hr₂)

private theorem comparison_local_product (M F r d p q : ℝ) :
    2 * M * (F * r * d * q) * (F * r * d * p) =
      ((2 * M * F ^ 2) * r ^ 2 * d * p * q) * d := by ring

private theorem comparison_correction_product (N j r d p q : ℝ) (hr : r ≠ 0) :
    (N / r ^ 2) * d * (j * r ^ 2 * q) * (j * r ^ 2 * p) =
      (N * j ^ 2) * r ^ 2 * d * p * q := by
  field_simp [hr]
  ring

private theorem comparison_bound_collect (A B r d p q : ℝ) :
    A * r ^ 2 * d * p * q + B * r ^ 2 * d * p * q =
      (A + B) * r ^ 2 * d * p * q := by ring

/-- Local comparison for exponentially weighted sources and observations
supported on the plateau. The same weights control each screened solution. -/
theorem exists_screened_potential_comparison_weighted_and_freeCorrection {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ B γ κ C : ℝ, 0 ≤ B ∧ 0 < γ ∧ 0 < κ ∧ γ = κ / (48 * Real.pi) ∧ 0 ≤ C ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
        ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
        physicalScreeningGapAt m hm hr δ (U.operator sample) → ∀ (x : UnitTorus) (u : UnitTorusL2),
        let W := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
        ‖W (freeCorrection m (r ^ 2) hm (pow_pos hr 2) u)‖ ≤ (C / r ^ 2) * ‖W u‖) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω]
      {r R : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → r ≤ R / (32 * Real.pi) →
      ∀ (z x y : UnitTorus),
      dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ (U V : ScreeningPotentialSection Ω) (sample sample' : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      physicalScreeningGapAt m hm hr δ (V.operator sample') →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∈ Metric.closedBall z R →
        V.value (sample',t) = U.value (sample,t)) →
      ∀ f g : UnitTorusL2,
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → f t = 0) →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → g t = 0) →
      let S := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
      let T := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (V.operator sample')
      let Wp := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight y r κ))
      let Wq := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
      (∀ u, ‖Wp (S u)‖ ≤ (2 / δ) * r ^ 2 * ‖Wp u‖) ∧
      (∀ u, ‖Wq (T u)‖ ≤ (2 / δ) * r ^ 2 * ‖Wq u‖) ∧
      ‖⟪g,S f - T f⟫_ℂ‖ ≤ B * r ^ 2 * Real.exp (-γ * (R / r)) * ‖Wp f‖ * ‖Wq g‖) := by
  obtain ⟨K,hK,hCutoffs⟩ := exists_screeningComparisonCutoffs
  obtain ⟨β,C,hβ,hC,hCorrection⟩ := exists_norm_freeCorrection_exponential_weight_le hm
  obtain ⟨N,hN,hCommNonlocal⟩ := exists_norm_inner_freeCorrection_cutoff_commutator_le hm
  obtain ⟨κ,hκ,hSolve⟩ := exists_physicalScreenedInverse_radial_weight_bound hm hδ hβ
  let j := 2 / δ
  let F := Real.sqrt (3 + 4 * K ^ 2) * ((1 + C) * j + 1)
  let M := 2 * Real.sqrt (1 + 2 * K ^ 2)
  let B := 2 * M * F ^ 2 + N * j ^ 2
  let γ := κ / (48 * Real.pi)
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨B,γ,κ,C,by dsimp only [B]; positivity,by dsimp only [γ]; positivity,hκ,rfl,hC,?_,?_⟩
  · intro Ω _ r hr hr₁ hStep U sample hGap x u
    exact hCorrection hr hr₁ hStep _ (fun z w ↦
      (le_abs_self _).trans ((hSolve hr hr₁ hStep U sample hGap x).1 z w)) u
  intro Ω _ r R hr hr₁ hStep hrR z x y hx hy U V sample sample' hGapU hGapV hAgree f g hf hg
  dsimp only
  have hπ : 0 < Real.pi := Real.pi_pos
  have hScale : 0 < 32 * Real.pi := by positivity
  have hR : 0 < R := (div_pos_iff_of_pos_right hScale).mp (hr.trans_le hrR)
  have hRr : r ≤ R := hrR.trans (div_le_self hR.le (by linarith only [Real.two_le_pi]))
  obtain ⟨G⟩ := hCutoffs z hr hRr
  let E := Metric.closedBall z R \ Metric.closedBall z (R / (8 * Real.pi))
  have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  let p := screeningDistanceWeight y r κ
  let q := screeningDistanceWeight x r κ
  let a := γ * (R / r)
  let Wp := torusMultiplication (unitTorusExponentialWeight p)
  let Wq := torusMultiplication (unitTorusExponentialWeight q)
  have ha : 0 ≤ a := by dsimp only [a,γ]; positivity
  have hFix (k : UnitTorusL2)
      (hk : ∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → k t = 0) :
      torusMultiplication G.cutoff k = k := by
    apply torusMultiplication_eq_self_of_support
    filter_upwards [hk] with t ht ht'
    exact ht (fun h => ht' (G.cutoff_one t h))
  have hSepar (c t : UnitTorus) (hc : dist c z ≤ R / (32 * Real.pi))
      (ht : t ∉ Metric.closedBall z (R / (8 * Real.pi))) : a ≤ screeningDistanceWeight c r κ t := by
    have hDist := dist_triangle t c z
    have ht' : R / (8 * Real.pi) < dist t z := lt_of_not_ge (fun h => ht (Metric.mem_closedBall.mpr h))
    have hNear : R / (32 * Real.pi) ≤ dist t c := by
      rw [show R / (8 * Real.pi) = 4 * (R / (32 * Real.pi)) by ring] at ht'
      linarith only [hDist,ht',hc,show 0 ≤ R / (32 * Real.pi) by positivity]
    have hA := (screeningDistanceWeight_bounds c t hr hr₁ hκ.le).1
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNear (show (0 : ℝ) ≤ 2 / 3 by norm_num))
      (div_nonneg hκ.le hr.le)
    have hSep : a ≤ (κ / r) * (2 * dist t c / 3) := by
      convert h using 1 <;> (dsimp only [a,γ]; ring)
    exact hSep.trans hA
  have hOrigin (c t : UnitTorus) : 0 ≤ screeningDistanceWeight c r κ t :=
    (by positivity : 0 ≤ (κ / r) * (2 * dist t c / 3)).trans (screeningDistanceWeight_bounds c t hr hr₁ hκ.le).1
  have hCut (t w : UnitTorus) (hDifferent : G.cutoff t ≠ G.cutoff w) : a ≤ q t + p w := by
    by_cases ht : t ∈ Metric.closedBall z (R / (8 * Real.pi))
    · have hw : w ∉ Metric.closedBall z (R / (8 * Real.pi)) :=
        fun hw => hDifferent ((G.cutoff_one t ht).trans (G.cutoff_one w hw).symm)
      exact (hSepar y w hy hw).trans (le_add_of_nonneg_left (hOrigin x t))
    · exact (hSepar x t hx ht).trans (le_add_of_nonneg_right (hOrigin y w))
  have hAnnulusBall (t : UnitTorus) (ht : t ∉ Metric.closedBall z R) : G.annulus t = 0 :=
    (G.annulus_zero t (fun h => ht h.1)).1
  have hCutAgree := compare_sections_on_cutoff U V sample sample' hAgree G.cutoff G.cutoff_zero
  have hAnnAgree := compare_sections_on_cutoff U V sample sample' hAgree G.annulus hAnnulusBall
  obtain ⟨u,v,hu,hv,huEq,hvEq,hCompare⟩ :=
    screening_inner_difference_eq_cutoff_commutators hm hr hδ U V sample sample' hGapU hGapV
      G.cutoff G.cutoff_smooth G.cutoff_real hCutAgree f g (hFix f hf) (hFix g hg)
  let A := boundedPerturbedDomainOperator m (screeningComparisonPotential U sample r)
  let A' := boundedPerturbedDomainOperator m (screeningComparisonPotential V sample' r)
  have hFormAgree : shiftedFormNorm A' (unitDomainCutoff G.annulus G.annulus_smooth v) =
      shiftedFormNorm A (unitDomainCutoff G.annulus G.annulus_smooth v) := by
    apply shiftedFormNorm_eq_of_cutoff_potentials_agree
    intro t
    simp only [screeningComparisonPotential, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, hAnnAgree]
  have hMultiplier (w : UnitTorusDomain) :
      shiftedFormNorm A (unitDomainCutoff G.cutoff G.cutoff_smooth w) ≤ M * shiftedFormNorm A w :=
    scaled_physical_shiftedFormNorm_cutoff_le m _ (screeningComparisonPotential_inner_symmetric U sample r)
      (screeningComparisonPotential_commutes U sample r) G.cutoff G.cutoff_smooth G.cutoff_real
      G.cutoff_le_one hr hK G.cutoff_jet_bound (screeningComparisonPotential_coercive hm hr hδ U sample hGapU) w
  have hDifferential := norm_inner_cutoffCommutator_annular_le m (screeningComparisonPotential U sample r)
    G.cutoff G.annulus G.annulus G.cutoff_smooth G.annulus_smooth G.annulus_smooth G.annulus_real G.cutoff_real
    (screeningComparisonPotential_inner_symmetric U sample r)
    (screeningComparisonPotential_commutes U sample r G.cutoff)
    (fun i t ht => ⟨(G.annulus_plateau i t ht).1,G.annulus_plateau i t ht⟩)
    (screeningComparison_form_pos hm hr hr₁ hδ U sample hGapU) hMultiplier u v
  have hGainU := hSolve hr hr₁ hStep U sample hGapU y
  have hGainV := hSolve hr hr₁ hStep V sample' hGapV x
  refine ⟨hGainU.2,hGainV.2,?_⟩
  have huW : ‖Wp (u : UnitTorusL2)‖ ≤ (j * r ^ 2) * ‖Wp f‖ := by rw [hu]; exact hGainU.2 f
  have hvW : ‖Wq (v : UnitTorusL2)‖ ≤ (j * r ^ 2) * ‖Wq g‖ := by rw [hv]; exact hGainV.2 g
  have hFbound (τ : C(UnitTorus, ℝ)) (H : ScreeningPotentialSection Ω) (s : Ω)
      (hG : physicalScreeningGapAt m hm hr δ (H.operator s))
      (k : UnitTorusL2) (w : UnitTorusDomain)
      (hEq : screenedOperator m (r ^ 2) hm (pow_pos hr 2) (H.operator s) w = k)
      (hSmall : ∀ t w, |τ t - τ w| ≤ β * (dist t w / r))
      (hSupp : ∀ t ∈ E, a ≤ τ t)
      (hw : ‖torusMultiplication (unitTorusExponentialWeight τ) (w : UnitTorusL2)‖ ≤
        (j * r ^ 2) * ‖torusMultiplication (unitTorusExponentialWeight τ) k‖) :
      shiftedFormNorm (boundedPerturbedDomainOperator m (screeningComparisonPotential H s r))
        (unitDomainCutoff G.annulus G.annulus_smooth w) ≤ F * r * Real.exp (-a) * ‖torusMultiplication (unitTorusExponentialWeight τ) k‖ := by
    have hL := hCorrection hr hr₁ hStep τ (fun t w => (le_abs_self _).trans (hSmall t w)) (w : UnitTorusL2)
    have h := screening_localized_weighted_form_le hm hr hδ hK hC H s hG τ G.annulus G.annulus_smooth
      G.annulus_real G.annulus_le_one G.annulus_jet_bound hE hSupp G.annulus_zero k w hEq hL
    have hBound := add_le_add (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1 + C))
      (le_refl (r ^ 2 * ‖torusMultiplication (unitTorusExponentialWeight τ) k‖))
    apply le_of_mul_le_mul_left _ hr
    refine (h.trans (mul_le_mul_of_nonneg_left hBound (by positivity))).trans_eq ?_
    dsimp only [F]
    ring
  let e := unitDomainCutoff G.annulus G.annulus_smooth
  let F₁ := shiftedFormNorm A (e u)
  let F₂ := shiftedFormNorm A' (e v)
  let l₁ := F * r * Real.exp (-a) * ‖Wp f‖
  let l₂ := F * r * Real.exp (-a) * ‖Wq g‖
  have hFu : F₁ ≤ l₁ := hFbound p U sample hGapU f u huEq hGainU.1
    (fun t ht => hSepar y t hy ht.2) huW
  have hFv : F₂ ≤ l₂ := hFbound q V sample' hGapV g v hvEq hGainV.1
    (fun t ht => hSepar x t hx ht.2) hvW
  have hE₁ : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  dsimp only at hDifferential
  rw [← hFormAgree] at hDifferential
  change ‖⟪(v : UnitTorusL2),cutoffCommutator m G.cutoff G.cutoff_smooth u⟫_ℂ‖ ≤
    2 * M * F₂ * F₁ at hDifferential
  have hF₁ : 0 ≤ F₁ := shiftedFormNorm_nonneg A (e u)
  have hL₂ : 0 ≤ 2 * M * l₂ :=
    mul_nonneg (mul_nonneg zero_le_two hM)
      (mul_nonneg (mul_nonneg (mul_nonneg hF hr.le) (Real.exp_pos _).le) (norm_nonneg (Wq g)))
  have hD₁ : ‖⟪(v : UnitTorusL2),cutoffCommutator m G.cutoff G.cutoff_smooth u⟫_ℂ‖ ≤
      (2 * M * F ^ 2) * r ^ 2 * Real.exp (-a) * ‖Wp f‖ * ‖Wq g‖ := by
    refine hDifferential.trans ?_
    have h : 2 * M * F₂ * F₁ ≤ 2 * M * l₂ * l₁ := mul_le_mul
      (mul_le_mul_of_nonneg_left hFv (mul_nonneg zero_le_two hM)) hFu hF₁ hL₂
    refine h.trans ?_
    change 2 * M * (F * r * Real.exp (-a) * ‖Wq g‖) * (F * r * Real.exp (-a) * ‖Wp f‖) ≤ _
    rw [comparison_local_product M F r (Real.exp (-a)) ‖Wp f‖ ‖Wq g‖]
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg F)) (sq_nonneg r))
        (Real.exp_pos _).le) (norm_nonneg (Wp f))) (norm_nonneg (Wq g))) hE₁
  let L := freeCorrection m (r ^ 2) hm (pow_pos hr 2)
  let S := torusMultiplication G.cutoff
  have hD₂ : ‖⟪(v : UnitTorusL2),L (S (u : UnitTorusL2)) - S (L (u : UnitTorusL2))⟫_ℂ‖ ≤
      (N * j ^ 2) * r ^ 2 * Real.exp (-a) * ‖Wp f‖ * ‖Wq g‖ := by
    have h := hCommNonlocal hr hr₁ hStep G.cutoff G.cutoff_real G.cutoff_le_one
      q p a hCut (u : UnitTorusL2) (v : UnitTorusL2)
    have h₀ : 0 ≤ (N / r ^ 2) * Real.exp (-a) :=
      mul_nonneg (div_nonneg hN (sq_nonneg r)) (Real.exp_pos _).le
    have h₁ : 0 ≤ (N / r ^ 2) * Real.exp (-a) * (j * r ^ 2 * ‖Wq g‖) :=
      mul_nonneg h₀ (mul_nonneg (mul_nonneg hj (sq_nonneg r)) (norm_nonneg (Wq g)))
    have h₂ : (N / r ^ 2) * Real.exp (-a) * ‖Wq (v : UnitTorusL2)‖ * ‖Wp (u : UnitTorusL2)‖ ≤
        (N / r ^ 2) * Real.exp (-a) * (j * r ^ 2 * ‖Wq g‖) * (j * r ^ 2 * ‖Wp f‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hvW h₀) huW (norm_nonneg (Wp (u : UnitTorusL2))) h₁
    exact h.trans (h₂.trans_eq (comparison_correction_product N j r (Real.exp (-a)) ‖Wp f‖ ‖Wq g‖ hr.ne'))
  rw [hCompare,neg_mul]
  exact (norm_add_le _ _).trans ((add_le_add hD₁ hD₂).trans_eq
    (comparison_bound_collect (2 * M * F ^ 2) (N * j ^ 2) r (Real.exp (-a)) ‖Wp f‖ ‖Wq g‖))

theorem exists_screened_potential_comparison_weighted {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ B γ κ : ℝ, 0 ≤ B ∧ 0 < γ ∧ 0 < κ ∧ γ = κ / (48 * Real.pi) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r R : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → r ≤ R / (32 * Real.pi) →
      ∀ (z x y : UnitTorus),
      dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ (U V : ScreeningPotentialSection Ω) (sample sample' : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      physicalScreeningGapAt m hm hr δ (V.operator sample') →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∈ Metric.closedBall z R →
        V.value (sample',t) = U.value (sample,t)) →
      ∀ f g : UnitTorusL2,
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → f t = 0) →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → g t = 0) →
      let S := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
      let T := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (V.operator sample')
      let Wp := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight y r κ))
      let Wq := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
      (∀ u, ‖Wp (S u)‖ ≤ (2 / δ) * r ^ 2 * ‖Wp u‖) ∧
      (∀ u, ‖Wq (T u)‖ ≤ (2 / δ) * r ^ 2 * ‖Wq u‖) ∧
      ‖⟪g,S f - T f⟫_ℂ‖ ≤ B * r ^ 2 * Real.exp (-γ * (R / r)) * ‖Wp f‖ * ‖Wq g‖ := by
  obtain ⟨B,γ,κ,C,hB,hγ,hκ,hγκ,hC,hCorrection,hCompare⟩ :=
    exists_screened_potential_comparison_weighted_and_freeCorrection hm hδ
  exact ⟨B,γ,κ,hB,hγ,hκ,hγκ,hCompare⟩

/-- Local agreement of the physical potentials yields an exponentially
small difference in the screened resolvents, uniformly in both potentials. -/
theorem exists_screened_potential_comparison {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r R : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → r ≤ R / (32 * Real.pi) →
      ∀ (z x y : UnitTorus),
      dist x z ≤ R / (32 * Real.pi) → dist y z ≤ R / (32 * Real.pi) →
      ∀ (U V : ScreeningPotentialSection Ω) (sample sample' : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      physicalScreeningGapAt m hm hr δ (V.operator sample') →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∈ Metric.closedBall z R →
        V.value (sample',t) = U.value (sample,t)) →
      ∀ f g : UnitTorusL2,
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall y r → f t = 0) →
      (∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall x r → g t = 0) →
      let S := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
      let T := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (V.operator sample')
      ‖⟪g,S f - T f⟫_ℂ‖ ≤ B * r ^ 2 * Real.exp (-γ * (R / r)) * ‖f‖ * ‖g‖ := by
  obtain ⟨B,γ,κ,hB,hγ,hκ,_,hCompare⟩ := exists_screened_potential_comparison_weighted hm hδ
  let b := κ * (1 + 2 * Real.pi)
  refine ⟨B * Real.exp b ^ 2,γ,by positivity,hγ,?_⟩
  intro Ω _ r R hr hr₁ hStep hrR z x y hx hy U V sample sample' hGapU hGapV hAgree f g hf hg
  dsimp only
  have hR : 0 < R := (div_pos_iff_of_pos_right (by positivity : 0 < 32 * Real.pi)).mp (hr.trans_le hrR)
  have hSupp (c : UnitTorus) (hc : dist c z ≤ R / (32 * Real.pi)) (k : UnitTorusL2)
      (hk : ∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall c r → k t = 0) :
      ∀ᵐ t ∂(volume : Measure UnitTorus), t ∉ Metric.closedBall z (R / (8 * Real.pi)) → k t = 0 := by
    refine hk.mono fun t ht hOutside => ht ?_
    intro hBall
    apply hOutside
    apply Metric.mem_closedBall.mpr
    have hDist := (dist_triangle t c z).trans (add_le_add (Metric.mem_closedBall.mp hBall) hc)
    refine hDist.trans ?_
    rw [show R / (8 * Real.pi) = 4 * (R / (32 * Real.pi)) by ring]
    linarith only [hrR,show 0 ≤ R / (32 * Real.pi) by positivity]
  have hSource (c t : UnitTorus) (ht : t ∈ Metric.closedBall c r) : screeningDistanceWeight c r κ t ≤ b := by
    refine (screeningDistanceWeight_bounds c t hr hr₁ hκ.le).2.trans ?_
    have h := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp ht) (show 0 ≤ 2 * Real.pi by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add_left h r) (div_nonneg hκ.le hr.le)).trans_eq ?_
    dsimp only [b]
    field_simp [hr.ne']
    ring
  have hWp := norm_exponentialWeight_source_le (screeningDistanceWeight y r κ) (hSource y) f hf
  have hWq := norm_exponentialWeight_source_le (screeningDistanceWeight x r κ) (hSource x) g hg
  have h := (hCompare hr hr₁ hStep hrR z x y hx hy U V sample sample' hGapU hGapV hAgree
    f g (hSupp y hy f hf) (hSupp x hx g hg)).2.2
  have hCoef : 0 ≤ B * r ^ 2 * Real.exp (-γ * (R / r)) :=
    mul_nonneg (mul_nonneg hB (sq_nonneg r)) (Real.exp_pos _).le
  have hF : 0 ≤ Real.exp b * ‖f‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hWp hCoef) hWq
    (norm_nonneg _) (mul_nonneg hCoef hF)).trans_eq ?_)
  ring

end FixedMass
