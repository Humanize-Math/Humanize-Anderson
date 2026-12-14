import PAM4D.TaggedEntry
import PAM4D.RelativeArityTransport

/-!
# Physical norm of the leading third-cumulant profile

Each attachment leaves a single free displacement. Smoothing all six
endpoints is represented by convolution with the actual relative heat
density on the five remaining coordinates.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private def thirdEndpointCoordinates (d : PAMTorus L) (q : Fin 3) (flip : Bool) :
    Fin 6 → PAMTorus L :=
  let u := thirdProfilePlacement d q flip
  ![(u 0).1, (u 0).2, (u 1).1, (u 1).2, (u 2).1, (u 2).2]

/-- Anchored coordinates with the same endpoint order as the connector
mass calculation. -/
def taggedThirdRelativePlacement (d : PAMTorus L) (q : Fin 3) (flip : Bool) :
    Fin 5 → PAMTorus L :=
  fun j ↦ thirdEndpointCoordinates d q flip j.succ - thirdEndpointCoordinates d q flip 0

omit [Fact (0 < L)] in
private theorem thirdEndpointCoordinates_values (d : PAMTorus L) (q : Fin 3) (flip : Bool) (i : Fin 6) :
    thirdEndpointCoordinates d q flip i = 0 ∨ thirdEndpointCoordinates d q flip i = d := by
  fin_cases q <;> cases flip <;> fin_cases i <;> simp [thirdEndpointCoordinates, thirdProfilePlacement]

omit [Fact (0 < L)] in
private theorem taggedThirdRelativePlacement_measurable (q : Fin 3) (flip : Bool) :
    Measurable (fun d : PAMTorus L ↦ taggedThirdRelativePlacement d q flip) := by
  apply measurable_pi_lambda
  intro j
  fin_cases q <;> cases flip <;> fin_cases j <;> simp [taggedThirdRelativePlacement,
    thirdEndpointCoordinates, thirdProfilePlacement, measurable_id, measurable_const] <;>
    first | exact measurable_id | exact measurable_id.neg

omit [Fact (0 < L)] in
private theorem taggedThirdRelativePlacement_diameter (d : PAMTorus L) (q : Fin 3) (flip : Bool) :
    uvVertexDiameter (Fin.cons (α := fun _ ↦ PAMTorus L) 0 (taggedThirdRelativePlacement d q flip)) ≤ dist d 0 := by
  let u := thirdEndpointCoordinates d q flip
  have he (j : Fin 6) : (Fin.cons (α := fun _ ↦ PAMTorus L) 0
      (taggedThirdRelativePlacement d q flip)) j = u j - u 0 := by
    refine Fin.cases ?_ (fun _ ↦ ?_) j
    · simp
    · rfl
  apply Finset.sup'_le
  intro ij _
  rw [he, he, dist_eq_norm, show u ij.1 - u 0 - (u ij.2 - u 0) = u ij.1 - u ij.2 by abel,
    ← dist_eq_norm]
  obtain h₁ | h₁ := thirdEndpointCoordinates_values d q flip ij.1 <;>
    obtain h₂ | h₂ := thirdEndpointCoordinates_values d q flip ij.2 <;>
    simp only [u, h₁, h₂, dist_self, dist_nonneg, dist_comm (0 : PAMTorus L) d, le_refl]

theorem taggedThirdRelativePlacement_weight {r : ℝ} (hr : 0 < r) (P : ℕ)
    (d : PAMTorus L) (q : Fin 3) (flip : Bool) :
    uvScaledExteriorWeight r P (taggedThirdRelativePlacement d q flip) ≤ uvScaledRelativeWeight r P d := by
  unfold uvScaledExteriorWeight uvScaledRelativeWeight
  exact pow_le_pow_left₀ (by linarith [div_nonneg (uvVertexDiameter_nonneg
    (Fin.cons 0 (taggedThirdRelativePlacement d q flip))) hr.le]) (add_le_add_left
    (div_le_div_of_nonneg_right (taggedThirdRelativePlacement_diameter d q flip) hr.le) 1) P

/-- Relative density of a single attachment after endpoint smoothing. -/
def taggedThirdSmoothedPlacement (L s : ℝ) [Fact (0 < L)] (K : PAMTorus L → ℝ)
    (q : Fin 3) (flip : Bool) (z : Fin 5 → PAMTorus L) : ℝ :=
  ∫ d, compactDiagonalProfile4 L s (z - taggedThirdRelativePlacement d q flip) * K d

private theorem taggedThirdSmoothedPlacement_nonneg {s : ℝ} {K : PAMTorus L → ℝ}
    (hK : ∀ d, 0 ≤ K d) (q : Fin 3) (flip : Bool) (z : Fin 5 → PAMTorus L) :
    0 ≤ taggedThirdSmoothedPlacement L s K q flip z :=
  integral_nonneg (fun d ↦ mul_nonneg (compactDiagonalProfile4_nonneg L s _) (hK d))

/-- The spatial norm of a single attachment is bounded by the product of
the relative Gaussian weight and the one-displacement weight. -/
theorem taggedThirdSmoothedPlacement_weighted {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (P : ℕ)
    {K : PAMTorus L → ℝ} (hK : Integrable K) (hK₀ : ∀ d, 0 ≤ K d)
    (hKW : Integrable (fun d ↦ uvScaledRelativeWeight r P d * K d)) (q : Fin 3) (flip : Bool) :
    (∫ z, uvScaledExteriorWeight r P z * taggedThirdSmoothedPlacement L s K q flip z) ≤
      (∫ z : Fin 5 → PAMTorus L, uvScaledExteriorWeight r P z * compactDiagonalProfile4 L s z) *
        ∫ d, uvScaledRelativeWeight r P d * K d := by
  let Z := Fin 5 → PAMTorus L
  let μ : Measure Z := volume
  let ν : Measure (PAMTorus L) := volume
  let w := uvScaledExteriorWeight (n := 5) (L := L) r P
  let W := uvScaledRelativeWeight (L := L) r P
  let g := compactDiagonalProfile4 (n := 5) L s
  let a := fun d : PAMTorus L ↦ taggedThirdRelativePlacement d q flip
  let F (p : Z × PAMTorus L) := w p.1 * (g (p.1 - a p.2) * K p.2)
  have hw (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z)
  have hg (z : Z) : 0 ≤ g z := compactDiagonalProfile4_nonneg L s z
  have hwM : Measurable w := (uvScaledExteriorWeight_continuous r P L).measurable
  have hgM : Measurable g := compactDiagonalProfile4_measurable L s
  have haM : Measurable a := taggedThirdRelativePlacement_measurable q flip
  obtain ⟨B, hB⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := 5) r P L)).bddAbove
  obtain ⟨D, hD⟩ := compactDiagonalProfile4_bounded (n := 5) L hs
  have hD' (x : Z) : g x ≤ D := by
    simpa only [g, Complex.norm_real, Real.norm_of_nonneg (compactDiagonalProfile4_nonneg L s x)] using hD x
  have hB₀ : 0 ≤ B := (hw 0).trans (hB (mem_range_self 0))
  have hFI : Integrable F (μ.prod ν) := by
    have hI : Integrable (fun p : Z × PAMTorus L ↦ (B * D) * K p.2) (μ.prod ν) := by
      simpa only [one_mul] using
        (((integrable_const (1 : ℝ)).mul_prod hK).const_mul (B * D))
    have hKA : AEStronglyMeasurable (fun p : Z × PAMTorus L ↦ K p.2) (μ.prod ν) :=
      ((integrable_const (1 : ℝ)).mul_prod hK).aestronglyMeasurable.congr
        (.of_forall fun _ ↦ one_mul _)
    refine hI.mono' ((hwM.comp measurable_fst).aestronglyMeasurable.mul
      ((hgM.comp (measurable_fst.sub (haM.comp measurable_snd))).aestronglyMeasurable.mul hKA))
      (.of_forall fun p ↦ ?_)
    change ‖F p‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ F p from mul_nonneg (hw _) (mul_nonneg (hg _) (hK₀ _)))]
    dsimp [F]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hB (mem_range_self p.1))
      (hD' _) (hg _) hB₀) (hK₀ _)
  have hWeightedInt (b : Z) : Integrable (fun z ↦ w (z + b) * g z) μ := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound
      ((hwM.comp (measurable_id.add measurable_const)).mul hgM).aestronglyMeasurable
      (B * D) (.of_forall fun z ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (hw _) (hg _))]
    exact mul_le_mul (hB (mem_range_self _)) (hD' _) (hg _) hB₀
  have hWeightedBase : Integrable (fun z ↦ w z * g z) μ := by
    simpa only [add_zero] using hWeightedInt 0
  have hMass (d : PAMTorus L) :
      (∫ z, F (z, d) ∂μ) ≤ (∫ z, w z * g z ∂μ) * (W d * K d) := by
    have hMP : MeasurePreserving (MeasurableEquiv.addLeft (a d)) μ μ :=
      volume_preserving_pi fun j ↦ measurePreserving_add_left volume (a d j)
    have he := hMP.integral_comp' (fun z ↦ F (z, d))
    change (∫ z, w (a d + z) * (g (a d + z - a d) * K d) ∂μ) = ∫ z, F (z, d) ∂μ at he
    rw [← he, ← integral_mul_const]
    simp only [add_comm (a d), add_sub_cancel_right]
    refine integral_mono (by simpa only [mul_assoc] using (hWeightedInt (a d)).mul_const (K d))
      (hWeightedBase.mul_const _) fun z ↦ ?_
    have h := (uvScaledExteriorWeight_add hr P z (a d)).trans
      (mul_le_mul_of_nonneg_left (taggedThirdRelativePlacement_weight hr P d q flip) (hw z))
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg (hg _) (hK₀ _))).trans_eq (by ring)
  calc
    _ = ∫ z, ∫ d, F (z, d) ∂ν ∂μ := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ (integral_const_mul (μ := ν) (w z) (fun d ↦ g (z - a d) * K d)).symm
    _ = ∫ d, ∫ z, F (z, d) ∂μ ∂ν := integral_integral_swap hFI
    _ ≤ (∫ d, (∫ z, w z * g z ∂μ) * (W d * K d) ∂ν) :=
      integral_mono hFI.integral_prod_right (hKW.const_mul _) hMass
    _ = _ := integral_const_mul _ _

private theorem weightedTorusFunction_integrable {r : ℝ} (hr : 0 < r) (P : ℕ)
    {K : PAMTorus L → ℝ} (hK : Integrable K) (hK₀ : ∀ x, 0 ≤ K x) :
    Integrable (fun x ↦ uvScaledRelativeWeight r P x * K x) := by
  have hw (x : PAMTorus L) : 0 ≤ uvScaledRelativeWeight r P x :=
    zero_le_one.trans (uvScaledRelativeWeight_one_le hr P x)
  have hwM := (uvScaledRelativeWeight_continuous r P L).measurable
  obtain ⟨B, hB⟩ := (isCompact_range (uvScaledRelativeWeight_continuous r P L)).bddAbove
  apply (hK.const_mul B).mono' (hwM.aestronglyMeasurable.mul hK.aestronglyMeasurable)
  exact .of_forall fun x ↦ by
    change ‖uvScaledRelativeWeight r P x * K x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hw _) (hK₀ _))]
    exact mul_le_mul_of_nonneg_right (hB (mem_range_self x)) (hK₀ _)

private theorem compactTorusHeat4_integrable_positive (L : ℝ) [Fact (0 < L)] {t : ℝ} (ht : 0 < t) :
    Integrable (compactTorusHeat4 L t) := by
  obtain ⟨B, _, hB⟩ := periodHeat4Real_uniform
  refine memLp_one_iff_integrable.mp (MemLp.of_bound
    (compactTorusHeat4_measurable L t).aestronglyMeasurable (B * (t⁻¹ ^ 2 + L⁻¹ ^ 4))
    (.of_forall fun x ↦ ?_))
  rw [Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L t x from periodHeat4Real_nonneg _ _ _)]
  exact hB (show 0 < L from Fact.out) ht _

private theorem taggedFreePropagator4_nonneg (L s : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    0 ≤ taggedFreePropagator4 L s x := integral_nonneg fun _ ↦ periodHeat4Real_nonneg _ _ _

/-- The ultraviolet free propagator has weighted mass of order the
square of the radius, uniformly in the period. -/
theorem taggedFreePropagator4_weighted (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 0 < r →
      (∫ x, uvScaledRelativeWeight r P x * taggedFreePropagator4 L (r ^ 2) x) ≤ C * r ^ 2 := by
  obtain ⟨D, hD, hBound⟩ := compactTorusHeat4_scaled_weighted P
  let C := D * (2 : ℝ) ^ P
  have hC : 0 ≤ C := mul_nonneg hD (by positivity)
  refine ⟨C, hC, ?_⟩
  intro L r hL hr
  let w := uvScaledRelativeWeight (L := L) r P
  let K := taggedFreePropagator4 L (r ^ 2)
  let μ : Measure ℝ := volume.restrict (Ioc 0 (r ^ 2))
  let F (p : PAMTorus L × ℝ) := ENNReal.ofReal (w p.1 * compactTorusHeat4 L p.2 p.1)
  have hw (x : PAMTorus L) : 0 ≤ w x := zero_le_one.trans (uvScaledRelativeWeight_one_le hr P x)
  have hK₀ (x : PAMTorus L) : 0 ≤ K x := taggedFreePropagator4_nonneg L _ x
  have hIW := weightedTorusFunction_integrable hr P (taggedFreePropagator4_integrable L (r ^ 2)) hK₀
  have hFM : Measurable F :=
    (((uvScaledRelativeWeight_continuous r P L).measurable.comp measurable_fst).mul
      ((compactTorusHeat4_joint_measurable L).comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  have hDom (x : PAMTorus L) : ENNReal.ofReal (w x * K x) ≤ ∫⁻ v, F (x, v) ∂μ := by
    rw [ENNReal.ofReal_mul (hw x)]
    have h := integral_eq_lintegral_of_nonneg_ae (μ := μ)
      (.of_forall fun v ↦ (show 0 ≤ compactTorusHeat4 L v x from periodHeat4Real_nonneg _ _ _))
      (((compactTorusHeat4_joint_measurable L).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (μ := μ))
    change K x = _ at h
    rw [h]
    have hs (v : ℝ) : F (x, v) = ENNReal.ofReal (w x) * ENNReal.ofReal (compactTorusHeat4 L v x) :=
      ENNReal.ofReal_mul (hw x)
    simp_rw [hs]
    have hMeas : Measurable (fun v : ℝ ↦ ENNReal.ofReal (compactTorusHeat4 L v x)) :=
      ((compactTorusHeat4_joint_measurable L).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [lintegral_const_mul _ hMeas]
    exact mul_le_mul_left' ENNReal.ofReal_toReal_le _
  have hV (v : ℝ) (hv : v ∈ Ioc 0 (r ^ 2)) :
      (∫⁻ x, F (x, v)) ≤ ENNReal.ofReal C := by
    have hi := weightedTorusFunction_integrable hr P (compactTorusHeat4_integrable_positive L hv.1)
      (fun x ↦ periodHeat4Real_nonneg L v (torusRepresentative4 L x))
    change (∫⁻ x, ENNReal.ofReal (w x * compactTorusHeat4 L v x)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦
      mul_nonneg (hw x) (periodHeat4Real_nonneg _ _ _))]
    apply ENNReal.ofReal_le_ofReal
    refine (hBound (L := L) hr hv.1).trans (mul_le_mul_of_nonneg_left ?_ hD)
    apply pow_le_pow_left₀ (by positivity)
    have hsqrt : Real.sqrt v / r ≤ 1 := (div_le_iff₀ hr).mpr (by
      rw [one_mul, ← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt hv.2)
    linarith
  have hMass : (∫⁻ x, ENNReal.ofReal (w x * K x)) ≤ ENNReal.ofReal (C * r ^ 2) := by
    apply (lintegral_mono hDom).trans
    rw [lintegral_lintegral_swap hFM.aemeasurable]
    change (∫⁻ v in Ioc 0 (r ^ 2), ∫⁻ x, F (x, v)) ≤ _
    refine (setLIntegral_mono' measurableSet_Ioc hV).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hC]
  rw [← ofReal_integral_eq_lintegral_ofReal hIW (.of_forall fun x ↦ mul_nonneg (hw x) (hK₀ x))] at hMass
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _)) |>.mp hMass

/-- Both placements of the third-cumulant profile and of its raw
connector derivative have uniformly bounded scaled spatial norms. -/
theorem taggedThirdSmoothedProfile_weighted (P : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℝ} [Fact (0 < L)], 0 < r →
      ∀ (q : Fin 3) (flip : Bool),
        let w := uvScaledExteriorWeight (n := 5) (L := L) r P
        let K := taggedFreePropagator4 L (r ^ 2)
        let H := fun x ↦ 2 * r ^ 2 * compactTorusHeat4 L (r ^ 2) x
        (∫ z, w z * taggedThirdSmoothedPlacement L (δ * r ^ 2) K q flip z) +
          (∫ z, w z * taggedThirdSmoothedPlacement L (δ * r ^ 2) H q flip z) ≤ C * r ^ 2 := by
  obtain ⟨A, hA, hFree⟩ := taggedFreePropagator4_weighted P
  obtain ⟨D, hD, hHeat⟩ := compactTorusHeat4_scaled_weighted P
  obtain ⟨B, hB, hSpatial⟩ := compactMixedDiagonalProfile4_weighted_at_scale P hδ.le
  let C := B ^ 6 * (A + 2 * D * (2 : ℝ) ^ P)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro L r hL hr q flip
  let s := δ * r ^ 2
  let w := uvScaledExteriorWeight (n := 5) (L := L) r P
  let W := uvScaledRelativeWeight (L := L) r P
  let K := taggedFreePropagator4 L (r ^ 2)
  let H := fun x ↦ 2 * r ^ 2 * compactTorusHeat4 L (r ^ 2) x
  have hs : 0 < s := by dsimp [s]; positivity
  have hK := taggedFreePropagator4_integrable L (r ^ 2)
  have hK₀ := taggedFreePropagator4_nonneg L (r ^ 2)
  have hHt := compactTorusHeat4_integrable_positive L (sq_pos_of_pos hr)
  have hH : Integrable H := hHt.const_mul _
  have hH₀ (x : PAMTorus L) : 0 ≤ H x :=
    mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
  have hW (x : PAMTorus L) : 0 ≤ W x := zero_le_one.trans (uvScaledRelativeWeight_one_le hr P x)
  let Q := ∫ z : Fin 5 → PAMTorus L, w z * compactDiagonalProfile4 L s z
  have hQ : Q ≤ B ^ 6 := by
    obtain ⟨_, h⟩ := hSpatial (n := 5) (L := L) hr hs hs le_rfl le_rfl
    simpa only [Q, uvWeightedL1, w, compactMixedDiagonalProfile4_same, Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)] using h
  have hQI : 0 ≤ Q := integral_nonneg fun z ↦
    mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z))
      (compactDiagonalProfile4_nonneg _ _ _)
  have hKmass : (∫ x, W x * K x) ≤ A * r ^ 2 := hFree hr
  have hHmass : (∫ x, W x * H x) ≤ (2 * D * (2 : ℝ) ^ P) * r ^ 2 := by
    have h := hHeat (L := L) hr (sq_pos_of_pos hr)
    rw [Real.sqrt_sq hr.le, div_self hr.ne', show (1 : ℝ) + 1 = 2 by norm_num] at h
    simp only [H, mul_left_comm (W _), integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  have h₁ := taggedThirdSmoothedPlacement_weighted hr hs P hK hK₀
    (weightedTorusFunction_integrable hr P hK hK₀) q flip
  have h₂ := taggedThirdSmoothedPlacement_weighted hr hs P hH hH₀
    (weightedTorusFunction_integrable hr P hH hH₀) q flip
  change (∫ z, w z * taggedThirdSmoothedPlacement L s K q flip z) +
    (∫ z, w z * taggedThirdSmoothedPlacement L s H q flip z) ≤ _
  calc
    _ ≤ Q * ((∫ x, W x * K x) + ∫ x, W x * H x) :=
      (add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm
    _ ≤ B ^ 6 * (A * r ^ 2 + (2 * D * (2 : ℝ) ^ P) * r ^ 2) :=
      mul_le_mul hQ (add_le_add hKmass hHmass)
        (integral_nonneg (fun x ↦ mul_nonneg (hW _) (hK₀ _)) |>.trans
          (le_add_of_nonneg_right (integral_nonneg fun x ↦ mul_nonneg (hW _) (hH₀ _))))
        (by positivity)
    _ = _ := by dsimp [C]; ring

end PAM4D
