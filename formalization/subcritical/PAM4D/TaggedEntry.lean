import PAM4D.SpatialProfiles
import PAM4D.PhysicalDiagram
import PAM4D.Tagged

open Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

private def taggedEntryCenter {L : ℝ} (q : PAMTorus L × PAMTorus L) (j : Fin 3) : PAMTorus L :=
  if j = 0 then q.1 else q.2

/-- The first Gaussian word in each of two tagged vertices, with all four
    exterior heat factors at the initial scale. The first endpoint is fixed
    at the anchor. -/
def taggedEntryProfile4 (L t : ℝ) [Fact (0 < L)] (R : PAMTorus L → ℂ)
    (z : Fin 3 → PAMTorus L) : ℂ :=
  ∫ q : PAMTorus L × PAMTorus L,
    ((compactTorusHeat4 L t (-q.1) : ℂ) *
      ∏ j, (compactTorusHeat4 L t (z j - taggedEntryCenter q j) : ℂ)) * R (q.1 - q.2)

/-- Spatial integration of the leading tagged covariance leaves exactly
    the covariance mass, independently of the smoothing time and volume. -/
theorem taggedEntryProfile4_integral {L t B : ℝ} [hL : Fact (0 < L)] (ht : 0 < t)
    {R : PAMTorus L → ℂ} (hR : Measurable R) (hB : ∀ x, ‖R x‖ ≤ B)
    (hEven : ∀ x, R (-x) = R x) :
    Integrable (taggedEntryProfile4 L t R) ∧
      (∫ z, taggedEntryProfile4 L t R z) = ∫ x, R x := by
  let p (x : PAMTorus L) : ℂ := compactTorusHeat4 L t x
  let A := PAMTorus L × PAMTorus L
  let Z := Fin 3 → PAMTorus L
  let G (q : A × Z) := (p (-q.1.1) * ∏ j, p (q.2 j - taggedEntryCenter q.1 j)) * R (q.1.1 - q.1.2)
  have hp : Measurable p := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L t)
  have hCenter (j : Fin 3) : Measurable (fun q : A × Z => taggedEntryCenter q.1 j) := by
    by_cases hj : j = 0
    · simpa only [taggedEntryCenter, if_pos hj] using (measurable_fst.comp measurable_fst :
        Measurable (fun q : A × Z => q.1.1))
    · simpa only [taggedEntryCenter, if_neg hj] using (measurable_snd.comp measurable_fst :
        Measurable (fun q : A × Z => q.1.2))
  have hG : Measurable G := ((hp.comp (measurable_fst.comp measurable_fst).neg).mul
    (Finset.measurable_prod _ fun j _ => hp.comp
      (((measurable_pi_apply j).comp measurable_snd).sub (hCenter j)))).mul
    (hR.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))
  obtain ⟨C, hC, hHeat⟩ := periodHeat4Real_uniform
  let D := C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpD (x : PAMTorus L) : ‖p x‖ ≤ D := by
    change ‖(compactTorusHeat4 L t x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L t x from
      periodHeat4Real_nonneg L t (torusRepresentative4 L x))]
    exact hHeat hL.out ht _
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hGI : Integrable G ((volume : Measure A).prod volume) := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hG.aestronglyMeasurable (D * D ^ 3 * B) ?_)
    exact .of_forall fun q => by
      simp only [G, norm_mul, norm_prod]
      apply mul_le_mul _ (hB _) (by positivity) (by positivity)
      apply mul_le_mul (hpD _) _ (by positivity) hD
      have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin 3)))
        (fun j _ => norm_nonneg (p (q.2 j - taggedEntryCenter q.1 j)))
        (fun j _ => hpD (q.2 j - taggedEntryCenter q.1 j))
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨hGI.swap.integral_prod_left, ?_⟩
  have hShift (a : PAMTorus L) : (∫ x, p (x - a)) = 1 := by
    simp only [p, integral_complex_ofReal, sub_eq_add_neg, integral_add_right_eq_self,
      compactTorusHeat4_mass L ht, Complex.ofReal_one]
  have hProd (q : A) : (∫ z : Z, ∏ j, p (z j - taggedEntryCenter q j)) = 1 :=
    (integral_fintype_prod_eq_prod (Fin 3) (fun j x => p (x - taggedEntryCenter q j))).trans
      (by simp only [hShift, Finset.prod_const_one])
  have hOut (q : A) : (∫ z : Z, G (q, z)) = p (-q.1) * R (q.1 - q.2) := by
    simp only [G, integral_mul_const, integral_const_mul, hProd, mul_one]
  have hRg (x : PAMTorus L) : (∫ y, R (x - y)) = ∫ y, R y := by
    calc
      _ = ∫ y : PAMTorus L, R (y + -x) := by
        apply integral_congr_ae
        exact .of_forall fun y => by
          change R (x - y) = R (y + -x)
          rw [← hEven (y + -x), show -(y + -x) = x - y by abel]
      _ = _ := integral_add_right_eq_self R (-x)
  have hpM : (∫ x, p (-x)) = 1 := by
    simp only [p, compactTorusHeat4_even, integral_complex_ofReal, compactTorusHeat4_mass L ht, Complex.ofReal_one]
  have hPQ : Integrable (fun q : A => p (-q.1) * R (q.1 - q.2))
      ((volume : Measure (PAMTorus L)).prod volume) := by
    have hm := (hp.comp measurable_fst.neg).mul (hR.comp (measurable_fst.sub measurable_snd))
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hm.aestronglyMeasurable (D * B) ?_)
    exact .of_forall fun q => by
      rw [norm_mul]
      exact mul_le_mul (hpD _) (hB _) (norm_nonneg _) hD
  change (∫ z : Z, ∫ q : A, G (q, z)) = _
  rw [← integral_prod_symm G hGI, integral_prod G hGI]
  simp_rw [hOut]
  change (∫ q, p (-q.1) * R (q.1 - q.2) ∂(volume : Measure (PAMTorus L)).prod volume) = _
  rw [integral_prod (fun q : A => p (-q.1) * R (q.1 - q.2)) hPQ]
  simp only [integral_const_mul, hRg, integral_mul_const, hpM, one_mul]

/-- A mass-one mollifier gives unit anchored mass to the leading mixed
    tagged covariance. Multiplication by the initial tag coefficient gives
    the exact leading term in the scalar comparison. -/
theorem taggedEntryProfile4_mollifier_mass_one {L t : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (ht : 0 < t) (φ : Coordinates 4 → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hMass : (∫ x, φ x) = 1) (c : ℂ) :
    (∫ z, c * taggedEntryProfile4 L t (physicalUVCovariance4 L φ) z) = c := by
  let ψ := fun x => (φ x : ℂ)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp hφ
  have hcψ : HasCompactSupport ψ := hc.comp_left Complex.ofReal_zero
  obtain ⟨B, _, _, _, hBounds⟩ := periodizedMollifierCorrelation_unit_bounds hψ hcψ 0
  have h := taggedEntryProfile4_integral ht (periodizedMollifierCorrelation_measurable hL hψ hcψ)
    (hBounds hL).1 (periodizedMollifierCorrelation_neg hL hψ hcψ)
  rw [integral_const_mul]
  change c * (∫ z, taggedEntryProfile4 L t (torusPeriodizedMollifier L (mollifierCorrelation4 ψ)) z) = c
  rw [h.2, periodizedMollifierCorrelation_mass hL hψ hcψ]
  simp [ψ, integral_complex_ofReal, hMass]

def taggedFreePropagator4 (L s : ℝ) [Fact (0 < L)] (x : PAMTorus L) : ℝ :=
  ∫ t in Set.Ioc (0 : ℝ) s, compactTorusHeat4 L t x

private theorem taggedFreePropagator4_cast (L s : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    (taggedFreePropagator4 L s x : ℂ) = heatPath4 L 0 s x := by
  simp [taggedFreePropagator4, heatPath4, heatPathIntegrand4, integral_complex_ofReal]

theorem taggedFreePropagator4_integrable (L s : ℝ) [Fact (0 < L)] :
    Integrable (taggedFreePropagator4 L s) := by
  have h := Complex.reCLM.integrable_comp (heatPath4_integrable L 0 s)
  simpa only [Function.comp_apply, ← taggedFreePropagator4_cast, Complex.reCLM_apply, Complex.ofReal_re] using h

private theorem compactTorusHeat4_origin (L s : ℝ) [Fact (0 < L)] :
    compactTorusHeat4 L s 0 = periodHeat4Real L s 0 := by
  have h : torusProjection4 L 0 = 0 := by ext j; simp [torusProjection4]
  rw [← h, compactTorusHeat4_projection]

theorem taggedFreePropagator4_mass (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, taggedFreePropagator4 L s x) = s := by
  apply Complex.ofReal_injective
  simp_rw [← integral_complex_ofReal, taggedFreePropagator4_cast, heatPath4_zeroMode,
    neg_zero, zero_mul, Complex.exp_zero]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal, hs]

theorem taggedFreePropagator4_heat_pair (L : ℝ) [hL : Fact (0 < L)] {s : ℝ} (hs : 0 < s) :
    (∫ x, taggedFreePropagator4 L s x * compactTorusHeat4 L s x) =
      ∫ v in (0 : ℝ)..s, periodHeat4Real L (v + s) 0 := by
  obtain ⟨C, _, hC⟩ := periodHeat4Real_uniform
  let ψ (x : PAMTorus L) : ℂ := compactTorusHeat4 L s x
  have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp (compactTorusHeat4_measurable L s)
  have hB (x : PAMTorus L) : ‖ψ x‖ ≤ C * (s⁻¹ ^ 2 + L⁻¹ ^ 4) := by
    change ‖(compactTorusHeat4 L s x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 L s x from
      periodHeat4Real_nonneg L s (torusRepresentative4 L x))]
    exact hC hL.out hs _
  have hF := angledHeatPath4_tested_fubini L (u := 1) (by simp) (by simp) 0 s ψ hψ _ hB
  simp_rw [angledHeatPath4_one] at hF
  apply Complex.ofReal_injective
  rw [intervalIntegral.integral_of_le hs.le]
  simp only [← integral_complex_ofReal, Complex.ofReal_mul, taggedFreePropagator4_cast]
  change (∫ x, heatPath4 L 0 s x * ψ x) =
    ∫ v in Set.Ioc (0 : ℝ) s, (periodHeat4Real L (v + s) 0 : ℂ)
  rw [hF]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  change (∫ x, angledHeatPathIntegrand4 L 1 0 v x * ψ x) = (periodHeat4Real L (v + s) 0 : ℂ)
  simp_rw [angledHeatPathIntegrand4, angledTorusHeat4_one L hv.1, mul_one, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, ψ, ← Complex.ofReal_mul, integral_complex_ofReal]
  apply congrArg Complex.ofReal
  calc
    _ = ∫ x : PAMTorus L, compactTorusHeat4 L v (0 - x) * compactTorusHeat4 L s (x - 0) := by
      simp [compactTorusHeat4_even]
    _ = _ := by rw [compactTorusHeat4_semigroup L hv.1 hs, sub_zero, compactTorusHeat4_origin]

/-- The two loop coefficients in the tagged covariance equation are the
    actual Haar contractions of the free propagator and connector. -/
theorem taggedFreeProfile_mass_table (L : ℝ) [hL : Fact (0 < L)] {s : ℝ} (hs : 0 < s) :
    let K := taggedFreePropagator4 L s
    let H := fun x => 2 * s * compactTorusHeat4 L s x
    (thirdProfileMass volume K H 0, thirdProfileMass volume K H 1, thirdProfileMass volume K H 2) =
      (taggedHeatI L s + taggedHeatJ L s, taggedHeatI L s + taggedHeatJ L s, 2 * taggedHeatI L s) := by
  intro K H
  obtain ⟨C, hC, hBound⟩ := periodHeat4Real_uniform
  have hK : Integrable K := taggedFreePropagator4_integrable L s
  have hKH : Integrable (fun x => K x * H x) := by
    refine (hK.norm.mul_const (2 * s * (C * (s⁻¹ ^ 2 + L⁻¹ ^ 4)))).mono'
      (hK.aestronglyMeasurable.mul ((compactTorusHeat4_measurable L s).const_mul _).aestronglyMeasurable) ?_
    exact .of_forall fun x => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      change ‖2 * s * compactTorusHeat4 L s x‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (show 0 ≤ compactTorusHeat4 L s x from
        periodHeat4Real_nonneg L s (torusRepresentative4 L x)))]
      exact mul_le_mul_of_nonneg_left (hBound hL.out hs _) (by positivity)
  have hI : (∫ x, K x * H x) = taggedHeatI L s := by
    simp_rw [H, mul_left_comm (K _) (2 * s), integral_const_mul, K,
      taggedFreePropagator4_heat_pair L hs, taggedHeatI]
  have hJ : H 0 * (∫ x, K x) = taggedHeatJ L s := by
    simp only [H, K, taggedFreePropagator4_mass L hs.le, taggedHeatJ, compactTorusHeat4_origin]
    ring
  have h := thirdProfile_mass_table (ν := (volume : Measure (PAMTorus L)))
    (K := K) (H := H) (fun x => by simp [H, compactTorusHeat4_even]) hK hKH
  simpa only [hI, hJ] using h

section ProjectedCovariance

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℂ A]

/-- On the physical real heat path, the projected two-tag covariance has
    the scalar vector field with the Euclidean loop constant. The remaining
    terms are bounded by the mean defect, the higher profile remainder,
    the periodic images, and the damping of the two masses. -/
theorem projectedTaggedCovariance_physical_error : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L s B R Z Q : ℝ}, 1 ≤ L → 0 < s → s ≤ 1 / 2 →
    ∀ {m : Fin 2 → ℂ} {a ζ : Fin 2 → A} {b E : Fin 2 → Fin 2 → A},
      (∀ i, 0 ≤ (m i).re) → (∀ i, ‖m i‖ ≤ B) →
      (∀ i, a i = -((16 * Real.pi ^ 2)⁻¹ • b i i) + ζ i) →
      ‖b‖ ≤ R → (∀ i, ‖ζ i‖ ≤ Z) → ‖E‖ ≤ Q →
      ‖projectedTaggedCovariance (taggedHeatI L s) (taggedHeatJ L s)
        (fun i => Complex.exp (-(m i) * (s : ℂ))) a b E -
        taggedField (2 * (16 * Real.pi ^ 2)⁻¹) b‖ ≤
      Q + 8 * R * Z + 12 * (C * Real.exp (-L ^ 2 / (16 * s))) * R ^ 2 +
        8 * |(16 * Real.pi ^ 2)⁻¹| * min 2 (B * s) * R ^ 2 := by
  obtain ⟨C, hC, hLoops⟩ := taggedHeatIJ_error
  refine ⟨C, hC, ?_⟩
  intro L s B R Z Q hL hs hs₁ m a ζ b E hm hB ha hb hZ hE
  obtain ⟨hI, hJ⟩ := hLoops hL hs hs₁
  have hConst : (8 * Real.pi ^ 2)⁻¹ = 2 * (16 * Real.pi ^ 2)⁻¹ := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [hConst] at hJ
  refine projectedTaggedCovariance_error ha hI hJ ?_ ?_ hb hZ hE
  · intro i
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (hm i) hs.le)
  · intro i
    exact (heatMass_perturbation (hm i) hs.le).trans (min_le_min_left _ (mul_le_mul_of_nonneg_right (hB i) hs.le))

end ProjectedCovariance

end PAM4D
