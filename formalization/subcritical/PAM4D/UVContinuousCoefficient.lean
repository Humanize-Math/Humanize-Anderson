import PAM4D.UVCommonDegree
import PAM4D.NoiseContinuousVersion
import Mathlib.Analysis.Normed.Group.Tannery

open Filter Finset MeasureTheory Set Polynomial
open scoped BigOperators Classical ENNReal Polynomial Topology ContinuousMap

noncomputable section

namespace PAM4D

private theorem uvEuclideanHeat4_continuous (t : ℝ) : Continuous (euclideanHeat4 t) := by
  unfold euclideanHeat4 squareSum
  fun_prop

theorem uvSquareSum_shift_le (x y b : Coordinates 4) :
    squareSum (x + b) ≤ 2 * squareSum (y + b) + 2 * squareSum (y - x) := by
  simp only [squareSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simp only [Pi.add_apply, Pi.sub_apply]
  nlinarith [sq_nonneg ((y i + b i) + (y i - x i))]

private theorem uvPeriodHeat4Real_continuous {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Continuous (periodHeat4Real L t) := by
  let f (y : Coordinates 4) (k : Grid 4) := euclideanHeat4 t (y + gridPoint L k)
  have hEq (y : Coordinates 4) : periodHeat4Real L t y = ∑' k, f y k := by
    change (∑' k : Grid 4, ENNReal.ofReal (f y k)).toReal = _
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun k => ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)
  rw [funext hEq]
  rw [continuous_iff_continuousAt]
  intro x
  let C := 4 * Real.exp (1 / (4 * t))
  have ht2 : 0 < 2 * t := by positivity
  have hSum : Summable (fun k : Grid 4 => C * euclideanHeat4 (2 * t) (x + gridPoint L k)) := by
    have h := ENNReal.summable_toReal (periodHeat4_finite hL ht2 x).ne
    have h' : Summable (fun k : Grid 4 => euclideanHeat4 (2 * t) (x + gridPoint L k)) := by
      simpa only [periodHeat4, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using h
    exact h'.mul_left C
  have hNear : ∀ᶠ y in 𝓝 x, squareSum (y - x) < 1 := by
    have hOpen : IsOpen {y : Coordinates 4 | squareSum (y - x) < 1} := by
      apply isOpen_lt _ continuous_const
      unfold squareSum
      fun_prop
    apply hOpen.mem_nhds
    simp [squareSum]
  have hBd : ∀ᶠ y in 𝓝 x, ∀ k, ‖f y k‖ ≤ C * euclideanHeat4 (2 * t) (x + gridPoint L k) := by
    filter_upwards [hNear] with y hy k
    let b := gridPoint L k
    have hSq := uvSquareSum_shift_le x y b
    have hExp : -squareSum (y + b) / (4 * t) ≤ 1 / (4 * t) + -squareSum (x + b) / (4 * (2 * t)) := by
      rw [show 4 * (2 * t) = 2 * (4 * t) by ring, ← div_div (-squareSum (x + b)) 2 (4 * t), ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hFactor : ((4 * Real.pi * t) ^ 2)⁻¹ = 4 * ((4 * Real.pi * (2 * t)) ^ 2)⁻¹ := by
      field_simp [Real.pi_ne_zero, ht.ne']
      ring
    have hp := Real.exp_le_exp.mpr hExp
    rw [Real.exp_add] at hp
    rw [Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
    change euclideanHeat4 t (y + b) ≤ C * euclideanHeat4 (2 * t) (x + b)
    rw [euclideanHeat4, euclideanHeat4, hFactor]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by dsimp [C]; ring)
  exact tendsto_tsum_of_dominated_convergence hSum
    (fun k => ((uvEuclideanHeat4_continuous t).comp (continuous_id.add continuous_const)).continuousAt.tendsto)
    hBd

/-- Continuity of the actual real compact heat kernel at every positive time. -/
theorem uvCompactTorusHeat4_continuous {L t : ℝ} [hL : Fact (0 < L)] (ht : 0 < t) :
    Continuous (compactTorusHeat4 L t) := by
  have hOpen : IsOpenMap (torusProjection4 L) := by
    exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have hCont : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hSurj : Function.Surjective (torusProjection4 L) := fun x => ⟨torusRepresentative4 L x, by simp⟩
  apply (hOpen.isQuotientMap hCont hSurj).continuous_iff.mpr
  simpa only [Function.comp_def, compactTorusHeat4_projection] using uvPeriodHeat4Real_continuous hL.out ht

/-- The right heat profile as a continuous function on the Haar torus. -/
def uvArityRightHeatProfile4 {L δ : ℝ} [Fact (0 < L)] (hδ : 0 < δ) (z : PAMTorus L) :
    C(PAMTorus L, ℂ) :=
  ⟨fun a => (compactTorusHeat4 L δ (z - a) : ℂ),
    Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous hδ).comp
      (continuous_const.sub continuous_id))⟩

variable {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {n : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The common-degree UV identification for actual white noise sampled as a
    continuous torus potential, with the right heat functions constructed
    from the same heat kernel as the spatial diagrams. -/
theorem uvAritySmoothedCoefficient_totalDegree_of_whiteNoise (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (root : V × Bool) (ord : Fin n ≃ {e : V × Bool // e ≠ root})
    {G Q : V → ℂ[X]} (hG : ∀ v, VanishesBelow 1 (G v)) (hQ : ∀ v, VanishesBelow 2 (Q v))
    (M : V → ℕ) (N : ℕ) :
    ∃ (B : ℝ) (hφM : Measurable (torusRealMollifier L φ))
      (hSup : ∀ a, |torusRealMollifier L φ a| ≤ B) (A : Ω → C(PAMTorus L, ℂ)),
      Measurable (Function.uncurry fun a ω => A ω a) ∧
      (∀ a, (fun ω => A ω a) =ᵐ[P] fun ω => (W.evaluate (mollifierNoiseTest hφM hSup a) ω : ℂ)) ∧
      ∀ ζ : Fin n → PAMTorus L,
      (∑ r ∈ uvDegreeAllocations V N,
        uvOrderedCumulant P (fun v ω => uvAritySmoothedCoefficient4 hδ hu huRe m (G v) (Q v) (M v) (r v)
          (A ω) (uvArityRightHeatProfile4 hδ (uvArityEndpointAt root ord ζ (v,true)))
          (uvArityEndpointAt root ord ζ (v,false)))) =
        ∑ a : ∀ v, UVWordIndex (M v),
          (∏ v, G v ^ (uvGaussianPositions (a v).2).card * (-Q v) ^ uvBareVertexCount (a v).1 (a v).2).coeff N *
            (let ℓ (v : V) := ((a v).1 : ℕ)
             letI := uvInsertionOrder ℓ
             ∑ p ∈ (diagramWickMatchingLists (uvOrderedFamilyGaussianPositions ℓ (fun v => (a v).2))).filter
                 (fun p => ∀ v, UVReach (diagramWickProjectedEdges Sigma.fst p) root.1 v),
               uvArityOrderedPhysicalDiagram4 u m δ φ root ord ℓ p ζ) := by
  obtain ⟨R, hR, hSupport⟩ := hc.exists_pos_le_norm
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hSup (x : Coordinates 4) (hx : R < ‖x‖) : φ x = 0 := hSupport x hx.le
  have hBound (x : Coordinates 4) : |φ x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  obtain ⟨ξ, hξ, hVersion, hξContinuous⟩ :=
    exists_continuous_periodizedWhiteNoise hL hR.le W hφ hc hSup hBound
  let A (ω : Ω) : C(PAMTorus L, ℂ) :=
    ⟨fun a => (ξ a ω : ℂ), Complex.continuous_ofReal.comp (hξContinuous ω)⟩
  have hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ) := .of_forall fun _ _ => rfl
  let hφM := torusRealMollifier_measurable hL hR.le hφ.continuous.measurable hSup
  let hFullSup := torusRealMollifier_abs_le hL hR.le hSup hBound
  refine ⟨_, hφM, hFullSup, A, Complex.continuous_ofReal.measurable.comp hξ,
    fun a => (hVersion a).mono fun _ h => congrArg Complex.ofReal h, fun ζ => ?_⟩
  exact uvAritySmoothedCoefficient_totalDegree_orderedAnchored hL W hφ.continuous hc
    hφM hFullSup ξ hξ hVersion A hA hu huRe m hδ root ord ζ
    (fun v => uvArityRightHeatProfile4 hδ (uvArityEndpointAt root ord ζ (v,true))) (fun _ _ => rfl)
    hG hQ M N

end PAM4D
