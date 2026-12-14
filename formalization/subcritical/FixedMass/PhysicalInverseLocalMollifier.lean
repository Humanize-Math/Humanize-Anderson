import FixedMass.PhysicalInverseLocalGaugeSupport
import PAM4D.PhysicalMollifierMass
import PAM4D.PhysicalDiagram

/-! Support and normalization of the actual microscopic mollifier in
the deterministic local transfer. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem torusRepresentative4_unit_zero : torusRepresentative4 1 (0 : UnitTorus) = 0 := by
  funext j
  let t : Ico (0 : ℝ) (0 + 1) := ⟨0, by norm_num⟩
  have h := (AddCircle.measurableEquivIco (1 : ℝ) 0).apply_symm_apply t
  have hZero : (AddCircle.measurableEquivIco (1 : ℝ) 0).symm t = 0 := rfl
  rw [hZero] at h
  exact congrArg Subtype.val h

/-- Continuity, mass and rescaled support for the normalized microscopic
kernel on the physical torus. The coefficient c bounds εR/r. -/
theorem exists_unitTorus_microscopicCutoffKernel {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hNonneg : ∀ x, 0 ≤ φ x)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hMass : (∫ x, φ x) = 1) :
    ∃ κ : C(UnitTorus, ℝ),
      (∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ) x) ∧
      (∀ x, 0 ≤ κ x) ∧ (∫ x, κ x) = 1 ∧
      ∀ {r c : ℝ}, 0 < r → 0 ≤ c → ε * R ≤ c * r → ∀ x,
        κ x ≠ 0 → x ∈ unitGaugeCube 0 r (Real.pi ^ 2 * c ^ 2) := by
  let ψ := realMollifierDilation4 ε φ
  have hψ : ContDiff ℝ 1 ψ := contDiff_const.mul (hφ.comp (contDiff_const.smul contDiff_id))
  have hψSupport := realMollifierDilation4_support hε hSupport
  have hRadius : 0 ≤ ε * R := mul_nonneg hε.le hR
  have hCompact : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coordinates 4) (ε * R))
    intro x hx
    by_contra hn
    have hFar : ε * R < ‖x‖ := lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn)
    exact hx (hψSupport x hFar)
  obtain ⟨_,hLip⟩ := periodizedTorusRealMollifier_lipschitz le_rfl hRadius hψ hCompact hψSupport
  let κ : C(UnitTorus, ℝ) := ⟨torusRealMollifier 1 ψ,hLip.continuous⟩
  refine ⟨κ,fun _ => rfl,?_,?_,?_⟩
  · intro x
    change 0 ≤ (∑' k : Grid 4, (ψ (torusRepresentative4 1 x + gridPoint 1 k) : ℂ)).re
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    exact tsum_nonneg fun k => mul_nonneg (by positivity) (hNonneg _)
  · change (∫ x, torusRealMollifier 1 ψ x) = 1
    rw [torusRealMollifier_integral le_rfl hRadius ψ hψ.continuous.measurable
      (hψ.continuous.integrable_of_hasCompactSupport hCompact) hψSupport,
      realMollifierDilation4_integral hε, hMass]
  · intro r c hr hc hscale x hx
    have hExists : ∃ k : Grid 4, ψ (torusRepresentative4 1 x + gridPoint 1 k) ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx
      change (∑' k : Grid 4, (ψ (torusRepresentative4 1 x + gridPoint 1 k) : ℂ)).re = 0
      simp [h]
    obtain ⟨k,hk⟩ := hExists
    let z := torusRepresentative4 1 x + gridPoint 1 k
    have hz : torusProjection4 1 z = x := by
      rw [show z = torusRepresentative4 1 x + gridPoint 1 k from rfl, torusProjection4_add_grid,
        torusProjection4_representative]
    have hn : ‖z‖ ≤ ε * R := le_of_not_gt (fun h => hk (hψSupport z h))
    rw [← hz]
    apply unitGaugeCube_contains_projected_cube (0 : UnitTorus) hr hc
    intro j
    rw [torusRepresentative4_unit_zero, Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm z j).trans (hn.trans hscale)

/-- The nested cubes and the local damping field for the actual
microscopic mollifier at εR≤cr. The cutoff constant is uniform in
the microscopic and mesoscopic scales. -/
theorem exists_localTransferGeometry_microscopicMollifier
    (z₀ : UnitTorus) {a c R : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hNonneg : ∀ x, 0 ≤ φ x)
    (hSupport : ∀ x, R < ‖x‖ → φ x = 0) (hMass : (∫ x, φ x) = 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ε r : ℝ}, 0 < ε → 0 < r → ε * R ≤ c * r →
        let b := Real.sqrt (7 * a) + Real.sqrt (Real.pi ^ 2 * c ^ 2)
        let e := Real.sqrt (7 * a) + 2 * Real.sqrt (Real.pi ^ 2 * c ^ 2)
        let B := unitGaugeCube z₀ r (b ^ 2)
        let E := unitGaugeCube z₀ r (e ^ 2)
        ∃ (κ : C(UnitTorus, ℝ)) (G : LocalTransferGeometry r K),
          (∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ) x) ∧
          G.region = E ∧
          G.d = unitTorusMollifiedIndicator κ B (measurableSet_unitGaugeCube _ _ _) ∧
          ∀ x ∈ unitGaugeCube z₀ r a, G.χ x = 0 ∧ G.θ x = 0 := by
  have hC : 0 ≤ Real.pi ^ 2 * c ^ 2 := by positivity
  obtain ⟨K,hK,hExists⟩ := exists_localTransferGeometry_gaugeSupportedMollifier z₀ ha hC
  refine ⟨K,hK,?_⟩
  intro ε r hε hr hScale
  obtain ⟨κ,hκ,hκNonneg,hκMass,hκSupport⟩ :=
    exists_unitTorus_microscopicCutoffKernel hε hR hφ hNonneg hSupport hMass
  obtain ⟨G,hGregion,hGd,hGzero⟩ := hExists hr κ hκNonneg hκMass (hκSupport hr hc hScale)
  exact ⟨κ,G,hκ,hGregion,hGd,hGzero⟩

end FixedMass
