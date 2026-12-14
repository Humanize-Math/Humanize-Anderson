import FixedMass.PhysicalInverseLocalDamping
import FixedMass.MicroscopicNoiseLocality
import FixedMass.ScreeningPeriodicGrid

/-! Borel cubes and the actual normalized mollified indicator needed by
the local Gaussian resolvent estimate. -/

open Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance physicalLocalComparisonGeometry_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem UnitTorusMollifier.exists_periodizedKernel (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : C(UnitTorus, ℝ),
      (∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x) ∧
      (∀ x, 0 ≤ κ x) ∧ (∫ x, κ x) = 1 := by
  let ψ := realMollifierDilation4 ε φ.φ
  have hD : ContDiff ℝ 1 ψ :=
    contDiff_const.mul ((φ.smooth.of_le (by simp)).comp (contDiff_const.smul contDiff_id))
  have hSupport := realMollifierDilation4_support hε φ.support
  have hCompact : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Coordinates 4) (ε*φ.radius))
    intro x hx
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact le_of_not_gt fun h ↦ hx (hSupport x h)
  have hR := mul_nonneg hε.le φ.radius_nonneg
  obtain ⟨K,hK⟩ := periodizedTorusRealMollifier_lipschitz le_rfl hR hD hCompact hSupport
  refine ⟨⟨torusRealMollifier 1 ψ,hK.continuous⟩,fun _ ↦ rfl,?_,?_⟩
  · intro x
    change 0 ≤ torusRealMollifier 1 ψ x
    unfold torusRealMollifier torusPeriodizedMollifier mollifierPeriodize
    rw [← Complex.ofReal_tsum,Complex.ofReal_re]
    apply tsum_nonneg
    intro k
    dsimp only [ψ,realMollifierDilation4]
    exact mul_nonneg (by positivity) (φ.nonneg _)
  · change (∫ x, torusRealMollifier 1 ψ x) = 1
    rw [torusRealMollifier_integral le_rfl hR ψ hD.continuous.measurable
      (hD.continuous.integrable_of_hasCompactSupport hCompact) hSupport,
      show (∫ z, ψ z) = 1 from (realMollifierDilation4_integral hε φ.φ).trans φ.mass]

def physicalLocalGaussianCoreRadius (a c Rφ : ℝ) : ℝ :=
  Real.sqrt (7*a)/2+Rφ/c

def physicalLocalGaussianOuterGauge (a c Rφ : ℝ) : ℝ :=
  Real.pi^2*(physicalLocalGaussianCoreRadius a c Rφ+Rφ/c)^2

/-- Choose the actual convolution support and reference cube with
constants uniform in the cutoff and in the compared scale. -/
theorem UnitTorusMollifier.exists_physicalLocalComparisonGeometry_uniform
    (φ : UnitTorusMollifier) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z : UnitTorus) {ε r : ℝ}, 0 < ε → 0 < r → c*ε ≤ r →
        let B := Metric.closedBall z (r*physicalLocalGaussianCoreRadius a c φ.radius)
        let E := unitGaugeCube z r (physicalLocalGaussianOuterGauge a c φ.radius)
        ∃ (κ : C(UnitTorus, ℝ)) (G : LocalTransferGeometry r K),
          (∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x) ∧
          (∀ x, 0 ≤ κ x) ∧ (∫ x, κ x) = 1 ∧ G.region = E ∧
          G.d = unitTorusMollifiedIndicator κ B Metric.isClosed_closedBall.measurableSet ∧
          ∀ x ∈ unitGaugeCube z r a, G.χ x = 0 ∧ G.θ x = 0 := by
  obtain ⟨K,hK,hGeom⟩ := exists_localTransferGeometry_mollifiedIndicator_uniform ha
  refine ⟨K,hK,?_⟩
  intro z ε r hε hr hRatio B E
  obtain ⟨κ,hκ,hκ₀,hMass⟩ := φ.exists_periodizedKernel hε
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hE : MeasurableSet E := measurableSet_unitGaugeCube _ _ _
  let b := physicalLocalGaussianCoreRadius a c φ.radius
  let e := b+φ.radius/c
  have hb : 0 ≤ b := add_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    (div_nonneg φ.radius_nonneg hc.le)
  have he : 0 ≤ e := add_nonneg hb (div_nonneg φ.radius_nonneg hc.le)
  have hεφ : ε*φ.radius ≤ r*(φ.radius/c) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hc).mpr
    calc
      ε*φ.radius*c = (c*ε)*φ.radius := by ring
      _ ≤ r*φ.radius := mul_le_mul_of_nonneg_right hRatio φ.radius_nonneg
  have hBall : Metric.closedBall z (r*e) ⊆ E := by
    have h := closedBall_subset_unitGaugeCube z hr (mul_nonneg hr.le he)
    have hEq : Real.pi^2*(r*e)^2/r^2 = physicalLocalGaussianOuterGauge a c φ.radius := by
      change Real.pi^2*(r*e)^2/r^2 = Real.pi^2*e^2
      field_simp [hr.ne']
      ring
    rw [hEq] at h
    exact h
  have hOff (x : UnitTorus) (hx : x ∉ E) (y : UnitTorus) (hy : y ∈ B) : κ (x-y) = 0 := by
    have hxy : dist (x-y) 0 = dist x y := by simpa only [sub_self] using dist_sub_right x y y
    have hFar : r*e < dist x z := lt_of_not_ge (fun h ↦ hx (hBall (Metric.mem_closedBall.mpr h)))
    rw [hκ]
    apply φ.periodizedDilation_zero_of_far hε
    rw [hxy]
    have h := dist_triangle x y z
    have hy' : dist y z ≤ r*b := Metric.mem_closedBall.mp hy
    dsimp only [e] at hFar
    nlinarith only [h,hFar,hy',hεφ]
  have hOne (x : UnitTorus) (hx : x ∈ unitGaugeCube z r (7*a))
      (y : UnitTorus) (hy : κ (x-y) ≠ 0) : y ∈ B := by
    have hxy : dist (x-y) 0 = dist x y := by simpa only [sub_self] using dist_sub_right x y y
    have hNear : dist x y ≤ ε*φ.radius := by
      apply le_of_not_gt
      intro h
      apply hy
      rw [hκ]
      apply φ.periodizedDilation_zero_of_far hε
      rwa [hxy]
    have hx' := Metric.mem_closedBall.mp (unitGaugeCube_subset_closedBall z hr
      (mul_nonneg (by norm_num) ha.le) hx)
    have h := dist_triangle y x z
    rw [dist_comm y x] at h
    apply Metric.mem_closedBall.mpr
    change dist y z ≤ r*b
    dsimp only [b,physicalLocalGaussianCoreRadius]
    nlinarith only [h,hx',hNear,hεφ]
  obtain ⟨G,hG,hD,hZero⟩ := hGeom z hr E B hE hB κ hκ₀ hMass hOff hOne
  exact ⟨κ,G,hκ,hκ₀,hMass,hG,hD,hZero⟩

theorem UnitTorusMollifier.exists_physicalLocalComparisonGeometry
    (φ : UnitTorusMollifier) (z : UnitTorus) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ε r : ℝ}, 0 < ε → 0 < r → c*ε ≤ r →
        let B := Metric.closedBall z (r*physicalLocalGaussianCoreRadius a c φ.radius)
        let E := unitGaugeCube z r (physicalLocalGaussianOuterGauge a c φ.radius)
        ∃ (κ : C(UnitTorus, ℝ)) (G : LocalTransferGeometry r K),
          (∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x) ∧
          (∀ x, 0 ≤ κ x) ∧ (∫ x, κ x) = 1 ∧ G.region = E ∧
          G.d = unitTorusMollifiedIndicator κ B Metric.isClosed_closedBall.measurableSet ∧
          ∀ x ∈ unitGaugeCube z r a, G.χ x = 0 ∧ G.θ x = 0 := by
  obtain ⟨K,hK,h⟩ := φ.exists_physicalLocalComparisonGeometry_uniform ha hc
  exact ⟨K,hK, @h z⟩

/-- Convert an initial deterministic radius to the cutoff exclusion
condition used by the local Gaussian phase comparison. -/
theorem cutoff_ne_zero_implies_dist_of_unitGaugeCube
    (z : UnitTorus) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {K : ℝ}
    (G : LocalTransferGeometry r K)
    (hZero : ∀ x ∈ unitGaugeCube z r (Real.pi^2*R^2), G.χ x = 0 ∧ G.θ x = 0)
    (x : UnitTorus) :
    (G.χ x ≠ 0 → R*r < dist x z) ∧ (G.θ x ≠ 0 → R*r < dist x z) := by
  have hContain : Metric.closedBall z (R*r) ⊆ unitGaugeCube z r (Real.pi^2*R^2) := by
    have h := closedBall_subset_unitGaugeCube z hr (mul_nonneg hR hr.le)
    have hEq : Real.pi^2*(R*r)^2/r^2 = Real.pi^2*R^2 := by
      field_simp [hr.ne']
      ring
    simpa only [hEq] using h
  constructor
  · intro hx
    exact lt_of_not_ge (fun h ↦ hx (hZero x (hContain (Metric.mem_closedBall.mpr h))).1)
  · intro hx
    exact lt_of_not_ge (fun h ↦ hx (hZero x (hContain (Metric.mem_closedBall.mpr h))).2)

end FixedMass
