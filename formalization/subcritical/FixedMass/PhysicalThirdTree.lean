import FixedMass.PhysicalHeatConnector
import FixedMass.CovarianceCoefficient
import PAM4D.TaggedActualPrincipalThird

/-! The six single-field tree attachments and their exact contribution
to the constant-mode covariance equation of v9, §4.3. -/

open Filter MeasureTheory PAM4D
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The anchored five relative coordinates place the two contracted
inner endpoints in positions `0` and `1`. -/
def physicalThirdTreeProfile (α r : ℝ) (z : Fin 5 → UnitTorus) : ℂ :=
  ∑ q : Fin 3, taggedSmoothedFreeThirdPair4 α r q z

def physicalThirdUpwardMass (m α r : ℝ) (F : (Fin 5 → UnitTorus) → ℂ) : ℂ :=
  ∫ z, physicalResidualConnector m α (r^2) (z 0 - z 1) * F z

theorem physicalResidualConnector_eq_tagged (m α r : ℝ) (d : UnitTorus) :
    physicalResidualConnector m α (r^2) d = taggedMixed22Head4 α r (m : ℂ) d := by
  simp only [physicalResidualConnector, taggedMixed22Head4, smoothingResidualTime,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [show -(r : ℂ)^2 * (m : ℂ) = -(m : ℂ) * (r : ℂ)^2 by ring]

set_option maxHeartbeats 1300000 in
theorem physicalThirdUpwardMass_tree {m α r : ℝ} (hm : 0 ≤ m) (hα : 0 < α) (hα₁ : α < 1 / 2)
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    physicalThirdUpwardMass m α r (physicalThirdTreeProfile α r) =
      (Real.exp (-(m*r^2)) * (4*taggedHeatI 1 (r^2) + 2*taggedHeatJ 1 (r^2)) : ℝ) := by
  let g (q : Fin 3) (flip : Bool) := compactRelativeMeasureSmoothing4 1 (α*r^2)
    (taggedFreeThirdRaw4 (r^2) q flip) (fun _ ↦ 1)
  let K (z : Fin 5 → UnitTorus) := taggedMixed22Head4 α r (m : ℂ) (z 0 - z 1)
  obtain ⟨C,hC,hConn⟩ := taggedMixed22Head4_sup α hα₁
  have hK : Measurable K := (taggedMixed22Head4_measurable α r (m : ℂ)).comp
    ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  have hProduct (q : Fin 3) (flip : Bool) : Integrable (fun z ↦ K z * g q flip z) := by
    let μ := taggedFreeThirdRaw4 (L := 1) (r^2) q flip
    letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (L := 1) (r^2) q flip
    have hMeas : Measurable (g q flip) := compactRelativeMeasureSmoothing4_measurable _ μ measurable_const
    obtain ⟨B,hB⟩ := compactRelativeMeasureSmoothing4_bounded (mul_pos hα (sq_pos_of_pos hr)) μ (integrable_const (1:ℂ))
    refine (integrable_const (C*(r^2)⁻¹*B)).mono' (hK.mul hMeas).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hConn le_rfl hr hr₁ (by simpa only [Complex.ofReal_re] using hm) _) (hB z) (norm_nonneg _) (by positivity)
  have hI (q : Fin 3) : Integrable (fun z ↦ K z * taggedSmoothedFreeThirdPair4 α r q z) := by
    simpa only [taggedSmoothedFreeThirdPair4, g, mul_add] using (hProduct q false).add (hProduct q true)
  have hEach (q : Fin 3) : (∫ z, K z * taggedSmoothedFreeThirdPair4 α r q z) =
      taggedThirdMassiveAnchoredMass4 (L := 1) (r^2) (m : ℂ) q := by
    change (∫ z, K z * (g q false z + g q true z)) = _
    simp_rw [mul_add]
    rw [integral_add (hProduct q false) (hProduct q true)]
    exact taggedThirdDefectUpwardMass4_free_placements (L := 1) hα hα₁ hr (m : ℂ) q
  unfold physicalThirdUpwardMass physicalThirdTreeProfile
  simp_rw [physicalResidualConnector_eq_tagged, Finset.mul_sum]
  change (∫ z, ∑ q : Fin 3, K z * taggedSmoothedFreeThirdPair4 α r q z) = _
  rw [integral_finset_sum _ (fun q _ ↦ hI q)]
  simp_rw [hEach]
  let k₀ (d : UnitTorus) := (taggedFreePropagator4 1 (r^2) d).toNNReal
  let h₀ (d : UnitTorus) := 2 * r^2 * compactTorusHeat4 1 (r^2) d
  have hTable : (taggedThirdRawConnectorMass4 k₀ h₀ 0, taggedThirdRawConnectorMass4 k₀ h₀ 1,
      taggedThirdRawConnectorMass4 k₀ h₀ 2) =
      (taggedHeatI 1 (r^2)+taggedHeatJ 1 (r^2), taggedHeatI 1 (r^2)+taggedHeatJ 1 (r^2), 2*taggedHeatI 1 (r^2)) :=
    taggedThirdFreeRawConnectorMass4_table 1 (sq_pos_of_pos hr)
  rcases Prod.mk.inj hTable with ⟨h0,hRest⟩
  rcases Prod.mk.inj hRest with ⟨h1,h2⟩
  rw [Fin.sum_univ_three]
  simp only [taggedThirdMassiveAnchoredMass4_eq_free]
  change (Complex.exp (-m*(r^2:ℝ))) * (taggedThirdRawConnectorMass4 k₀ h₀ 0 : ℝ) +
      (Complex.exp (-m*(r^2:ℝ))) * (taggedThirdRawConnectorMass4 k₀ h₀ 1 : ℝ) +
      (Complex.exp (-m*(r^2:ℝ))) * (taggedThirdRawConnectorMass4 k₀ h₀ 2 : ℝ) = _
  rw [h0,h1,h2]
  push_cast
  ring

end FixedMass
