import FixedMass.PhysicalThirdTree
import FixedMass.PhysicalConnectorMassBound

/-! The two attachments of the marked slot at either end of the
contracted pair, and a quantitative bound for the marked defect. -/

open Filter MeasureTheory PAM4D
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem physicalThirdUpwardMass_placement {m α r : ℝ} (hm : 0 ≤ m)
    (hα : 0 < α) (hα₁ : α < 1 / 2) (hr : 0 < r) (hr₁ : r ≤ 1) (q : Fin 3) :
    physicalThirdUpwardMass m α r (taggedSmoothedFreeThirdPair4 α r q) =
      taggedThirdMassiveAnchoredMass4 (L := 1) (r^2) (m : ℂ) q := by
  let g (flip : Bool) := compactRelativeMeasureSmoothing4 1 (α*r^2)
    (taggedFreeThirdRaw4 (r^2) q flip) (fun _ ↦ 1)
  let K (z : Fin 5 → UnitTorus) := taggedMixed22Head4 α r (m : ℂ) (z 0-z 1)
  obtain ⟨C,hC,hConn⟩ := taggedMixed22Head4_sup α hα₁
  have hK : Measurable K := (taggedMixed22Head4_measurable α r (m : ℂ)).comp
    ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
  have hProduct (flip : Bool) : Integrable (fun z ↦ K z * g flip z) := by
    let μ := taggedFreeThirdRaw4 (L := 1) (r^2) q flip
    letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (L := 1) (r^2) q flip
    have hMeas : Measurable (g flip) := compactRelativeMeasureSmoothing4_measurable _ μ measurable_const
    obtain ⟨B,hB⟩ := compactRelativeMeasureSmoothing4_bounded (mul_pos hα (sq_pos_of_pos hr)) μ
      (integrable_const (1:ℂ))
    refine (integrable_const (C*(r^2)⁻¹*B)).mono' (hK.mul hMeas).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hConn le_rfl hr hr₁ (by simpa only [Complex.ofReal_re] using hm) _) (hB z)
      (norm_nonneg _) (by positivity)
  unfold physicalThirdUpwardMass
  simp_rw [physicalResidualConnector_eq_tagged]
  change (∫ z, K z * (g false z + g true z)) = _
  simp_rw [mul_add]
  rw [integral_add (hProduct false) (hProduct true)]
  exact taggedThirdDefectUpwardMass4_free_placements (L := 1) hα hα₁ hr (m : ℂ) q

theorem physicalMarkedTreeMass_each {m α r : ℝ} (hm : 0 ≤ m)
    (hα : 0 < α) (hα₁ : α < 1/2) (hr : 0 < r) (hr₁ : r ≤ 1) :
    let M (q : Fin 3) := physicalThirdUpwardMass m α r (taggedSmoothedFreeThirdPair4 α r q)
    let target := (Real.exp (-(m*r^2))*(taggedHeatI 1 (r^2)+taggedHeatJ 1 (r^2)) : ℝ)
    M 0 = (target : ℂ) ∧ M 1 = (target : ℂ) := by
  intro M target
  let k₀ (d : UnitTorus) := (taggedFreePropagator4 1 (r^2) d).toNNReal
  let h₀ (d : UnitTorus) := 2*r^2*compactTorusHeat4 1 (r^2) d
  have hTable : (taggedThirdRawConnectorMass4 k₀ h₀ 0, taggedThirdRawConnectorMass4 k₀ h₀ 1,
      taggedThirdRawConnectorMass4 k₀ h₀ 2) =
      (taggedHeatI 1 (r^2)+taggedHeatJ 1 (r^2), taggedHeatI 1 (r^2)+taggedHeatJ 1 (r^2),
        2*taggedHeatI 1 (r^2)) :=
    taggedThirdFreeRawConnectorMass4_table 1 (sq_pos_of_pos hr)
  rcases Prod.mk.inj hTable with ⟨h0,hRest⟩
  rcases Prod.mk.inj hRest with ⟨h1,h2⟩
  have h (q : Fin 3) (hq : taggedThirdRawConnectorMass4 k₀ h₀ q =
      taggedHeatI 1 (r^2)+taggedHeatJ 1 (r^2)) : M q = (target : ℂ) := by
    dsimp only [M]
    rw [physicalThirdUpwardMass_placement hm hα hα₁ hr hr₁,taggedThirdMassiveAnchoredMass4_eq_free]
    change Complex.exp (-m*(r^2:ℝ)) * (taggedThirdRawConnectorMass4 k₀ h₀ q : ℝ) = _
    rw [hq]
    simp only [target,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]
    ring_nf
  exact ⟨h 0 h0,h 1 h1⟩

end FixedMass

