import FixedMass.PhysicalInitialProjectedAtOutput
import FixedMass.PhysicalMeanGeneratorSpatial
import PAM4D.SignedPhysicalMean

/-! The projected mean at the microscopic end of the actual screening path. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalInitialProjectedMeanUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1600000 in
theorem UnitTorusMollifier.exists_physicalInitialProjectedMean_le (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      ∀ {R : ℝ} (hR : c*ε ≤ R),
      let r := c*ε
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let hT := mul_pos hα (sq_pos_of_pos ((mul_pos hc hε).trans_le hR))
      let F (z : Fin 1 → UnitTorus) := physicalOrdinaryScheduleCumulant
        (r₀ := r) P hm hT U (logCutoff ε) q 1 0 (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2) F) ≤
        C*(coupling strength ε+r^2 * |counterterm|)^2 := by
  obtain ⟨A,hA,hInit⟩ := φ.exists_initialMean_remove_diagonal_le hm hδ hδsmall hα hc
  obtain ⟨D,hD,hTransport⟩ := exists_physicalInitialProjectedAtOutput_le hα 1 physicalMeanEndpointOrder
  refine ⟨D*A,mul_nonneg hD hA,?_⟩
  intro Ω _ P _ W B ε strength counterterm hB hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime R hR
    r q U hT F
  have hr : 0 < r := mul_pos hc hε
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let U' := physicalScreeningOnProduct m hm U q
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V (ω : Ω) := effectivePotential K (U.operator ω)
  let A₀ (y : UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (V ω) (0,y) ∂P
  let G (z : Fin 1 → UnitTorus) := A₀ (z 0)
  have hGap₀ (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hGap (ω : Ω × (Fin 0 → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm hr (3*δ) (U'.operator ω) := by
    rw [physicalScreeningOnProduct_empty_operator hm U q ω]
    exact hGap₀ ω.1
  have hInput (z : Fin 1 → UnitTorus) : physicalOrdinaryScheduleCumulant
      (r₀ := r) P hm ht U (logCutoff ε) q 1 0 (Fin.cons 0 z ∘ physicalMeanEndpointOrder) = G z := by
    rw [physicalOrdinaryScheduleCumulant_eq_radius P hm hr ht hr U (logCutoff ε) q 1 0 (by rw [Real.exp_zero,one_mul])]
    change physicalRelativeCumulant (physicalScreeningProductLaw P (logCutoff ε) q) ht
      (fun _ : Fin 1 ↦ effectivePotential K ∘ U'.operator) physicalMeanEndpointOrder z = _
    have h := physicalRelativeCumulant_empty_schedule_eq (P := P) hm hr ht U
      (logCutoff ε) q physicalMeanEndpointOrder z
    change _ = physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder z at h
    have hG : physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder z = G z := by
      change _ = ∫ ω,physicalHeatSmoothedKernel ht (V ω) (0,z 0) ∂P
      exact @physicalRelativeCumulant_mean_eq_expectedHeatKernel Ω _ P (α*r^2) ht V z
    exact h.trans hG
  let e := MeasurableEquiv.funUnique (Fin 1) UnitTorus
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique volume (Fin 1)
  have hm₀ : (∫ z,G z) = ∫ y,A₀ y := he.integral_comp' A₀
  have hg (z : Fin 1 → UnitTorus) : removeCumulantDiagonal (α*r^2) G z =
      A₀ (e z)-(∫ y,A₀ y)*(compactTorusHeat4 1 ((α*r^2)+(α*r^2)) (e z) : ℂ) := by
    simp only [removeCumulantDiagonal,compactDiagonalProjection4,G]
    rw [show (∫ y,G y) = ∫ y,A₀ y from hm₀,compactDiagonalProfile4_one_eq_physical ht]
    rfl
  have hw (z : Fin 1 → UnitTorus) : uvScaledExteriorWeight r 8 z = uvScaledRelativeWeight r 8 (e z) := by
    have hRange : Set.range z = {z 0} := by
      ext y
      simp only [Set.mem_range,Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,rfl⟩
        rw [show i = 0 by exact Subsingleton.elim _ _]
      · rintro rfl
        exact ⟨0,rfl⟩
    let b := Fin.cons (α := fun _ ↦ UnitTorus) 0 z
    have hd : uvVertexDiameter b = Metric.diam (Set.range b) := by
      apply le_antisymm
      · unfold uvVertexDiameter
        exact Finset.sup'_le _ _ fun p _ ↦ Metric.dist_le_diam_of_mem (Set.finite_range b).isBounded
          (Set.mem_range_self p.1) (Set.mem_range_self p.2)
      · refine Metric.diam_le_of_forall_dist_le (uvVertexDiameter_nonneg _) ?_
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        exact Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ dist (b p.1) (b p.2)) (Finset.mem_univ (i,j))
    unfold uvScaledExteriorWeight uvScaledRelativeWeight
    rw [show uvVertexDiameter (Fin.cons 0 z) = Metric.diam (Set.range (Fin.cons 0 z)) from hd,
      Fin.range_cons,hRange,Metric.diam_pair,dist_comm]
    rfl
  have hScale : ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2) G) ≤
      A*(coupling strength ε+r^2 * |counterterm|)^2 := by
    unfold ordinaryCumulantNorm scaledCumulantNorm
    norm_num only [Nat.cast_one,show (4-2*(1 : ℤ)) = 2 by decide,zpow_ofNat]
    simp_rw [hg,hw]
    let D₀ (y : UnitTorus) := uvScaledRelativeWeight r 8 y *
      ‖A₀ y-(∫ z,A₀ z)*(compactTorusHeat4 1 ((α*r^2)+(α*r^2)) y : ℂ)‖
    change r^2*(∫ z,D₀ (e z)) ≤ _
    rw [he.integral_comp' D₀]
    exact hInit W hB hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime
  have h := hTransport φ W hm hr hε hB (show 0 < 3*δ by positivity) strength counterterm (logCutoff ε)
    q hR hGap
  change ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2) F) ≤ D*((r/R)^2*(R/r)^(4-2*(1 : ℤ)))*
    ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2) (fun z ↦
      physicalOrdinaryScheduleCumulant (r₀ := r) P hm ht U (logCutoff ε) q 1 0
        (Fin.cons 0 z ∘ physicalMeanEndpointOrder))) at h
  have hFactor : (r/R)^2*(R/r)^2 = 1 := by field_simp [hr.ne',(hr.trans_le hR).ne']
  have hFactor' : (r/R)^2*(R/r)^(4-2*(1 : ℤ)) = 1 := by
    simpa only [show (4-2*(1 : ℤ)) = 2 by decide,zpow_ofNat] using hFactor
  rw [funext hInput] at h
  have hD' : D*((r/R)^2*(R/r)^(4-2*(1 : ℤ))) = D := by rw [hFactor',mul_one]
  exact h.trans ((congrArg (fun c ↦ c*ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2) G)) hD').le.trans
    ((mul_le_mul_of_nonneg_left hScale hD).trans_eq (mul_assoc _ _ _).symm))

end FixedMass
