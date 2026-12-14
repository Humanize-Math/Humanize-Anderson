import FixedMass.PhysicalInitialProjectedAtOutput
import FixedMass.PhysicalInitialCovarianceAccurate
import FixedMass.PhysicalCouplingLogRates

/-! The projected initial covariance has a uniform quadratic leading bound, with two powers of decay at the later observation radius. -/

open Filter Function MeasureTheory PAM4D
open scoped FixedMass Classical Topology

noncomputable section
namespace FixedMass

local instance physicalInitialProjectedCovarianceUniformUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1800000 in
theorem UnitTorusMollifier.eventually_physicalInitialProjectedCovarianceAtOutput_uniform
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c B strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hc : 0 < c) (hB : 0 < B) (hSize : B*c^2 ≤ 1/8)
    (hStrength : 0 < strength) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 ≤ S →
      ∀ᶠ ε in cutoffFilter, ∀ (hε : 0 < ε) (counterterm : ℝ),
      |counterterm| * (c*ε)^2 ≤ S*(coupling strength ε)^2 →
      ∀ {R : ℝ} (hR : c*ε ≤ R),
      let r := c*ε
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let L := logCutoff ε
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let ht := mul_pos hα (sq_pos_of_pos ((mul_pos hc hε).trans_le hR))
      let F (z : Fin 3 → UnitTorus) := physicalOrdinaryScheduleCumulant
        (r₀ := r) P hm ht U L q 2 0 (Fin.cons 0 z ∘ coarseCovarianceOrder)
      ordinaryCumulantNorm 2 R (removeCumulantDiagonal (α*R^2) F) ≤
        C*(r/R)^2*(coupling strength ε)^2 := by
  obtain ⟨A,hA,hStart⟩ := φ.exists_initialCovariance_weighted_le (P := P) hm hδ hδsmall hα hc hB coarseCovarianceOrder
  obtain ⟨D,hD,hTransport⟩ := exists_physicalInitialProjectedAtOutput_le hα 2 coarseCovarianceOrder
  obtain ⟨J,hJ,hProj⟩ := scaledCumulantNorm_removeDiagonal_le (L := 1) (n := 3) hα
  refine ⟨D*J*(A+1),by positivity,?_⟩
  intro S hS
  obtain ⟨C,hC,hInitial⟩ := hStart hS
  obtain ⟨Klog,hK,hLog⟩ := eventually_logCoupling_le_logCutoff hStrength 20
  have hDecay := ((tendsto_logCutoff_power_mul_coupling strength 20).const_mul (C*Klog)).eventually_le_const
    (by norm_num : C*Klog*0 < 1)
  have he : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hrLim : Tendsto (fun ε : ℝ ↦ c*ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul c
  have hπLim : Tendsto (fun ε : ℝ ↦ 2*Real.pi*(c*ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using hrLim.const_mul (2*Real.pi)
  have hTimeLim : Tendsto (fun ε : ℝ ↦ 4*(α*(c*ε)^2)) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using ((hrLim.pow 2).const_mul α).const_mul 4
  have hClearLim : Tendsto (fun ε : ℝ ↦ ε*(2*(φ.radius+3))) cutoffFilter (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const (2*(φ.radius+3))
  have hgLim := coupling_tendsto_real_cutoff_zero strength
  have hSmallLim : Tendsto (fun ε ↦ S*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hgLim.pow 2).const_mul S
  filter_upwards [hLog,hDecay,he.eventually (Iio_mem_nhds zero_lt_one),
    hClearLim.eventually (Iio_mem_nhds zero_lt_one),hgLim.eventually_le_const zero_lt_one,
    hSmallLim.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    hrLim.eventually_le_const zero_lt_one,hπLim.eventually_le_const zero_lt_one,
    hTimeLim.eventually_le_const zero_lt_one] with ε hLogε hDecayε hε₁ hClear hg₁ hSmallε hr₁ hπ hTime
  intro hε counterterm hTermε R hR r q L U ht F
  have hr : 0 < r := mul_pos hc hε
  let U' := physicalScreeningOnProduct m hm U q
  let μ := physicalScreeningProductLaw P L q
  let t₀ := mul_pos hα (sq_pos_of_pos hr)
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V (ω : Ω × (Fin 0 → UnitTorusCandidate)) := effectivePotential K (U'.operator ω)
  have hGap₀ (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize (hTermε.trans hSmallε) (φ.sample W ε ω)
  have hGap (ω : Ω × (Fin 0 → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm hr (3*δ) (U'.operator ω) := by
    rw [physicalScreeningOnProduct_empty_operator hm U q ω]
    exact hGap₀ ω.1
  have hInit : (fun z : Fin 3 → UnitTorus ↦ physicalOrdinaryScheduleCumulant (r₀ := r)
      P hm t₀ U L q 2 0 (Fin.cons 0 z ∘ coarseCovarianceOrder)) =
      physicalRelativeCumulant μ t₀ (fun _ : Fin 2 ↦ V) coarseCovarianceOrder := by
    funext z
    exact congrFun (physicalOrdinaryScheduleCumulant_eq_radius P hm hr t₀ hr U L q 2 0
      (by rw [Real.exp_zero,one_mul])) (Fin.cons 0 z ∘ coarseCovarianceOrder)
  have hh := hTransport φ W hm hr hε hB.le (show 0 < 3*δ by positivity) strength counterterm L q hR hGap
  change ordinaryCumulantNorm 2 R (removeCumulantDiagonal (α*R^2) F) ≤
    D*((r/R)^2*(R/r)^(4-2*(2 : ℤ)))*ordinaryCumulantNorm 2 r
      (removeCumulantDiagonal (α*r^2) (fun z ↦ physicalOrdinaryScheduleCumulant
        (r₀ := r) P hm t₀ U L q 2 0 (Fin.cons 0 z ∘ coarseCovarianceOrder))) at hh
  rw [hInit] at hh
  norm_num only [zpow_zero,mul_one] at hh
  let g := coupling strength ε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  have hNear := hInitial W hε hε₁ hStrength hClear hg₁ hSize (hTermε.trans hSmallε)
    (by rwa [mul_comm]) hr₁ hπ hTime
  let V₀ (ω : Ω) := effectivePotential K (U.operator ω)
  let F₀ := physicalRelativeCumulant P t₀ (fun _ : Fin 2 ↦ V₀) coarseCovarianceOrder
  have hRep : physicalRelativeCumulant μ t₀ (fun _ : Fin 2 ↦ V) coarseCovarianceOrder = F₀ := by
    funext z
    exact physicalRelativeCumulant_empty_schedule_eq hm hr t₀ U L q coarseCovarianceOrder z
  have hRemainder : C*(1-Real.log g)^20*g^3 ≤ g^2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogε hC) hg.le
    have hd' : C*(1-Real.log g)^20*g ≤ 1 :=
      h.trans ((by ring : C*(Klog*(1+Real.log L)^20)*g = (C*Klog)*((1+Real.log L)^20*g)).le.trans hDecayε)
    exact (by ring : C*(1-Real.log g)^20*g^3 = (C*(1-Real.log g)^20*g)*g^2).le.trans
      ((mul_le_mul_of_nonneg_right hd' (sq_nonneg g)).trans_eq (one_mul _))
  have hF₀ : ordinaryCumulantNorm 2 r F₀ ≤ (A+1)*g^2 :=
    hNear.trans ((add_le_add_left hRemainder _).trans_eq (by ring))
  have hMeas (f : UnitTorusL2) : Measurable (fun ω ↦ V₀ ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  let d := (3*δ)/r^2
  have hd : 0 < d := div_pos (by positivity) (sq_pos_of_pos hr)
  let T := U.bound+U.bound^2*d⁻¹
  have hT : 0 ≤ T := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hd.le))
  have hBound (ω : Ω) : ‖V₀ ω‖ ≤ T := by
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hd _ (U.operator_inner_symmetric ω) (hGap₀ ω)).1
    exact h.trans (add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) 2) (inv_nonneg.mpr hd.le)))
  obtain ⟨hFMeas,E,hE⟩ := physicalRelativeCumulant_measurable_bounded P t₀ hT
    (fun _ : Fin 2 ↦ V₀) coarseCovarianceOrder (fun _ ↦ hMeas) (fun _ ↦ hBound)
  have hIt : Integrable F₀ := (integrable_const E).mono' hFMeas.aestronglyMeasurable (.of_forall hE)
  have hW := hProj hr (4-2*(2:ℤ)) F₀ hIt
  rw [hRep] at hh
  refine (hh.trans (mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_left hF₀ hJ))
    (mul_nonneg hD (sq_nonneg _)))).trans_eq ?_
  ring

end FixedMass
