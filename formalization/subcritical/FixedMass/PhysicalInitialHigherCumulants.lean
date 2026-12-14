import FixedMass.PhysicalInitialCumulantNear
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.CumulantNearFarGain

/-! Weighted third and higher cumulant initialization from the actual
initial effective potential and the short-range independence estimate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1600000 in
theorem UnitTorusMollifier.exists_initialHigherCumulant_weighted_le (φ : UnitTorusMollifier)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (hS : 0 ≤ S) {k : ℕ} (hk : 3 ≤ k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength counterterm : ℝ}
      (hε : 0 < ε), ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*(coupling strength ε)^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      let r := c*ε
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let V (ω : Ω) := effectivePotential K (U.operator ω)
      let g := coupling strength ε
      ordinaryCumulantNorm k r (physicalRelativeCumulant P ht (fun _ ↦ V) e) ≤
        C*(1-Real.log g)^(4*(2*k-1)+8)*g^(k+1) := by
  have hk₀ : 0 < k := by omega
  have hCard : 2 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
  have hA : 0 ≤ φ.radius/c := div_nonneg φ.radius_nonneg hc.le
  obtain ⟨M,hM,hNear⟩ := φ.exists_initialCumulant_near_error_le hm hδ hδsmall hα hc hB hS (Fin k) hCard
  obtain ⟨D,γ,hD,hγ,hFar⟩ := exists_physicalRelativeScreenedCumulant_global_decay
    (P := P) hm (show 0 < 3*δ by positivity) hα hA e
  obtain ⟨A,hA₀,hInt⟩ := exists_ordinaryCumulantNorm_le_of_near_far hγ k (k+1) hk₀
  refine ⟨A*(M+D),by positivity,?_⟩
  intro W ε strength counterterm hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime r ht U K V g
  have hr : 0 < r := mul_pos hc hε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let F := physicalRelativeCumulant P ht (fun _ ↦ V) e
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hFm : Measurable F := measurable_physicalRelativeCumulant P ht (fun _ ↦ V) e
    (fun _ ↦ hV)
  have hNear' (z : Fin (2*k-1) → UnitTorus) : ‖F z‖ ≤ (M*g^(k+1))/(r^6)^k := by
    let a := Fin.cons 0 z ∘ e
    let X (i : Fin k) (ω : Ω) := physicalHeatSmoothedKernel ht (V ω) (a (i,false),a (i,true))
    let Y (i : Fin k) (ω : Ω) := physicalHeatSmoothedKernel ht
      (torusMultiplication (rawPotential strength ε (φ.sample W ε ω))) (a (i,false),a (i,true))
    have hYeq : Y = (fun i ω ↦ ((physicalHeatSmoothedKernel ht
        (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (a (i,false),a (i,true))).re : ℂ)) := by
      funext i ω
      have h := (physicalHeatSmoothedKernel_rawPotential_re_eq ht strength ε (φ.sample W ε ω)
        (a (i,false)) (a (i,true))).symm
      simpa only [Y,g,φ.rawPotential_sample_eq_smul W strength ε ω] using h
    have hY : uvOrderedCumulant P Y = 0 := by
      rw [hYeq]
      exact physicalInitialLinearHeatCumulant_eq_zero φ W hε ht g (⟨0,hk₀⟩ : Fin k)
        (fun i ↦ a (i,false)) (fun i ↦ a (i,true)) (by simpa only [Fintype.card_fin] using hk)
    have h := hNear W hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime
      (fun i ↦ a (i,false)) (fun i ↦ a (i,true))
    change ‖uvOrderedCumulant P X-uvOrderedCumulant P Y‖ ≤ _ at h
    rw [hY,sub_zero,Fintype.card_fin] at h
    change ‖uvOrderedCumulant P X‖ ≤ _
    refine h.trans_eq ?_
    rw [inv_pow,inv_pow,div_eq_mul_inv]
    ring
  let L := logCutoff ε
  let q : Fin 0 → ScreeningRadius := Fin.elim0
  let μ := physicalScreeningProductLaw P L q
  let U' := physicalScreeningOnProduct m hm U q
  let V' (ω : Ω × (Fin 0 → UnitTorusCandidate)) := effectivePotential K (U'.operator ω)
  have hGap (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hGap' : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr (3*δ) (U'.operator ω) :=
    .of_forall fun ω ↦ by
      rw [show U'.operator ω = U.operator ω.1 from physicalScreeningOnProduct_empty_operator hm U q ω]
      exact hGap ω.1
  have hReach : screeningScheduleInputReach q + ε*φ.radius ≤ (φ.radius/c)*r := by
    rw [show screeningScheduleInputReach q = 0 by simp [screeningScheduleInputReach],zero_add]
    exact le_of_eq (by dsimp only [r]; field_simp [hc.ne']; ring)
  have hFar' (z : Fin (2*k-1) → UnitTorus) :
      ‖F z‖ ≤ (D/(r^6)^k)*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
    have h := hFar φ W hB.le hε hr hr₁ hπ hTime strength counterterm L q hReach
      (fun _ ↦ false) z hGap'
    have hnorm : ‖physicalRelativeCumulant μ ht (fun _ ↦ V') e z‖ ≤
        D*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r)))/(r^6)^k := by
      simpa only [Bool.false_eq_true,if_false,Finset.prod_const,Finset.card_univ,Fintype.card_fin,neg_mul] using h
    have hEq : physicalRelativeCumulant μ ht (fun _ ↦ V') e z = F z :=
      physicalRelativeCumulant_empty_schedule_eq hm hr ht U L q e z
    rw [← hEq]
    exact hnorm.trans_eq (by ring)
  exact hInt hr hg hg₁ hM hD F hFm hNear' hFar'

end FixedMass
