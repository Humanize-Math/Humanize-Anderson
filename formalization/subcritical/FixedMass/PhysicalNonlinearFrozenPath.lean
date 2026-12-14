import FixedMass.PhysicalNonlinearFlowTimeMeasurable
import FixedMass.OrdinaryCumulantFlow

/-! The actual nonlinear pairing along one logarithmic-time interval
with fixed screening. The inverse-selected field is jointly measurable
also on samples outside the gap event. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem measurable_ordinaryEffectivePath_apply_parameter {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hB : 0 ≤ B)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ B)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f)) (f : UnitTorusL2) :
    Measurable (fun p : ℝ × Ω ↦ ordinaryEffectivePath hm r₀ U p.1 p.2 f) := by
  let F (s : ℝ) (ω : Ω) : UnitTorusOperator := U ω*cutoffGreenLog m hm r₀ s
  have hK : Continuous (cutoffGreenLog m hm r₀) :=
    continuous_iff_continuousAt.2 (fun s ↦ (hasDerivAt_cutoffGreenLog hm hr₀ s).continuousAt)
  have hFC (ω : Ω) : Continuous (fun s ↦ F s ω) := continuous_const.mul hK
  have hFM (s : ℝ) : Measurable (F s) := by
    change Measurable (fun ω ↦ U ω*cutoffGreenPath m hm (cutoffTime r₀ s))
    rw [cutoffGreenPath_of_pos hm (cutoffTime_pos hr₀ s)]
    exact measurable_mul_cutoffGreen_of_apply U hB hU hApply
      m (cutoffTime r₀ s) hm (cutoffTime_pos hr₀ s)
  have hF : Measurable (uncurry F) := measurable_uncurry_of_continuous_of_measurable hFC hFM
  let R (p : ℝ × Ω) := Ring.inverse (1-F p.1 p.2)
  have hSub : Continuous (fun A : UnitTorusOperator ↦ 1-A) := continuous_const.sub continuous_id
  have hR : Measurable R := measurable_unitTorusOperator_inverse.comp (hSub.measurable.comp hF)
  have hUf : Measurable (fun p : ℝ × Ω ↦ U p.2 f) := (hApply f).comp measurable_snd
  exact measurable_operator_apply_random R (fun g ↦ hR.apply_continuousLinearMap g) hUf

def physicalFrozenNonlinearPairing {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α)
    (U : Ω → UnitTorusOperator) (ψ : ℝ × (UnitTorus × UnitTorus) → ℝ)
    (S : Set UnitTorus) (s : ℝ) (ω : Ω) : ℝ :=
  let ρ := r₀*Real.exp s
  let hρ := mul_pos hr₀ (Real.exp_pos s)
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  ∫ p in S ×ˢ univ, ψ (s,p)*
    physicalNonlinearFlowKernel ht m ρ α (ordinaryEffectivePath hm r₀ U s ω) p.1 p.2
    ∂(volume : Measure UnitTorus).prod volume

set_option maxHeartbeats 1300000 in
theorem measurable_physicalFrozenNonlinearPairing {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ α B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hB : 0 ≤ B)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ B)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (ψ : ℝ × (UnitTorus × UnitTorus) → ℝ) (hψ : Measurable ψ) (S : Set UnitTorus) :
    Measurable (uncurry (physicalFrozenNonlinearPairing hm hr₀ hα U ψ S)) := by
  let X := UnitTorus × UnitTorus
  let Z := ℝ × Ω
  let ρ (p : Z) := r₀*Real.exp p.1
  let t (p : Z) := α*(ρ p)^2
  have hρ : Measurable ρ := (Real.continuous_exp.measurable.comp measurable_fst).const_mul _
  have ht : Measurable t := (hρ.pow_const _).const_mul _
  have ht₀ (p : Z) : 0 < t p := mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos p.1)))
  let V (p : Z) := ordinaryEffectivePath hm r₀ U p.1 p.2
  have hV (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    measurable_ordinaryEffectivePath_apply_parameter hm hr₀ hB U hU hApply f
  let F (p : X × Z) := physicalNonlinearFlowKernel (ht₀ p.2) m (ρ p.2) α (V p.2) p.1.1 p.1.2
  have hF : Measurable F := measurable_physicalNonlinearFlowKernel_parameter m α ρ t hρ ht ht₀ V hV
  let G (p : Z × X) := ψ (p.1.1,p.2)*F p.swap
  have hΨ : Measurable (fun p : Z × X ↦ (p.1.1,p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hSwap : Measurable (Prod.swap : Z × X → X × Z) := measurable_swap
  have hG : Measurable G := (hψ.comp hΨ).mul (hF.comp hSwap)
  let ν : Measure X := ((volume : Measure UnitTorus).prod (volume : Measure UnitTorus)).restrict (S ×ˢ univ)
  change Measurable (fun p : Z ↦ ∫ x, G (p,x) ∂ν)
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end FixedMass
