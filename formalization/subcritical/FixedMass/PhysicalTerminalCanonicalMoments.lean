import FixedMass.PhysicalTerminalGapTestMoment
import FixedMass.PhysicalCoupledPoissonCanonicalLawPullback
import FixedMass.QuadraticTightnessNoiseHeat

/-! The screened inverse gap makes every fixed moment of the actual
terminal observation integrable at all sufficiently small cutoffs. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalMoments_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem TerminalOperatorInput.integrable_effectiveObservation_pow_of_gap
    {Ω ι J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} {m δ : ℝ} {hm : 0 < m} (hδ : 0 < δ)
    (data : TerminalOperatorInput P l m hm) (g : ι → ℝ)
    (s : Finset J) (f : J → UnitTorusL2)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ℓ : RealTorusL2) (b : ι → ℝ)
    (i : ι) (hτ₁ : data.τ i ≤ 1) (hGap : ∀ᵐ ω ∂P, ∀ v : UnitTorusDomain,
      (δ/data.τ i)*‖(v : UnitTorusL2)‖^2 ≤
        (⟪(v : UnitTorusL2),screenedOperator m (data.τ i) hm (data.τ_pos i) (data.U i ω) v⟫_ℂ).re)
    (k : ℕ) :
    Integrable (fun ω ↦ data.effectiveObservation g s f (fun i ω ↦ W.evaluate ℓ ω+b i) i ω ^ k) P := by
  let Y := data.effectiveObservation g s f (fun j _ ↦ b j) i
  let G := bareGreen m hm
  let K := cutoffGreen m (data.τ i) hm (data.τ_pos i)
  let q (j : J) := terminalLowProjection (data.τ i) (f j)
  let u (j : J) := G (q j)
  let C (j : J) := ((1+δ⁻¹)*(1+m⁻¹)^2)*(data.τ i)⁻¹*‖q j‖^2
  let C₀ := ‖(g i)⁻¹‖*((∑ j ∈ s, C j)+‖(terminalTrace s f G).re‖)+‖b i‖
  have hYm : Measurable Y := data.measurable_effectiveObservation g s f (fun j _ ↦ b j) (fun _ ↦ measurable_const) i
  have hYtop : MemLp Y ⊤ P := by
    refine memLp_top_of_bound hYm.aestronglyMeasurable C₀ ?_
    filter_upwards [hGap] with ω hω
    let V := effectivePotential K (data.U i ω)
    have hTrace : terminalTrace s q (G * V * G) = ∑ j ∈ s, ⟪u j, V (u j)⟫_ℂ := by
      unfold terminalTrace
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ContinuousLinearMap.mul_apply,← bareGreen_inner_symmetric m hm,u,G]
    have hY : Y ω = (g i)⁻¹*((∑ j ∈ s, (⟪u j,V (u j)⟫_ℂ).re)+(terminalTrace s f G).re)+b i := by
      change (g i)⁻¹*(terminalTrace s q (G * V * G)+terminalTrace s f G).re+b i = _
      rw [hTrace,Complex.add_re,Complex.re_sum]
    rw [hY]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right ?_ _)) (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (Complex.abs_re_le_norm _).trans ?_
    exact norm_effectivePotential_greenPairing_le_of_screeningGap hm (data.τ_pos i) hτ₁ hδ (data.U i ω)
      (data.symmetric_U i ω) hω (q j)
  have hW : MemLp (W.evaluate ℓ) (k : ℝ≥0∞) P :=
    ⟨(W.measurable_evaluate ℓ).aestronglyMeasurable,
      (whiteNoise_terminal_eLpNorm_nat_le W ℓ k).trans_lt ENNReal.ofReal_lt_top⟩
  have hZ : (fun ω ↦ data.effectiveObservation g s f (fun i ω ↦ W.evaluate ℓ ω+b i) i ω) =
      fun ω ↦ Y ω+W.evaluate ℓ ω := by
    funext ω
    unfold Y TerminalOperatorInput.effectiveObservation
    ring
  simp_rw [congrFun hZ]
  have hM : MemLp (fun ω ↦ Y ω+W.evaluate ℓ ω) (k : ℝ≥0∞) P :=
    (hYtop.mono_exponent le_top).add hW
  refine hM.integrable_norm_pow'.mono' ((hYm.add (W.measurable_evaluate ℓ)).pow_const k).aestronglyMeasurable ?_
  exact ae_of_all _ fun ω ↦ by rw [norm_pow]

end
end FixedMass
