import PaperAlignment.MajSeries

/-! Conditional expectation on an arbitrary real Hilbert space.
Only the range of the conditional expectation needs countably
many supporting linear functionals. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 920000

variable {α H : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {X : α → H} {F : α → ℝ}
  {μ : Measure α} [IsProbabilityMeasure μ]

theorem cond_hilbert (hm : m ≤ m₀) (hx : Integrable X μ) (hf : Integrable F μ)
    (hu : ∀ᵐ z ∂μ, ‖X z‖ ≤ F z) :
    ∀ᵐ z ∂μ, ‖μ[X | m] z‖ ≤ μ[F | m] z := by
  have he : StronglyMeasurable[m] (μ[X | m]) := stronglyMeasurable_condExp
  have hi : Integrable (μ[X | m]) μ := integrable_condExp
  have hl (v : H) : ∀ᵐ z ∂μ, ⟪v,μ[X | m] z⟫_ℝ ≤ ‖v‖* μ[F | m] z := by
    have hh : (fun z => ⟪v,μ[X | m] z⟫_ℝ) =ᵐ[μ] μ[fun z => ⟪v,X z⟫_ℝ | m] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hm (hx.const_inner v)
        (fun _ _ _ => (hi.const_inner v).integrableOn) ?_ ?_
      · intro s hs _
        rw [integral_inner hi.integrableOn,integral_inner hx.integrableOn,setIntegral_condExp hm hx hs]
      · exact ((innerSL ℝ v).continuous.comp_stronglyMeasurable he).aestronglyMeasurable
    have hm' : (fun z => ⟪v,X z⟫_ℝ) ≤ᵐ[μ] ‖v‖ • F := by
      filter_upwards [hu] with z hz
      exact ((Real.le_norm_self _).trans (norm_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    have ht := condExp_mono (m := m) (hx.const_inner v) (hf.const_mul ‖v‖) hm'
    filter_upwards [hh,ht,condExp_smul (μ := μ) ‖v‖ F m] with z hz h h'
    exact hz.le.trans (h.trans h'.le)
  have hn : ∀ᵐ z ∂μ, 0 ≤ μ[F | m] z :=
    condExp_nonneg (hu.mono fun _ h => (norm_nonneg _).trans h)
  obtain ⟨S,hS,hs⟩ := he.isSeparable_range
  filter_upwards [(ae_ball_iff hS).mpr (fun v _ => hl v),hn] with z hz hz'
  let u := μ[X | m] z
  have hc : IsClosed {v | ⟪v,u⟫_ℝ ≤ ‖v‖* μ[F | m] z} :=
    isClosed_le (continuous_id.inner continuous_const) (continuous_norm.mul continuous_const)
  have hv : ⟪u,u⟫_ℝ ≤ ‖u‖ * μ[F | m] z :=
    closure_minimal (s := S) (fun v h => hz v h) hc (hs (mem_range_self z))
  rw [real_inner_self_eq_norm_sq,sq] at hv
  rcases (norm_nonneg u).eq_or_lt with h|h
  · exact h.symm.trans_le hz'
  exact le_of_mul_le_mul_left hv h

#print axioms cond_hilbert
end Critical.Majorant