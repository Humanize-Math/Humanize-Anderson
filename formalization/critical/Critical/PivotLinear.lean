import Critical.PivotSecants

/-! Choose a samplewise linear version using a deterministic basis.
Only the values on the regular samples are used for differentiation. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 320000

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    {μ : Measure Ω} {x : E} {f : E → Ω → F} {D : E → Ω → F}

variable {ι : Type*}

def onBasis (b : Basis ι ℝ E) (D : E → Ω → F) (z : Ω) : E →ₗ[ℝ] F :=
  b.constr ℝ (fun i => D (b i) z)

theorem StrictLimits.linear (h : StrictLimits μ f x D) (b : Basis ι ℝ E) (v : E) :
    ∀ᵐ z ∂μ, onBasis b D z v = D v z := by
  let S : Submodule ℝ E := {
    carrier := {u | ∀ᵐ z ∂μ, onBasis b D z u = D u z}
    zero_mem' := by
      simp only [mem_setOf_eq]
      filter_upwards [h.shift 0 0 1] with z hz
      simp only [one_smul,add_zero] at hz
      rw [map_zero]
      exact add_left_cancel ((add_zero (D 0 z)).trans hz)
    add_mem' := by
      intro u v hu hv
      simp only [mem_setOf_eq] at hu hv ⊢
      filter_upwards [h.shift u v 1,hu,hv] with z hz hu' hv'
      simp only [one_smul] at hz
      rw [map_add,hu',hv',hz]
    smul_mem' := by
      intro c u hu
      simp only [mem_setOf_eq] at hu ⊢
      filter_upwards [h.shift 0 u c,h.shift 0 0 1,hu] with z hz h₀ hu'
      simp only [one_smul,add_zero] at h₀
      have hh := add_left_cancel ((add_zero (D 0 z)).trans h₀)
      rw [zero_add,← hh,zero_add] at hz
      rw [map_smul,hu',hz]
  }
  have hs : Submodule.span ℝ (range b) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change ∀ᵐ z ∂μ, onBasis b D z (b i) = D (b i) z
    exact .of_forall fun z => by simp [onBasis]
  rw [b.span_eq] at hs
  exact hs (by trivial : v ∈ (⊤ : Submodule ℝ E))

end Critical.Tangent
