import PaperAlignment.KineticChartSource
import FixedMass.RareOrdinaryBoundedFormDomain

noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
set_option maxHeartbeats 960000
set_option maxRecDepth 3100


open Form (H)

theorem source_orthogonal {f : H} (h : ∀ u, ⟪source u,f⟫_ℝ = 0) : f = 0 := by
  have he : hasWeakNegativeLaplacian4 f (-f:H) := by
    intro k
    have hu := h k
    rw [source,inner_add_left,real_inner_comm f k.asLp,real_inner_comm f k.negativeLaplacianAsLp] at hu
    have h₁ : (∫ x, f x * k.negativeLaplacian x) = ⟪f,k.negativeLaplacianAsLp⟫_ℝ := by
      rw [Form.pairing]
      apply integral_congr_ae
      have hk : ⇑k.negativeLaplacianAsLp =ᵐ[volume] k.negativeLaplacian := MemLp.coeFn_toLp _
      filter_upwards [hk] with x hx
      rw [hx]
    have h₂ : (∫ x, (-f:H) x * k.value x) = ⟪-f,k.asLp⟫_ℝ := by
      rw [Form.pairing]
      exact integral_congr_ae ((test_coe k).mono (fun x hx => congrArg ((-f:H) x * ·) hx.symm))
    rw [h₁,h₂,inner_neg_left]
    linarith only [hu]
  have hl := memLp_four_of_weak_negativeLaplacian_two talenti_sharp_sobolev_four f (-f) he
  let z : X → ℝ := 0
  obtain ⟨du,_,_,hp⟩ := rare_form_energy_of_L4_weakEquation f (-f) z z MemLp.zero hl
    zero_lt_one (.of_forall fun _ => le_rfl) (by simp [z])
    (by simpa only [rareFormFirstSource,z,Pi.zero_apply,mul_zero,zero_mul,sub_zero,add_zero] using he)
  rw [← Form.pairing (-f) f,inner_neg_left,real_inner_self_eq_norm_sq] at hp
  simp only [z,Pi.zero_apply,zero_mul,integral_zero,mul_zero,add_zero] at hp
  have hg : 0 ≤ gradientEnergy4 (fun i => du i) :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [hg,hp]) (sq_nonneg _)))

theorem source_dense :
    (Submodule.span ℝ (Set.range source)).topologicalClosure = ⊤ := by
  have hh : (Submodule.span ℝ (Set.range source))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    change f = 0
    exact (source_orthogonal (fun u =>
      hf (source u) (Submodule.subset_span (mem_range_self u))))
  rw [← Submodule.orthogonal_orthogonal_eq_closure,hh]
  rw [eq_top_iff]
  intro x _ y hy
  change y = 0 at hy
  rw [hy,inner_zero_left]

end Critical.Modes.Anisotropic
