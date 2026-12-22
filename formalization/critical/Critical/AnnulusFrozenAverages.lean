import Critical.AnnulusFrozenPick
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal
set_option maxHeartbeats 190000

variable {α Γ : Type} [MeasurableSpace α] [MeasurableSpace Γ]
    {μ : Measure α} [IsProbabilityMeasure μ] {p : ℕ} {B ε : ℝ}
    {F : Γ → α → ℝ}
namespace Bound

private theorem finite_image (ν : Measure Γ) [IsProbabilityMeasure ν]
    {n : ℕ} {u : Γ → Fin n} (hu : Measurable u) (f : Fin n → ℝ) :
    (∫ t, f (u t) ∂ν) = ∑ i, (ν.map u).real {i} * f i := by
  letI : IsProbabilityMeasure (ν.map u) := isProbabilityMeasure_map hu.aemeasurable
  have hi : Integrable f (ν.map u) :=
    (integrable_const (∑ i, ‖f i‖)).mono' (measurable_of_countable f).aestronglyMeasurable
      (.of_forall fun i => Finset.single_le_sum (f:=fun i => ‖f i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  rw [← integral_map hu.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype f hi]
  simp only [smul_eq_mul]

theorem convex_average (ν : Measure Γ) [IsProbabilityMeasure ν] [MeasureTheory.IsSeparable μ]
    (hp : p ≠ 0) (hm : Measurable (Function.uncurry F)) (hb : ∀ t, Bound μ p (F t) B)
    (he : 0 < ε) :
    ∃ (n : ℕ) (T : Fin n → Γ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      Bound μ p (fun z => (∫ t, F t z ∂ν) - ∑ i, w i * F (T i) z) ε := by
  obtain ⟨n,T,u,hu,ht⟩ := finite_sections ν hp hm hb he
  let v := T ∘ u
  have hv : Measurable v := (measurable_of_countable T).comp hu
  let w (i : Fin n) := (ν.map u).real {i}
  have hw : (∑ i, w i) = 1 := by
    simpa [w] using (finite_image ν hu (fun _ => 1)).symm
  refine ⟨n,T,w,fun _ => measureReal_nonneg,hw,?_⟩
  let R (x : α × Γ) := F x.2 x.1 - F (v x.2) x.1
  have h₀ := (hb (Classical.choice (Measure.nonempty_of_neZero ν))).pos
  have h₁ := sections (F:=fun x : α × Γ => F x.2 x.1) (ρ:=ν) hp h₀
    (hm.comp measurable_swap).aestronglyMeasurable hb
  have h₂ := sections (F:=fun x : α × Γ => F (v x.2) x.1) (ρ:=ν) hp h₀
    (hm.comp ((hv.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable
    (fun t => hb (v t))
  have hr : Bound (μ.prod ν) p R (B+B) := h₁.sub h₂ hp
  have hi := hr.mem.integrable_norm_pow hp
  have hu' : Bound (μ.prod ν) p R ε := by
    refine of_moment hp he.le hr.measured hi ?_
    rw [integral_prod_symm _ hi]
    exact ht
  have ha := hu'.avg hp
  have hh : (fun z => ∫ t, R (z,t) ∂ν) =ᵐ[μ]
      (fun z => (∫ t, F t z ∂ν) - ∑ i, w i * F (T i) z) := by
    filter_upwards [(h₁.integral hp).prod_right_ae,(h₂.integral hp).prod_right_ae] with z hz hz'
    unfold R
    rw [integral_sub hz hz']
    exact congrArg (_ - ·) (finite_image ν hu (fun i => F (T i) z))
  exact ⟨ha.pos,ha.measured.congr hh,(eLpNorm_congr_ae hh.symm).le.trans ha.upper⟩

end Bound
end Critical.Tangent.Even
