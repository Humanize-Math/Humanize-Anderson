import Critical.AnnulusPrimitive
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option maxHeartbeats 210000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y B : α → ℝ} {G : α × X → ℝ}
local notation "γ" => μ.prod ρ

open scoped InnerProductSpace
open TopologicalSpace

namespace Turn
variable (r : Turn μ ρ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H →L[ℝ] Lp ℝ 2 (ρ.prod arc)) (D : α → H →L[ℝ] ℝ)

local instance (ρ : Measure X) : MeasurableSpace (Lp ℝ 2 (ρ.prod arc)) := borel _
local instance (ρ : Measure X) : BorelSpace (Lp ℝ 2 (ρ.prod arc)) := ⟨rfl⟩

variable [SeparableSpace (Lp ℝ 2 (ρ.prod arc))]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
private theorem by_distances {F : α → Lp ℝ 2 (ρ.prod arc)}
    (hm : ∀ u, Measurable (fun z => ‖F z - u‖)) : Measurable F := by
  apply measurable_of_isClosed
  intro S hc
  obtain ⟨U,hU,hcount,hd⟩ := (show IsSeparable S from .of_separableSpace S).exists_countable_dense_subset
  letI : Countable U := hcount.to_subtype
  have he : F ⁻¹' S =
      ⋂ n : ℕ, ⋃ u : U, {z | ‖F z - u.val‖ < 1 / ((n:ℝ) + 1)} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iInter,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro hz n
      obtain ⟨u,hu,h⟩ := Metric.mem_closure_iff.mp (hd hz)
        (1 / ((n:ℝ) + 1)) (by positivity)
      rw [dist_eq_norm] at h
      exact ⟨⟨u,hu⟩,h⟩
    · intro hh
      apply hc.closure_subset_iff.mpr hU
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨u,hu⟩ := hh n
      exact ⟨u,u.property,by rw [dist_eq_norm]; exact hu.trans hn⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun u =>
    measurableSet_lt (hm u) measurable_const


theorem measurable_section (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    AEStronglyMeasurable (r.vector Y) μ := by
  let S := {a | MemLp (r.pull Y a) 2 (ρ.prod arc)}
  have hs : ∀ᵐ a ∂μ, a ∈ S := r.section_mem hY hy
  let T := (toMeasurable μ Sᶜ)ᶜ
  have hm : MeasurableSet T := (measurableSet_toMeasurable μ _).compl
  have ht : T ⊆ S := compl_subset_comm.mp (subset_toMeasurable μ _)
  have he : ∀ᵐ a ∂μ, a ∈ T := by
    rw [ae_iff]
    change μ (toMeasurable μ Sᶜ)ᶜᶜ = 0
    rw [compl_compl,measure_toMeasurable]
    exact ae_iff.mp hs
  classical
  have hz : Measurable (T.indicator (r.vector Y)) := by
    apply by_distances (ρ:=ρ)
    intro u
    have hu : Measurable (fun p : α × (X × ℝ) => (r.pull Y p.1 p.2 - u p.2)^2) :=
      ((r.pull_meas hY).sub ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).pow_const 2
    let V := fun a => Real.sqrt (∫ y, (r.pull Y a y - u y)^2 ∂ρ.prod arc)
    have hv : Measurable V :=
      (hu.stronglyMeasurable.integral_prod_right' (ν := ρ.prod arc)).measurable.sqrt
    have hq : (fun a => ‖T.indicator (r.vector Y) a - u‖) = T.piecewise V (fun _ => ‖0-u‖) := by
      ext a
      by_cases ha : a ∈ T
      · rw [indicator_of_mem ha,piecewise_eq_of_mem _ _ _ ha]
        unfold V
        rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def]
        congr 1
        apply integral_congr_ae
        have hc : ⇑(r.vector Y a) =ᵐ[ρ.prod arc] r.pull Y a := by
          rw [vector,dif_pos (show MemLp (r.pull Y a) 2 (ρ.prod arc) from ht ha)]
          exact (show MemLp (r.pull Y a) 2 (ρ.prod arc) from ht ha).coeFn_toLp
        filter_upwards [Lp.coeFn_sub (r.vector Y a) u,hc] with y he hy
        rw [he,Pi.sub_apply,hy]
        simp [pow_two]
      simp [ha]
    rw [hq]
    exact hv.piecewise hm measurable_const
  exact hz.aestronglyMeasurable.congr (he.mono fun a ha => indicator_of_mem ha _)

theorem measurable_primitive (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    AEStronglyMeasurable (r.primitive J Y) μ :=
  J.adjoint.continuous.comp_aestronglyMeasurable (r.measurable_section hY hy)

end Turn
end Critical.Tangent
