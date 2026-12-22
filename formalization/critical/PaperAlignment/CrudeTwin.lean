import PaperAlignment.CrudeInterval

/-! Local recovery of a complex reading on the admissible part. -/
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {S : Set α} {hm : m ≤ m₀}

theorem complex_interval (hs : MeasurableSet S) {X : α → ℂ} {E : α → ℝ}
    (hx : AEStronglyMeasurable X (μ.restrict S)) (he : AEStronglyMeasurable E μ)
    (h : ∀ᵐ z ∂law μ hm, z.1 ∈ S → z.2 ∈ S → ‖X z.1 - X z.2‖ ≤ E z.1 + E z.2) :
    ∃ Y : α → ℂ, Measurable[m] Y ∧ ∀ᵐ z ∂μ, z ∈ S → ‖X z - Y z‖ ≤ 2*E z := by
  let Z := hx.mk X
  let F := he.mk E
  have hz : Measurable Z := hx.stronglyMeasurable_mk.measurable
  have hf : Measurable F := he.stronglyMeasurable_mk.measurable
  have hu := (ae_restrict_iff' hs).mp hx.ae_eq_mk
  have hv := hu.and he.ae_eq_mk
  have hh : ∀ᵐ z ∂law μ hm, z.1 ∈ S → z.2 ∈ S → ‖Z z.1 - Z z.2‖ ≤ F z.1 + F z.2 := by
    filter_upwards [h,(first μ hm).quasiMeasurePreserving.ae hv,
      (second μ hm).quasiMeasurePreserving.ae hv] with z h h₁ h₂ hs₁ hs₂
    unfold Z F
    rw [←h₁.1 hs₁,←h₂.1 hs₂,←h₁.2,←h₂.2]
    exact h hs₁ hs₂
  have one (f : ℂ → ℝ) (hf' : Measurable f) (hn : ∀ x y, f y - f x ≤ ‖x - y‖) :
      ∃ Y : α → ℝ, Measurable[m] Y ∧ ∀ᵐ z ∂μ, z ∈ S → |f (Z z) - Y z| ≤ F z := by
    refine real_interval (hm:=hm) hs (hf'.comp hz) hf ?_
    filter_upwards [hh] with z h' hs₁ hs₂
    change f (Z z.2) - F z.2 ≤ f (Z z.1) + F z.1
    linarith only [hn (Z z.1) (Z z.2),h' hs₁ hs₂]
  obtain ⟨R,hR,hr⟩ := one Complex.re Complex.continuous_re.measurable (by
    intro x y
    rw [← Complex.sub_re,norm_sub_rev]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _))
  obtain ⟨I,hI,hi⟩ := one Complex.im Complex.continuous_im.measurable (by
    intro x y
    rw [← Complex.sub_im,norm_sub_rev]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _))
  refine ⟨fun z => ⟨R z,I z⟩,?_,?_⟩
  · have hc : Continuous (fun x : ℝ × ℝ => (⟨x.1,x.2⟩ : ℂ)) := by
      have hh : (fun x : ℝ × ℝ => (⟨x.1,x.2⟩ : ℂ)) =
          fun x => (x.1:ℂ) + (x.2:ℂ) * Complex.I := by
        funext x
        apply Complex.ext <;> simp
      rw [hh]
      fun_prop
    exact hc.measurable.comp (hR.prodMk hI)
  filter_upwards [hr,hi,hv] with z h₁ h₂ hz hs'
  rw [hz.1 hs',hz.2,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h₁ hs') (h₂ hs'))

end Critical.Tangent.Even.Pieces.Twin
