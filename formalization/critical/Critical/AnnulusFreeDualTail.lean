import Critical.AnnulusEvenExcess
import Critical.AnnulusEvenCore
import Critical.TangentSlotAvg

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 550000
variable {E : Type*} [NormedAddCommGroup E]
    {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {hm : m ≤ m₀}
    {X : α → E} {r D T : ℝ} {S : Set α}

private theorem dual_excess {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → α} (hf : MeasurePreserving F ν μ)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    {Z : Ω → E} (hz : Bound ν 256 Z D) :
    Bound ν 128 ((F ⁻¹' Sᶜ).indicator Z) (D * Real.exp (-T)) := by
  have he : ν.real (F ⁻¹' Sᶜ) ≤ Real.exp (-256*T) := by
    unfold Measure.real
    rw [← Measure.map_apply hf.measurable hs.compl,hf.map_eq]
    exact hp
  exact (hz.short _ he).indicator (hf.measurable hs.compl)

theorem safe_refresh [StandardBorelSpace α] [IsProbabilityMeasure μ]
    (hx : Bound μ 256 X D) (hs : MeasurableSet S)
    (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : (D+D)*Real.exp (-T) ≤ r)
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 128 (fun v => X v.1 - X v.2) r) :
    Bound (law μ hm) 128 (fun v => X v.1 - X v.2) (r+(r+r)) := by
  have hf := first μ hm
  have hs' := second μ hm
  have hD := (hx.lift _ hf).sub (hx.lift _ hs') (by decide)
  have hc := (h.bound (hD.measured.mono_measure Measure.restrict_le_self)).indicator (hs.prod hs)
  have h₁ := dual_excess hf hs hp hD
  have h₂ := dual_excess hs' hs hp hD
  refine (((hc.capped.split (h₁.norm.add h₂.norm (by decide)).capped (by decide) ?_).mono
    (add_le_add le_rfl (add_le_add hcost hcost))).bound hD.measured)
  · filter_upwards with z
    simp only [Set.indicator,mem_prod,mem_preimage,mem_compl_iff]
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ S <;>
      simp [h₁,h₂,Real.norm_of_nonneg,add_nonneg,norm_nonneg]
    exact (le_add_of_nonneg_right (norm_nonneg (X z.1 - X z.2))).trans (le_abs_self _)

end Critical.Tangent.Even.Pieces.Twin
