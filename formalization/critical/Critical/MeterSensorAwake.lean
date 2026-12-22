import Critical.AnnulusEvenExcess
import Critical.TangentSlotAvg

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 480000

variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {S T E : Set α} {A B D : ℝ} {Y : α → ℂ}

/-- Trade the eighth moment on an activation event for a fourth moment.
The quiet estimate need only hold after restricting the full response. -/
theorem awake (hy : Bound μ 8 Y D) (hs : MeasurableSet S) (he : MeasurableSet E)
    (hu : S ∩ Eᶜ ⊆ T) (hp : μ.real E ≤ Real.exp (-(1/200)*A))
    (hf : Capped (μ.restrict T) 4 Y B) (hc : D*Real.exp (-(1/1600)*A) ≤ B) :
    Capped (μ.restrict S) 4 Y (B+B) := by
  have hh := hf.mono_measure (Measure.restrict_mono hu le_rfl)
  have he₁ := ((hh.bound (hy.measured.mono_measure Measure.restrict_le_self)).indicator
    (hs.inter he.compl)).mono_measure (Measure.restrict_le_self (s:=S))
  have he₂ : Bound (μ.restrict S) 4 (E.indicator Y) B := by
    refine (((hy.shorten (by decide : 4 ≤ 8) (by decide) E).indicator he).mono_measure
      Measure.restrict_le_self).mono (le_trans ?_ hc)
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(4:ℕ)-1/(8:ℕ))).trans_eq ?_) hy.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  refine he₁.capped.split he₂.capped (by decide) ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  by_cases hu : z ∈ E
  · rw [indicator_of_mem hu]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [indicator_of_mem (show z ∈ S ∩ Eᶜ from ⟨hz,hu⟩)]
  exact le_add_of_nonneg_right (norm_nonneg _)

variable [StandardBorelSpace α] {hm : m ≤ m₀}

theorem awake_pair (hy : Bound μ 8 Y D) (hs : MeasurableSet S) (he : MeasurableSet E)
    (hu : S ∩ Eᶜ ⊆ T) (hp : 2*μ.real E ≤ Real.exp (-(1/200)*A))
    (hf : Capped ((law μ hm).restrict (T ×ˢ T)) 4 (fun v => Y v.1 - Y v.2) B)
    (hc : 2*D*Real.exp (-(1/1600)*A) ≤ B) :
    Capped ((law μ hm).restrict (S ×ˢ S)) 4 (fun v => Y v.1 - Y v.2) (B+B) := by
  have h₁ := first μ hm
  have h₂ := second μ hm
  have hpre {F : α × α → α} (h : MeasurePreserving F (law μ hm) μ) :
      (law μ hm).real (F ⁻¹' E) = μ.real E := by
    unfold Measure.real
    rw [←Measure.map_apply h.measurable he,h.map_eq]
  have hcost : (law μ hm).real (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E) ≤ Real.exp (-(1/200)*A) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hpre h₁,hpre h₂,←two_mul]
    exact hp
  refine awake ((hy.lift _ h₁).sub (hy.lift _ h₂) (by decide)) (hs.prod hs)
    ((h₁.measurable he).union (h₂.measurable he)) ?_ hcost hf ?_
  · rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hne⟩
    exact ⟨hu ⟨hx,fun h => hne (Or.inl h)⟩,hu ⟨hy,fun h => hne (Or.inr h)⟩⟩
  simpa only [two_mul] using hc
end Critical.Tangent.Even.Pieces.Twin
