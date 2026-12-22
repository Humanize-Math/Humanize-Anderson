import Critical.TangentDuoPrices
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 480000

variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {S T E : Set α} {A B D : ℝ} {Y : α → ℂ}

/-- Delete the activation event using a safe-set eighth moment.  The
observable itself need not have a measurable extension outside the safe set. -/
theorem restored (hy : Capped (μ.restrict S) 8 Y D) (hs : MeasurableSet S) (he : MeasurableSet E)
    (hu : S ∩ Eᶜ ⊆ T) (hp : μ.real E ≤ Real.exp (-(A/4)))
    (hf : Capped (μ.restrict T) 4 Y B) (hc : D*Real.exp (-(A/32)) ≤ B) :
    Capped (μ.restrict S) 4 Y (B+B) := by
  obtain ⟨V,hV,hv⟩ := hy
  obtain ⟨U,hU,hu'⟩ := hf.mono_measure (Measure.restrict_mono hu le_rfl)
  have he₁ := (hU.indicator (hs.inter he.compl)).mono_measure (Measure.restrict_le_self (s:=S))
  have he₂ : Bound (μ.restrict S) 4 (E.indicator (S.indicator V)) B := by
    refine ((((hV.indicator hs).shorten (by decide : 4 ≤ 8) (by decide) E).indicator he).mono_measure
      Measure.restrict_le_self).mono (le_trans ?_ hc)
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(4:ℕ)-1/(8:ℕ))).trans_eq ?_) hV.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  refine he₁.capped.split he₂.capped (by decide) ?_
  rw [ae_restrict_iff' (hs.inter he.compl)] at hu'
  filter_upwards [ae_restrict_mem hs,hv,ae_restrict_of_ae hu'] with z hz hz' hz''
  by_cases hw : z ∈ E
  · rw [indicator_of_mem hw,indicator_of_mem hz]
    exact hz'.trans ((le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have ht : z ∈ S ∩ Eᶜ := ⟨hz,hw⟩
  rw [indicator_of_mem ht]
  exact (hz'' ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _)))

variable [StandardBorelSpace α] {hm : m ≤ m₀}

theorem restored_pair (hy : Capped (μ.restrict S) 8 Y D) (hs : MeasurableSet S) (he : MeasurableSet E)
    (hu : S ∩ Eᶜ ⊆ T) (hp : 2*μ.real E ≤ Real.exp (-(A/4)))
    (hf : Capped ((law μ hm).restrict (T ×ˢ T)) 4 (fun v => Y v.1 - Y v.2) B)
    (hc : 2*D*Real.exp (-(A/32)) ≤ B) :
    Capped ((law μ hm).restrict (S ×ˢ S)) 4 (fun v => Y v.1 - Y v.2) (B+B) := by
  have h₁ := first μ hm
  have h₂ := second μ hm
  have hpre {F : α × α → α} (h : MeasurePreserving F (law μ hm) μ) :
      (law μ hm).real (F ⁻¹' E) = μ.real E := by
    unfold Measure.real
    rw [←Measure.map_apply h.measurable he,h.map_eq]
  have hcost : (law μ hm).real (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E) ≤ Real.exp (-(A/4)) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hpre h₁,hpre h₂,←two_mul]
    exact hp
  have hu' : S ×ˢ S ∩ (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E)ᶜ ⊆ T ×ˢ T := by
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hne⟩
    exact ⟨hu ⟨hx,fun h => hne (Or.inl h)⟩,hu ⟨hy,fun h => hne (Or.inr h)⟩⟩
  obtain ⟨V,hV,hv⟩ := hy
  rw [ae_restrict_iff' hs] at hv
  have h₃ := ((hV.indicator hs).lift _ h₁).add ((hV.indicator hs).lift _ h₂) (by decide)
  have h₄ : Capped ((law μ hm).restrict (S ×ˢ S)) 8 (fun v => Y v.1 - Y v.2) (D+D) := by
    refine ⟨_,h₃.mono_measure Measure.restrict_le_self,?_⟩
    rw [ae_restrict_iff' (hs.prod hs)]
    filter_upwards [h₁.quasiMeasurePreserving.ae hv,h₂.quasiMeasurePreserving.ae hv] with z h₅ h₆ hz
    rw [indicator_of_mem hz.1,indicator_of_mem hz.2]
    exact (norm_sub_le _ _).trans (add_le_add (h₅ hz.1) (h₆ hz.2))
  refine restored h₄ (hs.prod hs) ((h₁.measurable he).union (h₂.measurable he)) hu' hcost hf ?_
  simpa only [two_mul] using hc
end Critical.Tangent.Even.Pieces.Twin
