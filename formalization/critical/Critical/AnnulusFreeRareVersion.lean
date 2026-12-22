import Critical.AnnulusFreeRareTurn

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 550000
variable {E : Type*} [NormedAddCommGroup E]
    {α : Type} {m m' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {hm : m ≤ m₀}
    {X : α → E} {r D T : ℝ} {S : Set α}

private theorem dual_narrow {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → α} (hf : MeasurePreserving F ν μ)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    {Z : Ω → E} (hz : Bound ν 256 Z D) :
    Bound ν 2 ((F ⁻¹' Sᶜ).indicator Z) (D * Real.exp (-127*T)) := by
  have he : ν.real (F ⁻¹' Sᶜ) ≤ Real.exp (-256*T) := by
    unfold Measure.real
    rw [← Measure.map_apply hf.measurable hs.compl,hf.map_eq]
    exact hp
  refine ((hz.shorten (by decide : 2 ≤ 256) (by decide) _).indicator (hf.measurable hs.compl)).mono ?_
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
    measureReal_nonneg he (by norm_num : (0:ℝ) ≤ 1/(2:ℕ)-1/(256:ℕ))).trans_eq ?_) hz.pos
  rw [←Real.exp_mul]
  norm_num
  ring_nf

theorem narrow_refresh [StandardBorelSpace α] [IsProbabilityMeasure μ]
    (hx : Bound μ 256 X D) (hs : MeasurableSet S)
    (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : (D+D)*Real.exp (-127*T) ≤ r)
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 2 (fun v => X v.1 - X v.2) r) :
    Bound (law μ hm) 2 (fun v => X v.1 - X v.2) (r+(r+r)) := by
  have hf := first μ hm
  have hs' := second μ hm
  have hD := (hx.lift _ hf).sub (hx.lift _ hs') (by decide)
  have hc := (h.bound (hD.measured.mono_measure Measure.restrict_le_self)).indicator (hs.prod hs)
  have h₁ := dual_narrow hf hs hp hD
  have h₂ := dual_narrow hs' hs hp hD
  refine (((hc.capped.split (h₁.norm.add h₂.norm (by decide)).capped (by decide) ?_).mono
    (add_le_add le_rfl (add_le_add hcost hcost))).bound hD.measured)
  · filter_upwards with z
    simp only [Set.indicator,mem_prod,mem_preimage,mem_compl_iff]
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ S <;>
      simp [h₁,h₂,Real.norm_of_nonneg,add_nonneg,norm_nonneg]
    exact (le_add_of_nonneg_right (norm_nonneg (X z.1 - X z.2))).trans (le_abs_self _)

private theorem narrow_projection [StandardBorelSpace α] [IsProbabilityMeasure μ]
    {F : α → ℝ} {a : ℝ} (hm : m ≤ m₀)
    (hi : Integrable F μ) (hx : Bound μ 256 (fun z => F z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : (D+D)*Real.exp (-127*T) ≤ r)
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 2 (fun v => F v.1 - F v.2) r) :
    Bound μ 2 (fun z => F z - (μ[F|m]) z) (3*r) := by
  let Y := fun z => F z + a
  have hd : Capped ((law μ hm).restrict (S ×ˢ S)) 2 (fun v => Y v.1 - Y v.2) r := by
    simpa only [Y,add_sub_add_right_eq_sub] using h
  have hs' := narrow_refresh hx hs hp hcost hd
  simp only [add_sub_add_right_eq_sub] at hs'
  exact (residual hs' (by decide) hi).mono (by linarith)


theorem projected_change [StandardBorelSpace α] [IsProbabilityMeasure μ]
    {F : α → ℝ} {a : ℝ} (hu : m ≤ m') (hb : m' ≤ m₀)
    (hi : Integrable F μ) (hx : Bound μ 256 (fun z => F z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : (D+D)*Real.exp (-127*T) ≤ r)
    (h : Capped ((law μ (hu.trans hb)).restrict (S ×ˢ S)) 2 (fun v => F v.1 - F v.2) r) :
    Bound (law μ hb) 2 (fun v => F v.1 - F v.2) (6*r) := by
  let G := μ[F|m]
  have hg : Measurable[m] G := stronglyMeasurable_condExp.measurable
  have he := same μ hb (hg.mono hu le_rfl)
  have hc := narrow_projection (hu.trans hb) hi hx hs hp hcost h
  have ht := ((hc.lift _ (first μ hb)).sub (hc.lift _ (second μ hb)) (by decide)).mono
    (by linarith : 3*r+3*r ≤ 6*r)
  have hd : (fun z : α × α => (F z.1 - G z.1)-(F z.2 - G z.2)) =ᵐ[law μ hb]
      (fun z => F z.1-F z.2) := by
    filter_upwards [he] with z hz
    rw [hz,sub_sub_sub_cancel_right]
  exact ⟨ht.pos,ht.measured.congr hd,(eLpNorm_congr_ae hd.symm).trans_le ht.upper⟩

theorem completed_same [StandardBorelSpace α] [IsProbabilityMeasure μ]
    {X : Type} {r : FreeSum.Regions X μ} {U : Set X} {F : α → ℝ}
    (hu : r.info U ≤ m₀) (hF : Measurable[r.completed.info U] F) :
    ∀ᵐ z ∂law μ hu, F z.1 = F z.2 := by
  have he (q : ℚ) : ∀ᵐ z ∂law μ hu, F z.1 < (q:ℝ) ↔ F z.2 < (q:ℝ) := by
    obtain ⟨B,hB,h⟩ := hF (measurableSet_Iio (a:=(q:ℝ)))
    have hh := same μ hu ((show Measurable[r.info U] (fun _ : α => (1:ℝ)) from measurable_const).indicator hB)
    filter_upwards [(first μ hu).quasiMeasurePreserving.ae h,
      (second μ hu).quasiMeasurePreserving.ae h,hh] with z hz hz' hf
    change (F ⁻¹' Iio (q:ℝ)) z.1 ↔ (F ⁻¹' Iio (q:ℝ)) z.2
    rw [hz,hz']
    change z.1 ∈ B ↔ z.2 ∈ B
    by_cases h₁ : z.1 ∈ B <;> by_cases h₂ : z.2 ∈ B <;> simp [h₁,h₂] at hf ⊢
  filter_upwards [ae_all_iff.mpr he] with z hz
  rcases lt_trichotomy (F z.1) (F z.2) with h|h|h
  · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h
    exact False.elim (not_lt_of_ge h₂.le ((hz q).mp h₁))
  · exact h
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h
  exact False.elim (not_lt_of_ge h₂.le ((hz q).mpr h₁))

end Critical.Tangent.Even.Pieces.Twin

