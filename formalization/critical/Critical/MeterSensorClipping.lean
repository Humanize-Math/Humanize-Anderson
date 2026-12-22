import Critical.MeterSensorCoupling
import Critical.AnnulusEvenExcess

/-! A fourth moment of the difference on a common good event gives
a genuinely local, bounded test. The omitted sets at either endpoint
are paid for with the full 128th moment. -/
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 480000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → E} {r D T : ℝ} {S : Set α}

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [StandardBorelSpace α] [IsProbabilityMeasure μ] in
private theorem pull_excess {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → α} (hf : MeasurePreserving F ν μ)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-128*T))
    {Z : Ω → E} (hz : Bound ν 128 Z D) :
    Bound ν 4 ((F ⁻¹' Sᶜ).indicator Z) (D * Real.exp (-(31*T))) := by
  have he : ν.real (F ⁻¹' Sᶜ) ≤ Real.exp (-128*T) := by
    unfold Measure.real
    rw [← Measure.map_apply hf.measurable hs.compl,hf.map_eq]
    exact hp
  refine ((hz.shorten (by decide : 4 ≤ 128) (by decide) _).indicator
    (hf.measurable hs.compl)).mono ?_
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
    measureReal_nonneg he (by norm_num : (0:ℝ) ≤ 1/(4:ℕ)-1/(128:ℕ))).trans_eq ?_) hz.pos
  rw [←Real.exp_mul]
  norm_num
  ring_nf

theorem bounded_window (hx : Bound μ 128 X D) (hs : MeasurableSet S)
    (hp : μ.real Sᶜ ≤ Real.exp (-128*T))
    (hcost : 4*D*Real.exp (-(31*T)) ≤ r/4)
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 4 (fun v => X v.1 - X v.2) (r/4)) :
    ∃ Z : α → E, Measurable[m] Z ∧ (∀ n : ℕ, MemLp Z n μ) ∧ Capped μ 4 (X-Z) r := by
  rcases eq_or_lt_of_le hx.pos with hz|hd
  · have hr := h.pos
    refine ⟨0,measurable_const,fun _ => MemLp.zero,?_⟩
    rw [sub_zero]
    exact ((hx.limit (by decide : 4 ≤ 128)).mono (by linarith)).capped
  have hf := first μ hm
  have hs' := second μ hm
  have hD := (hx.lift _ hf).sub (hx.lift _ hs') (by decide)
  have hc := (h.bound (hD.measured.mono_measure Measure.restrict_le_self)).indicator (hs.prod hs)
  have h₁ := pull_excess hf hs hp hD
  have h₂ := pull_excess hs' hs hp hD
  have hr : 0 < r := by linarith only [hcost, mul_pos (show 0<4*D by positivity) (Real.exp_pos (-(31*T)))]
  refine local_bounded (hm:=hm) hd (hx.limit (by decide)) hr ?_
  refine ((hc.capped.split (h₁.norm.add h₂.norm (by decide)).capped (by decide) ?_).mono ?_)
  · filter_upwards with z
    simp only [Set.indicator,mem_prod,mem_preimage,mem_compl_iff]
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ S <;>
      simp [h₁,h₂,Real.norm_of_nonneg,add_nonneg,norm_nonneg]
    exact (le_add_of_nonneg_right (norm_nonneg (X z.1 - X z.2))).trans (le_abs_self _)
  linarith only [hcost]

end Critical.Tangent.Even.Pieces.Twin
