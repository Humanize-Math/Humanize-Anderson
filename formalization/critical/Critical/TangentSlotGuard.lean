import Critical.TangentThermalSilentHold
import Critical.AnnulusBallGuard

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open Tangent.Even MeasureTheory Filter Set
open scoped ENNReal
set_option maxHeartbeats 210000

variable {α Z : Type} [MeasurableSpace α] [MeasurableSpace Z]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {R : Z → Set α} {S E : Set α} {F : α → Z → ℝ} {Y : α → ℝ}
    {L T G : ℝ}

/-- The estimate on a longer safe prefix controls the sensor even if the
current observation demands only a shorter safe prefix. -/
theorem extend_guard (h : Guard (μ.restrict S) R F L) (hy : Bound μ 128 Y G)
    (hu : ∀ᵐ z ∂μ.restrict E, ∀ x, F z x ≤ Y z)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-128*T)) :
    ∃ V : α → Z → ℝ, Measurable (Function.uncurry V) ∧ (∀ z x,0 ≤ V z x) ∧
      (∀ z,∃ b : ℝ, ∀ x,V z x ≤ b) ∧
      (∀ x, Bound (μ.restrict E) 16 (fun z => V z x) (L+G*Real.exp (-(7*T)))) ∧
      ∀ᵐ z ∂μ.restrict E, ∀ x, z ∈ R x → F z x ≤ V z x := by
  obtain ⟨V,hV,hv,hb,hc,hm⟩ := h
  let U z := ‖hy.measured.mk Y z‖
  have hn : Measurable U := hy.measured.stronglyMeasurable_mk.measurable.norm
  have hf : Bound μ 128 U G := hy.major hn.aestronglyMeasurable
    (hy.measured.ae_eq_mk.mono fun z hz => by unfold U; rw [hz,norm_norm])
  let D z := Sᶜ.indicator U z
  have hd : Measurable D := hn.indicator hs.compl
  refine ⟨fun z x => S.indicator (fun z => V z x) z + D z,
    (hV.indicator (measurable_fst hs)).add (hd.comp measurable_fst),?_,?_,?_,?_⟩
  · intro z x
    exact add_nonneg (indicator_nonneg (fun z _ => hv z x) _)
      (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · intro z
    obtain ⟨b,hb⟩ := hb z
    refine ⟨max 0 b + D z, fun x => add_le_add_right ?_ _⟩
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact (hb x).trans (le_max_right _ _)
    · rw [indicator_of_not_mem hz]
      exact le_max_left _ _
  · intro x
    exact ((((hc x).indicator hs).limit (by decide : 16 ≤ 128)).add
      (clipped16 hf hs.compl hp) (by decide)).mono_measure Measure.restrict_le_self
  filter_upwards [hu,ae_restrict_of_ae ((ae_restrict_iff' hs).mp hm),
    ae_restrict_of_ae hy.measured.ae_eq_mk] with z h₁ h₂ h₃ x hx
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz,show D z = 0 from indicator_of_not_mem ((show z ∉ Sᶜ from fun h' => h' hz)) _,add_zero]
    exact h₂ hz x hx
  rw [indicator_of_not_mem hz,zero_add,show D z = U z from indicator_of_mem (show z ∈ Sᶜ from hz) _]
  exact (h₁ x).trans (h₃.le.trans (le_abs_self _))

end Critical.Shield.Method.Vary.Gauge.Board

