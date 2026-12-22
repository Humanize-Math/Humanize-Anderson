import PaperAlignment.MajContract

/-! A σ-finite family of majorants need only have integrable
section norms. No joint square moment in the index is required. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set Critical.Tangent.Even.Pieces
open scoped ENNReal Topology
set_option maxHeartbeats 920000

variable {α Λ Δ : Type} [MeasurableSpace α] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {μ : Measure α} {π : Measure Λ} {ξ : Measure Δ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] [SFinite π] {p : ℝ}

theorem integral_rms {X R : Δ → ℝ} {Y : Λ → Δ → ℝ}
    (hx : Measurable X) (hi : Integrable (fun z => ‖X z‖^2) ξ)
    (hr : Measurable R) (hj : Integrable (fun z => ‖R z‖^2) ξ)
    (hy : Measurable (Function.uncurry Y)) (hn : ∀ t z, 0 ≤ Y t z)
    (hk : ∀ᵐ t ∂π, Integrable (fun z => ‖Y t z‖^2) ξ)
    (hm : Integrable (fun t => root ξ (Y t)) π)
    (hu : ∀ᵐ z ∂ξ, ‖X z‖ ≤ (∫ t, Y t z ∂π) + ‖R z‖) :
    root ξ X ≤ (∫ t, root ξ (Y t) ∂π) + root ξ R := by
  let S := {t : Λ | Integrable (fun z => ‖Y t z‖^2) ξ}
  have hs : MeasurableSet S := measurableSet_integrable
    ((hy.norm.pow_const (2:ℕ)).stronglyMeasurable)
  have he : ∀ᵐ t ∂π, t ∈ S := hk
  classical
  let F (t : Λ) := if t ∈ S then Y t else fun _ => 0
  have hf : Measurable (Function.uncurry F) := by
    have hh : Function.uncurry F = (Prod.fst ⁻¹' S : Set (Λ × Δ)).indicator
        (Function.uncurry Y) := by
      ext z
      by_cases h : z.1 ∈ S <;> simp [Function.uncurry,F,h]
    exact hh ▸ hy.indicator (hs.preimage measurable_fst)
  have h := Majorant.minkowski (P := ξ) (M := π) (p := 2)
    (X := fun z => ‖X z‖) (R := fun z => ‖R z‖)
    (Y := F) (B := fun t => root ξ (Y t))
    (by norm_num) hx.norm (fun z => norm_nonneg _)
      (by simpa only [Real.rpow_two] using hi)
    hf (fun t z => by unfold F; split; exact hn t z; exact le_rfl)
    (fun t => by
      by_cases ht : t ∈ S
      · change Integrable (fun z => ‖Y t z‖^2) ξ at ht
        simpa only [F,if_pos (show t ∈ S from ht),Real.rpow_two,Real.norm_of_nonneg (hn t _)] using ht
      simp only [F,if_neg ht,Real.rpow_two,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact integrable_zero _ _ _)
    hr.norm (fun z => norm_nonneg _) (by simpa only [Real.rpow_two] using hj)
    (fun t => by
      by_cases ht : t ∈ S
      · simp only [Majorant.moment,root,F,if_pos ht,Real.rpow_two,
          Real.norm_of_nonneg (hn t _),Real.sqrt_eq_rpow,le_refl]
      simp only [Majorant.moment,F,if_neg ht,Real.rpow_two,zero_pow (by decide : (2:ℕ) ≠ 0),
        integral_zero,Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)]
      exact root_nn _)
    hm (by
      filter_upwards [hu] with z hz
      have hh : (∫ t, F t z ∂π) = ∫ t, Y t z ∂π :=
        integral_congr_ae (he.mono fun t ht => by simp only [F,if_pos ht])
      rwa [hh])
  simpa only [Majorant.moment,root,Real.rpow_two,Real.sqrt_eq_rpow] using h


theorem smooth_integral {X R : α × Δ → ℝ} {Y : Λ → α × Δ → ℝ}
    (hp : 2 ≤ p)
    (hx : Measurable X) (hi : Integrable (fun z => ‖X z‖^2) (μ.prod ξ))
    (hr : Measurable R) (hj : Integrable (fun z => ‖R z‖^2) (μ.prod ξ))
    (hy : Measurable (Function.uncurry Y)) (hn : ∀ t z, 0 ≤ Y t z)
    (hk : ∀ t, Integrable (fun z => Y t z ^ p) (μ.prod ξ))
    (ha : Integrable (fun t => moment (μ.prod ξ) p (Y t)) π)
    (hu : ∀ᵐ z ∂μ.prod ξ, ‖X z‖ ≤ (∫ t, Y t z ∂π) + ‖R z‖) :
    ∀ᵐ z ∂μ, root ξ (fun d => X (z,d)) ≤
      (∫ t, root ξ (fun d => Y t (z,d)) ∂π) + root ξ (fun d => R (z,d)) := by
  let G (t : Λ) (z : α) := root ξ (fun d => Y t (z,d))
  have hg : Measurable (Function.uncurry G) :=
    root_meas (Z := fun x : Λ × α => fun d => Y x.1 (x.2,d))
      (hy.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have he (t : Λ) := contract hp (F := Y t) (hy.comp measurable_prodMk_left) (hn t) (hk t)
  have hc : Integrable (fun t => moment μ p (G t)) π := by
    refine ha.mono' (moment_meas p hg).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (moment_nonneg (fun _ => root_nn _))]
    exact (he t).2
  have hm := sections (by linarith : 1 ≤ p) hg (fun _ _ => root_nn _) (fun t => (he t).1) hc
  have hh : ∀ᵐ z ∂μ, ∀ᵐ t ∂π, Integrable (fun d => ‖Y t (z,d)‖^2) ξ := by
    have hh : MeasurableSet {x : Λ × α | Integrable (fun d => ‖Y x.1 (x.2,d)‖^2) ξ} :=
      measurableSet_integrable ((hy.norm.pow_const (2:ℕ)).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    exact (Measure.ae_ae_comm hh).mp (.of_forall fun t =>
      (square hp (G := Y t) (hy.comp measurable_prodMk_left) (hn t) (hk t)).prod_right_ae)
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae,hh,hm.prod_left_ae,Measure.ae_ae_of_ae_prod hu]
    with z h₁ h₂ h₃ h₄ h₅
  exact integral_rms (Y := fun t d => Y t (z,d))
    (hx.comp measurable_prodMk_left) h₁ (hr.comp measurable_prodMk_left) h₂
    (hy.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    (fun t d => hn t _) h₃ h₄ h₅

end Critical.Majorant