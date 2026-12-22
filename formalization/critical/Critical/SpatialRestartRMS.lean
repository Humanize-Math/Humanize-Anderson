import Critical.SpatialRestartDistributed
import Critical.AnnulusBallSquare
import Critical.AnnulusFrozenList

noncomputable section
namespace Critical.Tangent.Even.Pieces
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α Γ : Type*} [MeasurableSpace α] [MeasurableSpace Γ]
    {μ : Measure α} [IsFiniteMeasure μ] {a : ℝ}

/-- Spatial RMS without normalization by the size of the integration domain. -/
def spatialRMS (π : Measure Γ) (f : Γ → ℝ) :=
  Real.sqrt (∫ t, ‖f t‖^2 ∂π)

variable {π : Measure Γ} [IsFiniteMeasure π]

theorem spatialRMS_meas {G : Γ → α → ℝ} (hm : Measurable (Function.uncurry G)) :
    Measurable (fun z => spatialRMS π (fun t => G t z)) :=
  Real.continuous_sqrt.measurable.comp (((hm.comp measurable_swap).norm.pow_const 2).stronglyMeasurable.integral_prod_right').measurable

theorem spatialRMS_mem {Y : Γ → α → ℝ} (hm : Measurable (Function.uncurry Y))
    (hf : ∀ t, Bound μ 128 (Y t) a) :
    ∀ᵐ z ∂μ, MemLp (fun t => Y t z) 2 π := by
  let G (q : α × Γ) := ‖Y q.2 q.1‖^128
  have hg : AEStronglyMeasurable G (μ.prod π) := (hm.comp measurable_swap).aestronglyMeasurable.norm.pow 128
  have hi : Integrable G (μ.prod π) := by
    refine (integrable_prod_iff' hg).mpr
      ⟨.of_forall fun t => (hf t).mem.integrable_norm_pow (by decide),?_⟩
    refine (integrable_const (a^128)).mono' hg.norm.prod_swap.integral_prod_right' ?_
    filter_upwards with t
    have hu : ∀ z, ‖G (z,t)‖ = G (z,t) := fun z =>
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 128)
    simp only [hu]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) 128))]
    exact (hf t).moment (by decide)
  filter_upwards [hi.prod_right_ae] with z hz
  have hy : Measurable (fun t => Y t z) := hm.comp measurable_prodMk_right
  refine (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mpr ?_
  refine ((integrable_const (1:ℝ)).add hz).mono' (hy.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with t
  rw [Pi.add_apply,Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h : ‖Y t z‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right
      (pow_nonneg (norm_nonneg _) _))
  exact (pow_le_pow_right₀ (le_of_not_ge h) (by decide : 2 ≤ 128)).trans
    (le_add_of_nonneg_left zero_le_one)

omit [IsFiniteMeasure π] in
theorem spatialRMS_eq {f : Γ → ℝ} (h : MemLp f 2 π) :
    eLpNorm f 2 π = ENNReal.ofReal (spatialRMS π f) := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  norm_num [spatialRMS, Real.sqrt_eq_rpow]

omit [IsFiniteMeasure π] in
theorem spatialRMS_split {I : Type} (s : Finset I) (key : Γ → I)
    (hs : ∀ᵐ t ∂π, key t ∈ s) (hm : ∀ i, MeasurableSet {t | key t = i})
    {f g : Γ → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    spatialRMS π f ≤ (∑ i ∈ s, spatialRMS π ({t | key t = i}.indicator g)) +
      spatialRMS π (f-g) := by
  classical
  let B i := {t | key t = i}.indicator g
  have hb (i : I) := hg.indicator (hm i)
  have he : g =ᵐ[π] ∑ i ∈ s, B i := by
    filter_upwards [hs] with t ht
    simp [B,Finset.sum_apply,Set.indicator,ht]
  have hu := eLpNorm_sum_le (f:=B) (s:=s) (μ:=π)
    (fun i _ => (hb i).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [←eLpNorm_congr_ae he] at hu
  have hd := eLpNorm_add_le hg.aestronglyMeasurable (hf.sub hg).aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [add_sub_cancel] at hd
  have h := hd.trans (add_le_add hu le_rfl)
  have hx (i : I) : eLpNorm (B i) 2 π = ENNReal.ofReal (spatialRMS π (B i)) :=
    spatialRMS_eq (hb i)
  simp only [hx,spatialRMS_eq hf,spatialRMS_eq (hf.sub hg)] at h
  unfold spatialRMS at h ⊢
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _),
    ←ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp h

end Critical.Tangent.Even.Pieces
