import PAM4D.NoiseVersion
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Joint white-noise evaluation for measurable Euclidean test families
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

section RealL2

variable {X J Ω : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace Ω]
variable {ρ : Measure X} [SFinite ρ] [MeasureTheory.IsSeparable ρ]
variable {P : Measure Ω}

local instance : MeasurableSpace (Lp ℝ 2 ρ) := borel (Lp ℝ 2 ρ)
local instance : BorelSpace (Lp ℝ 2 ρ) := ⟨rfl⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

omit [SFinite ρ] in
/-- A white-noise law admits a jointly measurable version indexed by its
entire real test Hilbert space, with equality almost surely at each test. -/
theorem WhiteNoiseLaw.exists_borelJointEvaluation (W : WhiteNoiseLaw ρ P) :
    ∃ Z : (Lp ℝ 2 ρ) × Ω → ℝ, Measurable Z ∧
      ∀ f, (fun ω ↦ Z (f, ω)) =ᵐ[P] W.evaluate f := by
  refine exists_jointlyMeasurable_version_of_integral_increments P W.measurable_evaluate
    (C := 1) zero_le_one ?_ ?_
  · intro f g
    simpa only [Real.dist_eq, sq_abs] using (W.square_increment g f).1
  · intro f g
    rw [one_mul, dist_comm f g, dist_eq_norm]
    simpa only [Real.dist_eq, sq_abs] using (W.square_increment g f).2.le

private theorem measurable_of_dist_right {Y : Type*} [MetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : J → Y} (hf : ∀ y, Measurable (fun j ↦ dist (f j) y)) : Measurable f := by
  classical
  apply measurable_of_isOpen
  intro U hU
  choose r hr hrU using Metric.isOpen_iff.mp hU
  let R (y : Y) := if hy : y ∈ U then r y hy else 0
  have hR (y : Y) (hy : y ∈ U) : 0 < R y := by simpa [R, hy] using hr y hy
  have hRU (y : Y) (hy : y ∈ U) : Metric.ball y (R y) ⊆ U := by
    simpa [R, hy] using hrU y hy
  obtain ⟨t, htU, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun y ↦ Metric.ball y (R y)) (s := U)
    (fun y hy ↦ mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (hR y hy)))
  have he : U = ⋃ y ∈ t, Metric.ball y (R y) :=
    hcover.antisymm (iUnion₂_subset fun y hy ↦ hRU y (htU hy))
  simp only [he, preimage_iUnion]
  refine MeasurableSet.biUnion htc fun y _ ↦ ?_
  have hp (y : Y) : f ⁻¹' Metric.ball y (R y) = {j | dist (f j) y < R y} := rfl
  exact hp y ▸ measurableSet_lt (hf y) measurable_const

/-- Measurable sections of a jointly measurable real kernel give a Borel
map into L² whenever each section is square-integrable. -/
theorem measurable_realL2_of_kernel {F : J × X → ℝ} (hF : Measurable F)
    (h : ∀ j, MemLp (fun x ↦ F (j, x)) 2 ρ) :
    Measurable (fun j ↦ (h j).toLp (fun x ↦ F (j, x))) := by
  apply measurable_of_dist_right
  intro g
  let gm := (Lp.memLp g).1.mk (⇑g)
  have hgm : Measurable gm := ((Lp.memLp g).1.stronglyMeasurable_mk).measurable
  have hgg : (⇑g) =ᵐ[ρ] gm := (Lp.memLp g).1.ae_eq_mk
  have hsq :
      Measurable (fun j ↦ ∫ x, (F (j, x) - gm x) ^ 2 ∂ρ) :=
    (((hF.sub (hgm.comp measurable_snd)).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := ρ)).measurable
  have he (j : J) : dist ((h j).toLp (fun x ↦ F (j, x))) g =
      Real.sqrt (∫ x, (F (j, x) - gm x) ^ 2 ∂ρ) := by
    have hn : ‖(h j).toLp (fun x ↦ F (j, x)) - g‖ ^ 2 =
        ∫ x, (F (j, x) - gm x) ^ 2 ∂ρ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      let u := (h j).toLp (fun x ↦ F (j, x))
      filter_upwards [Lp.coeFn_sub u g, MemLp.coeFn_toLp (h j), hgg] with x hs hu hg
      change ⟪(u - g) x, (u - g) x⟫_ℝ = _
      rw [hs, Pi.sub_apply, hu, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hn, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  simpa only [he] using hsq.sqrt

/-- Joint white-noise evaluation for a measurable parametrized L² kernel. -/
theorem WhiteNoiseLaw.exists_jointEvaluation_kernel (W : WhiteNoiseLaw ρ P)
    {F : J × X → ℝ} (hF : Measurable F) (h : ∀ j, MemLp (fun x ↦ F (j, x)) 2 ρ) :
    ∃ Z : J × Ω → ℝ, Measurable Z ∧
      ∀ j, (fun ω ↦ Z (j, ω)) =ᵐ[P] W.evaluate ((h j).toLp (fun x ↦ F (j, x))) := by
  obtain ⟨V, hV, hVe⟩ := W.exists_borelJointEvaluation
  refine ⟨fun z ↦ V ((h z.1).toLp (fun x ↦ F (z.1, x)), z.2),
    hV.comp (((measurable_realL2_of_kernel hF h).comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro j
  exact hVe ((h j).toLp (fun x ↦ F (j, x)))

end RealL2

end PAM4D
