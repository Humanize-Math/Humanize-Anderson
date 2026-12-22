import Critical.AnnulusFreeApertureSlice

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Set Filter Topology Metric PAM4D FixedMass
open Cylindrical Cylindrical.Channel Cylindrical.Local
open scoped FixedMass InnerProductSpace Classical
local instance whirlAperturePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : ℕ} {r : Regions UnitTorus μ} {H : Set Ω}
    {x : UnitTorus} {R c M : ℝ} {Y : Ω → Directions l}
    {F : Ω → (Directions l) →L[ℝ] ℝ}

theorem beams_fix {u : Directions l}
    (hu : ∀ i, Supported (u i) (closedBall x R)) :
    beams l x R u = u :=
  Submodule.orthogonalProjection_eq_self_iff.mpr ((shutter l x R).mem.mpr hu)

def blocked (μ : Measure Ω) (r : Regions UnitTorus μ)
    (x : UnitTorus) (R c : ℝ) (F : Ω → (Directions l) →L[ℝ] ℝ) :=
  {z | c < ‖μ[F|r.info (closedBall x R)] z‖}

/-- For a probe entirely inside the conditioning ball, only threshold
overflow affects the expectation. -/
theorem aperture_pair (hu : r.info (closedBall x R) ≤ m₀)
    (hi : Integrable F μ) (hM : ∀ᵐ z ∂μ, ‖F z‖ ≤ M)
    (hc : 0 ≤ c) (hH : ∀ᵐ z ∂μ, z ∈ H)
    (hm : StronglyMeasurable[r.completed.info (closedBall x R)] Y)
    (hy : Integrable Y μ)
    (hs : ∀ᵐ z ∂μ, ∀ i, Supported (Y z i) (closedBall x R)) :
    (∫ z, apertureField μ r H x R c F z (Y z) - F z (Y z) ∂μ) =
      -(∫ z in blocked μ r x R c F, F z (Y z) ∂μ) := by
  let D := μ[F|r.info (closedBall x R)]
  let A := {z | ‖D z‖ ≤ c}
  let T := A.indicator (D-F)
  let B := blocked μ r x R c F
  have hh : MeasurableSet B :=
    hu _ (measurableSet_lt measurable_const stronglyMeasurable_condExp.norm.measurable)
  have ha : Continuous (fun q : ((Directions l) →L[ℝ] ℝ) × (Directions l) => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hp : Integrable (fun z => F z (Y z)) μ :=
    Integrable.mono' (hy.norm.const_mul M)
      (ha.comp_aestronglyMeasurable (hi.1.prodMk hy.1)) (by
        filter_upwards [hM] with z hz
        exact (F z).le_of_opNorm_le hz _)
  have hq : Integrable T μ :=
    (integrable_condExp.sub hi).indicator
      (hu _ (measurableSet_le stronglyMeasurable_condExp.norm.measurable measurable_const))
  have hr : Integrable (fun z => T z (Y z)) μ := by
    refine Integrable.mono' (hy.norm.const_mul (c+|M|)) (ha.comp_aestronglyMeasurable (hq.1.prodMk hy.1)) ?_
    filter_upwards [hM] with z hz
    refine (T z).le_of_opNorm_le ?_ _
    by_cases h : z ∈ A
    · simp only [T,indicator_of_mem h,Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (show ‖D z‖ ≤ c from h)
        (hz.trans (le_abs_self _)))
    simp only [T,indicator_of_not_mem h,norm_zero]
    positivity
  have hh' : (∫ z, T z (Y z) ∂μ) = 0 := restricted_projection hu hi hM hc hm hy
  rw [← integral_indicator hh,← zero_sub,← hh',←integral_sub hr (hp.indicator hh)]
  apply integral_congr_ae
  filter_upwards [hH,hs] with z hz hs'
  by_cases hh₀ : ‖D z‖ ≤ c
  · have hb : z ∉ B := not_lt.mpr hh₀
    have ha : z ∈ A := hh₀
    simp only [apertureField,hz,true_and,show ‖μ[F|r.info (closedBall x R)] z‖ ≤ c from hh₀,
      if_true,ContinuousLinearMap.comp_apply,beams_fix hs',T,indicator_of_mem ha,
      Pi.sub_apply,ContinuousLinearMap.sub_apply,indicator_of_not_mem hb,sub_zero,D]
  have hb : z ∈ B := lt_of_not_ge hh₀
  have ha : z ∉ A := hh₀
  simp only [apertureField,hz,true_and,show ¬‖μ[F|r.info (closedBall x R)] z‖ ≤ c from hh₀,
    if_false,T,indicator_of_not_mem ha,indicator_of_mem hb]

end Critical.Tangent.FreeSum
