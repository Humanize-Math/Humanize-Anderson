import Critical.AnnulusFreeShutter

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace Classical
local instance whirlFocusedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
set_option maxHeartbeats 450000

variable {l n : ℕ} [NeZero n] {W : ℝ} {x : UnitTorus}

variable {Ω : Type*} {m' : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}

theorem beam_link {F : Ω → (Directions l) →L[ℝ] ℝ} {Y : Ω → (Directions l)}
    (hf : StronglyMeasurable F) (hy : StronglyMeasurable Y) :
    Measurable (fun z => F z (Y z)) := by
  have hc : Continuous (fun p : ((Directions l) →L[ℝ] ℝ) × (Directions l) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.comp_stronglyMeasurable (hf.prodMk hy)).measurable

def apertureField (μ : Measure Ω) (r : Regions UnitTorus μ) (H : Set Ω)
    (x : UnitTorus) (R c : ℝ) (F : Ω → (Directions l) →L[ℝ] ℝ) (z : Ω) : (Directions l) →L[ℝ] ℝ :=
  let D := μ[F | r.info (closedBall x R)]
  if z ∈ H ∧ ‖D z‖ ≤ c then (D z).comp (beams l x R) else 0

variable {r : Regions UnitTorus μ} {H : Set Ω} {R c : ℝ} {F : Ω → (Directions l) →L[ℝ] ℝ}

theorem aperture_bound (hc : 0 ≤ c) (z : Ω) :
    ‖apertureField μ r H x R c F z‖ ≤ c := by
  simp only [apertureField]
  split
  · rename_i h
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (beam_norm _ _ _)).trans h.2)
  simpa only [norm_zero] using hc

theorem aperture_local
    (hH : MeasurableSet[m'] H) (hu : r.info (closedBall x R) ≤ m') :
    StronglyMeasurable[m'] (apertureField μ r H x R c F) := by
  let D := μ[F | r.info (closedBall x R)]
  have hm : StronglyMeasurable[m'] D := stronglyMeasurable_condExp.mono hu
  let v (k : (Directions l) →L[ℝ] ℝ) := k.comp (beams l x R)
  have hc : Continuous v := continuous_id.clm_comp continuous_const
  have he : apertureField μ r H x R c F =
      (H ∩ {z | ‖D z‖ ≤ c}).indicator (v ∘ D) := by
    funext z
    simp only [apertureField,Set.indicator,mem_inter_iff,mem_setOf,Function.comp_apply,D,v]
  rw [he]
  letI : MeasurableSpace Ω := m'
  exact (hc.comp_stronglyMeasurable hm).indicator
    (hH.inter (measurableSet_le hm.norm.measurable measurable_const))

theorem aperture_zero {z : Ω} {u : (Directions l)}
    (h : z ∈ H → beams l x R u = 0) : apertureField μ r H x R c F z u = 0 := by
  simp only [apertureField]
  split
  · rename_i ht
    rw [ContinuousLinearMap.comp_apply,h ht.1,map_zero]
  exact ContinuousLinearMap.zero_apply _

end Critical.Tangent.FreeSum
