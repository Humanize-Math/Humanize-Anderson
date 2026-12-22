import Critical.AnnulusFreeApertureCross

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Set Filter Topology Metric
open scoped FixedMass InnerProductSpace
local instance whirlApertureCommutingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Cylindrical Cylindrical.Channel Cylindrical.Local
set_option maxHeartbeats 470000

variable {l : ℕ}

private theorem first_beam (p : UnitTorus) (R : ℝ) (u : Directions l) :
    beams l p R u = (shutter l p R).restrict u := by
  let w := shutter l p R
  change (w.space.orthogonalProjection u : Directions l) = _
  apply Submodule.eq_orthogonalProjection_of_mem_orthogonal (w.inside u)
  exact fun v hv => w.orthogonal u ⟨v,hv⟩

private theorem gate_commute {U V : Set UnitTorus} (hu : MeasurableSet U)
    (hv : MeasurableSet V) (u : RealTorusL2) :
    cut U hu (cut V hv u) = cut V hv (cut U hu u) := by
  apply Lp.ext
  filter_upwards [cut_ae U hu (cut V hv u),cut_ae V hv (cut U hu u),
    cut_ae U hu u,cut_ae V hv u] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂]
  by_cases hx : z ∈ U <;> by_cases hy : z ∈ V <;> simp [hx,hy,h₃,h₄]

theorem crossed_eq (l : ℕ) (x y : UnitTorus) (R S : ℝ) :
    crossBeams l x y R S = crossBeams l y x S R := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [crossBeams,ContinuousLinearMap.comp_apply,first_beam]
  ext i : 1
  exact gate_commute ((shutter l x R).measured i)
    ((shutter l y S).measured i) (u i)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem restricted_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : Ω → E →L[ℝ] ℝ} {Y : E →L[ℝ] E} {B : ℝ}
    (hu : Even.Bound μ 2 (fun z => (F z - G z).comp Y) (B/2))
    (hv : Even.Bound μ 2 (fun z => (G z).comp Y) (B/2))
    (X : E →L[ℝ] E) (hx : ‖X‖ ≤ 1) :
    Even.Bound μ 2 (fun z => (F z).comp (Y.comp X)) B := by
  have hh : Even.Bound μ 2 (fun z => (F z).comp Y) B := by
    have he := hu.add hv (by decide)
    simp only [ContinuousLinearMap.sub_comp,sub_add_cancel,add_halves] at he
    exact he
  let L : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E E ℝ).flip X
  have hL : Even.Bound μ 2 (L ∘ fun z => (F z).comp Y) B := by
    refine hh.major (L.continuous.comp_aestronglyMeasurable hh.measured) ?_
    exact .of_forall fun z => (((F z).comp Y).opNorm_comp_le X).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx)
  exact hL

theorem crossed_bound {x y : UnitTorus} {R S B : ℝ}
    {F G : Ω → (Directions l) →L[ℝ] ℝ}
    (hu : Even.Bound μ 2 (fun z => (F z - G z).comp (beams l y S)) (B/2))
    (hv : Even.Bound μ 2 (fun z => (G z).comp (beams l y S)) (B/2)) :
    Even.Bound μ 2 (fun z => (F z).comp (crossBeams l x y R S)) B := by
  rw [crossed_eq]
  exact restricted_bound (E:=Directions l) (Y:=beams l y S) (F:=F) (G:=G)
    hu hv (beams l x R) (beam_norm _ _ _)

end Critical.Tangent.FreeSum
