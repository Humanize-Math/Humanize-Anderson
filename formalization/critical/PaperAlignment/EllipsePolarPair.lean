import PaperAlignment.EllipsePolarPlane
import Mathlib.MeasureTheory.Group.Prod

/-! Split the four independent coordinates into two planes and shear
the positive quadrant to the triangle 0 < first square < full square. -/
noncomputable section
namespace Critical.Shape.Ellipse
open MeasureTheory Set PAM4D
open scoped ENNReal
set_option maxHeartbeats 550000
local notation "X" => PAM4D.Coordinates 4
local notation "Y" => PAM4D.Coordinates 2

def both (x : X) : Y × Y :=
  (fun i => x (Fin.castAdd 2 i), fun i => x (Fin.natAdd 2 i))

def skew (p : ℝ × ℝ) : ℝ × ℝ := (p.1+p.2,p.1)

def wedge : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}

def splitRadius (x : X) : ℝ × ℝ := (square x,x 0 ^ 2+x 1 ^ 2)

theorem measurable_wedge : MeasurableSet wedge :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)

theorem plane_split : MeasurePreserving both volume volume := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (@finSumFinEquiv 2 2).symm
  have he := volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have he' := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  exact he'.comp he

theorem measure_quadrant :
    MeasurePreserving ((Prod.map planeSq planeSq) ∘ both) volume
      ((area*area) • volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  let ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  haveI : SigmaFinite (area • ν) := by
    have hc : area • ν = area.toNNReal • ν := by
      change _ = (area.toNNReal : ℝ≥0∞) • ν
      rw [ENNReal.coe_toNNReal area_finite]
    rw [hc]
    infer_instance
  have hp : (area • ν).prod (area • ν) =
      (area*area) • volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    change _ = (area*area) • ((volume : Measure ℝ).prod volume).restrict _
    rw [← Measure.prod_restrict]
    refine Measure.prod_eq (fun s t _ _ => ?_)
    simp only [ν,Measure.smul_apply,smul_eq_mul,Measure.prod_prod]
    ac_rfl
  rw [← hp]
  exact (plane_measure.prod plane_measure).comp plane_split

theorem measure_wedge :
    MeasurePreserving splitRadius volume ((area*area) • volume.restrict wedge) := by
  have hp : MeasurePreserving skew volume volume :=
    Measure.measurePreserving_swap.comp (measurePreserving_prod_add volume volume)
  have hpre : skew ⁻¹' wedge = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext x
    simp [skew,wedge]
  have hw : MeasurePreserving skew
      ((area*area) • volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
      ((area*area) • volume.restrict wedge) := by
    refine ⟨hp.measurable,?_⟩
    rw [Measure.map_smul,← hpre,← Measure.restrict_map hp.measurable measurable_wedge,hp.map_eq]
  have he : splitRadius = skew ∘ Prod.map planeSq planeSq ∘ both := by
    funext x
    unfold splitRadius
    rw [square_split]
    rfl
  rw [he]
  exact hw.comp measure_quadrant

end Critical.Shape.Ellipse
end
