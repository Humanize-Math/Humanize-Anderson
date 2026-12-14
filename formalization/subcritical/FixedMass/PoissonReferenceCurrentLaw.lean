import FixedMass.PoissonReferenceResample
import FixedMass.PoissonScheduleConditioning

/-! The reference remains independent of the inserted rare event after
adding an independent current Poisson draw to the reference data. -/

open Function MeasureTheory ProbabilityTheory

noncomputable section
namespace FixedMass

theorem indepFun_with_independent_right_reference
    {Ω Ω' A B Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Ω → A} {Z : Ω → B} (hF : Measurable F) (hZ : Measurable Z)
    (hInd : IndepFun F Z P) (K : B × Ω' → Y) (hK : Measurable K) :
    IndepFun (fun ω : Ω × Ω' ↦ F ω.1) (fun ω : Ω × Ω' ↦ K (Z ω.1,ω.2)) (P.prod Q) := by
  have hPair : IndepFun (F ∘ (Prod.fst : Ω × Ω' → Ω))
      (fun ω : Ω × Ω' ↦ (Z ω.1,ω.2)) (P.prod Q) := by
    let e : ((A × B) × Ω') ≃ᵐ (A × (B × Ω')) := MeasurableEquiv.prodAssoc
    let G (ω : Ω) : A × B := (F ω,Z ω)
    have hG : Measurable G := hF.prodMk hZ
    have hId : Measurable (id : Ω' → Ω') := measurable_id
    have hGM : Measurable (Prod.map G (id : Ω' → Ω')) := hG.prodMap hId
    have hZM : Measurable (Prod.map Z (id : Ω' → Ω')) := hZ.prodMap hId
    have hLaw : P.map G = (P.map F).prod (P.map Z) :=
      (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hZ.aemeasurable).mp hInd
    letI : IsProbabilityMeasure (P.map F) := isProbabilityMeasure_map hF.aemeasurable
    letI : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map hZ.aemeasurable
    have hAssoc : MeasurePreserving e (((P.map F).prod (P.map Z)).prod Q)
        ((P.map F).prod ((P.map Z).prod Q)) := measurePreserving_prodAssoc _ _ _
    apply (indepFun_iff_map_prod_eq_prod_map_map (hF.comp measurable_fst).aemeasurable
      hZM.aemeasurable).2
    change (P.prod Q).map (e ∘ Prod.map G (id : Ω' → Ω')) =
      ((P.prod Q).map (F ∘ Prod.fst)).prod ((P.prod Q).map (Prod.map Z (id : Ω' → Ω')))
    rw [← Measure.map_map e.measurable hGM,← Measure.map_prod_map _ _ hG hId,
      ← Measure.map_prod_map _ _ hZ hId,Measure.map_id,hLaw,hAssoc.map_eq,
      ← Measure.map_map hF measurable_fst,(PAM4D.whiteNoise_measurePreserving_prod_fst P Q).map_eq]
  exact hPair.comp measurable_id hK

end FixedMass
