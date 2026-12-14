import FixedMass.StationaryPairMass
import FixedMass.RegionalPoissonGaussian

/-! The full four-endpoint mass of the product of two stationary
kernel means and one internal connector. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev X := UnitTorus × UnitTorus

def pairJoinedExteriorReorder : X × X ≃ᵐ X × X where
  toFun p := ((p.1.1,p.2.1),(p.2.2,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.1.2,p.2.1))
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl
  measurable_toFun := (((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  measurable_invFun := (((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))

theorem measurePreserving_pairJoinedExteriorReorder :
    MeasurePreserving pairJoinedExteriorReorder
      (((volume : Measure UnitTorus).prod volume).prod ((volume : Measure UnitTorus).prod volume))
      (((volume : Measure UnitTorus).prod volume).prod ((volume : Measure UnitTorus).prod volume)) := by
  let ν : Measure X := (volume : Measure UnitTorus).prod (volume : Measure UnitTorus)
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  exact (MeasurePreserving.prod (MeasurePreserving.id ν) (Measure.measurePreserving_swap)).comp
    (measurePreserving_regroup_independent_pairs (volume : Measure UnitTorus) volume volume volume)

set_option maxHeartbeats 1300000 in
theorem stationaryKernel_pair_product_mass (F G : X → ℂ) (K : UnitTorus → ℂ)
    (hF : Measurable F) (hG : Measurable G) (hK : Measurable K)
    {A B C : ℝ} (hFb : ∀ z, ‖F z‖ ≤ A) (hGb : ∀ z, ‖G z‖ ≤ B) (hKb : ∀ z, ‖K z‖ ≤ C)
    (hFS : ∀ a z, F (a+z.1,a+z.2) = F z) (hGS : ∀ a z, G (a+z.1,a+z.2) = G z) :
    let ν : Measure X := (volume : Measure UnitTorus).prod (volume : Measure UnitTorus)
    (∫ x : Fin 2 × Bool → UnitTorus,
      K (x (0,true)-x (1,false))*F (x (0,false),x (0,true))*G (x (1,false),x (1,true))) =
      (∫ z,K z) * ((∫ z,F z ∂ν)*(∫ z,G z ∂ν)) := by
  intro ν
  let T := UnitTorus
  letI : IsProbabilityMeasure (volume : Measure T) := ⟨by rw [torusVolume4]; norm_num⟩
  let J (x : Fin 2 × Bool → T) :=
    K (x (0,true)-x (1,false))*F (x (0,false),x (0,true))*G (x (1,false),x (1,true))
  let E := taggedCovarianceEndpointArrayEquiv4 (L := 1)
  let R := pairJoinedExteriorReorder
  have hE := taggedCovarianceEndpointArrayEquiv4_measurePreserving (L := 1)
  have he : MeasurePreserving (R.trans E) (ν.prod ν) volume :=
    hE.comp measurePreserving_pairJoinedExteriorReorder
  let f (z w : X) := K (w.1-w.2)*F (z.1,w.1)*G (w.2,z.2)
  have hm : Measurable (uncurry f) :=
    ((hK.comp ((measurable_fst.sub measurable_snd).comp measurable_snd)).mul
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))).mul
      (hG.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hKb 0)
  have hA : 0 ≤ A := (norm_nonneg _).trans (hFb (0,0))
  have hi : Integrable (uncurry f) (ν.prod ν) :=
    (integrable_const (C*A*B)).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ by
      change ‖K (p.2.1-p.2.2)*F (p.1.1,p.2.1)*G (p.2.2,p.1.2)‖ ≤ _
      simp only [norm_mul]
      exact mul_le_mul (mul_le_mul (hKb _) (hFb _) (norm_nonneg _) hC) (hGb _)
        (norm_nonneg _) (mul_nonneg hC hA))
  have hJoin (w : X) : (∫ z,f z w ∂ν) =
      K (w.1-w.2)*((∫ z,F z ∂ν)*(∫ z,G z ∂ν)) := by
    change (∫ z : X, K (w.1-w.2)*F (z.1,w.1)*G (w.2,z.2) ∂ν) = _
    simp_rw [mul_assoc,integral_const_mul]
    rw [show (∫ z : X,F (z.1,w.1)*G (w.2,z.2) ∂ν) =
        (∫ u,F (u,w.1))*(∫ v,G (w.2,v)) from
      integral_prod_mul (fun u ↦ F (u,w.1)) (fun v ↦ G (w.2,v))]
    rw [(stationaryKernel_pair_section_mass F hF hFb hFS w.1).1,
      (stationaryKernel_pair_section_mass G hG hGb hGS w.2).2]
  have hKmass : (∫ w : X,K (w.1-w.2) ∂ν) = ∫ z,K z := by
    have hh : Integrable (fun w : X ↦ K (w.1-w.2)) ν :=
      (integrable_const C).mono' (hK.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
        (.of_forall fun w ↦ hKb (w.1-w.2))
    rw [integral_prod _ hh]
    have hsec (u : T) : (∫ v,K (u-v)) = ∫ v,K v := by
      let S := (MeasurableEquiv.neg T).trans (MeasurableEquiv.addLeft u)
      have hs : MeasurePreserving S (volume : Measure T) volume :=
        (measurePreserving_add_left volume u).comp measurePreserving_unitTorus_neg
      simpa only [S,sub_eq_add_neg] using hs.integral_comp' K
    simp_rw [hsec,integral_const,measureReal_univ_eq_one,one_smul]
  change (∫ x,J x) = _
  calc
    _ = ∫ w : X × X,uncurry f w ∂ν.prod ν := (he.integral_comp' J).symm
    _ = ∫ z : X,∫ w : X,f z w ∂ν ∂ν := integral_prod _ hi
    _ = ∫ w : X,∫ z : X,f z w ∂ν ∂ν := integral_integral_swap hi
    _ = _ := by
      simp_rw [hJoin,integral_mul_const,hKmass]

end FixedMass

