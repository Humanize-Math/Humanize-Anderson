import FixedMass.RareCenteredPhysicalPairing
import FixedMass.RareMorrey
import FixedMass.RareSpatialDilation
import FixedMass.RarePeriodicHeatTailL2

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareDilationLocalMassUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem rareCentered_rescaling_localMass_le (L : ℝ) [Fact (0 < L)]
    (v : UnitTorusL2) {E : Set UnitTorus} {G : Set (Coordinates 4)}
    (hE : MeasurableSet E) (hG : MeasurableSet G) (hC : G ⊆ centeredFundamentalCell4 L)
    (hMap : ∀ x ∈ G, rareTorusDilation L (torusProjection4 L x) ∈ E) :
    (∫ x in G, (rareCenteredUnitRealification L v x)^2) ≤ torusLocalMass E v := by
  let C := centeredFundamentalCell4 L
  let μ : Measure (PAMTorus L) := volume
  let ν : Measure UnitTorus := volume
  let νE : Measure (Coordinates 4) := volume
  let D := rareTorusDilation L
  let P := torusProjection4 L
  let R := Complex.reCLM.compLpL 2 μ
  let w := rareTorusRescaling L v
  let b := rareCenteredUnitRealification L v
  let b₀ (x : Coordinates 4) := (R w) (P x)
  let F (z : UnitTorus) := E.indicator (fun y ↦ ‖v y‖^2) z
  let c := L⁻¹^2
  have hL : 0 < L := Fact.out
  have hc : 0 ≤ c := sq_nonneg L⁻¹
  have hP := torusProjection4_centered_measurePreserving L
  have hD := rareTorusDilation_measurePreserving L
  have hJ : ⇑w =ᵐ[μ] fun x ↦ (c:ℂ)*v (D x) := rareTorusRescaling_coe L v
  have hR : ⇑(R w) =ᵐ[μ] fun x ↦ (w x).re := Complex.reCLM.coeFn_compLpL w
  have hb : ⇑b =ᵐ[νE] C.indicator b₀ := centeredTorusL2Embedding_coe L (R w)
  have hM : AEMeasurable (D ∘ P) (νE.restrict C) := (hD.measurable.comp hP.measurable).aemeasurable
  have hMapMeasure : Measure.map (D ∘ P) (νE.restrict C) = ENNReal.ofReal (L^4) • ν := by
    rw [← Measure.map_map hD.measurable hP.measurable]
    rw [show Measure.map P (νE.restrict C) = μ from hP.map_eq]
    exact hD.map_eq
  have hF : Integrable F ν := ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide)).indicator hE
  have hFM : Measurable F := ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).indicator hE
  have hI : Integrable (fun x ↦ F (D (P x))) (νE.restrict C) := by
    have hh := hF.smul_measure (c := ENNReal.ofReal (L^4)) ENNReal.ofReal_ne_top
    rw [← hMapMeasure] at hh
    exact hh.comp_aemeasurable hM
  have hBound : ∀ᵐ x ∂(νE.restrict C), G.indicator (fun x ↦ (b x)^2) x ≤ c^2*F (D (P x)) := by
    filter_upwards [ae_restrict_of_ae hb,hP.quasiMeasurePreserving.ae hJ,hP.quasiMeasurePreserving.ae hR,
      ae_restrict_mem (centeredFundamentalCell4_measurable L)] with x hx hw' hR' hxC
    by_cases hxG : x ∈ G
    · have hE' := hMap x hxG
      change w (P x) = (c:ℂ)*v (D (P x)) at hw'
      change (R w) (P x) = (w (P x)).re at hR'
      rw [indicator_of_mem hxG,hx,indicator_of_mem hxC,show b₀ x = (R w) (P x) from rfl,hR',hw']
      rw [show F (D (P x)) = ‖v (D (P x))‖^2 from indicator_of_mem hE' _]
      have hh := (sq_le_sq₀ (abs_nonneg (((c:ℂ)*v (D (P x))).re)) (norm_nonneg _)).mpr
        (Complex.abs_re_le_norm ((c:ℂ)*v (D (P x))))
      rw [sq_abs,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,mul_pow] at hh
      exact hh
    · rw [indicator_of_not_mem hxG]
      exact mul_nonneg (sq_nonneg _) (by
        by_cases h : D (P x) ∈ E
        · rw [show F (D (P x)) = ‖v (D (P x))‖^2 from indicator_of_mem h _]
          exact sq_nonneg _
        · rw [show F (D (P x)) = 0 from indicator_of_not_mem h _])
  have hLeft : (∫ x in G, (b x)^2) = ∫ x in C, G.indicator (fun x ↦ (b x)^2) x := by
    rw [integral_indicator hG,Measure.restrict_restrict hG,inter_eq_left.mpr hC]
  have hRight : (∫ x in C,c^2*F (D (P x))) = torusLocalMass E v := by
    rw [integral_const_mul]
    have hh := integral_map hM (hFM.aestronglyMeasurable (μ := Measure.map (D ∘ P) (νE.restrict C)))
    change (∫ z,F z ∂Measure.map (D ∘ P) (νE.restrict C)) =
      (∫ x in C,F (D (P x))) at hh
    rw [← hh,hMapMeasure,integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
    rw [show (∫ z,F z) = torusLocalMass E v from integral_indicator hE]
    dsimp only [c]
    rw [smul_eq_mul,← mul_assoc]
    have he : (L⁻¹^2)^2*L^4 = 1 := by field_simp [hL.ne'] <;> ring
    rw [he,one_mul]
  rw [hLeft,← hRight]
  exact integral_mono_ae (((rareEuclideanL2_integrable_sq b).indicator hG).restrict) (hI.const_mul _) hBound

end FixedMass
