import PAM4D.TaggedEndpointCovarianceMass

/-!
# Exact Haar volume factor for the physical covariance zero mode
-/

open Filter Function MeasureTheory Set
open scoped ContinuousMap ENNReal Polynomial

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

/-- Full endpoint order is `((x₀,y₀),(x₁,y₁))`. Removing the common
translation leaves the physical relative order `(y₀,x₁,y₁)` and exactly
one torus volume in either the scalar or retained coefficient space. -/
theorem taggedCovariance_zeroMode_eq_anchored_mass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ((PAMTorus L × PAMTorus L) × (PAMTorus L × PAMTorus L)) → E) (hF : Integrable F)
    (hStationary : ∀ a z, F (((a + z.1.1),(a + z.1.2)),((a + z.2.1),(a + z.2.2))) = F z) :
    (∫ z, F z) = (L ^ 4 : ℝ) • ∫ z : PAMTorus L × (PAMTorus L × PAMTorus L), F ((0,z.1), z.2) := by
  let T := PAMTorus L
  let μ : Measure T := volume
  let ν : Measure (T × (T × T)) := volume
  let e : (T × T) × (T × T) ≃ᵐ T × (T × (T × T)) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e volume volume := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have he' : MeasurePreserving e.symm volume volume := MeasurePreserving.symm e he
  have hI : Integrable (fun z : T × (T × (T × T)) => F (e.symm z)) (μ.prod ν) :=
    he'.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hF
  have hAnchor (a : T) : (∫ z : T × (T × T), F ((a,z.1), z.2)) = ∫ z : T × (T × T), F ((0,z.1), z.2) := by
    let c := MeasurableEquiv.addLeft a
    let c' := c.prodCongr (c.prodCongr c)
    have hc : MeasurePreserving c μ μ := volume_preserving_pi fun i => measurePreserving_add_left volume (a i)
    have hMP : MeasurePreserving c' ν ν := hc.prod (hc.prod hc)
    have h := hMP.integral_comp' (fun z : T × (T × T) => F ((a,z.1), z.2))
    change (∫ z : T × (T × T), F ((a,a + z.1), (a + z.2.1, a + z.2.2))) = _ at h
    rw [← h]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    have hS := hStationary a ((0,z.1),z.2)
    simpa only [add_zero] using hS
  calc
    _ = ∫ z : T × (T × (T × T)), F (e.symm z) := (he'.integral_comp' F).symm
    _ = ∫ a : T, ∫ z : T × (T × T), F ((a,z.1), z.2) := integral_prod _ hI
    _ = _ := by
      simp_rw [hAnchor]
      rw [integral_const, Measure.real, torusVolume4, ENNReal.toReal_ofReal (by positivity)]

end PAM4D
