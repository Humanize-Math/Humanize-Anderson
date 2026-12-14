import FixedMass.PoissonCandidateSymmetry

/-! Equivariance of the actual finite screening path and its Rayleigh
tests under physical translations of potentials and centres. -/

open Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def ScreeningPotentialSection.translate (U : ScreeningPotentialSection Ω)
    (a : UnitTorus) : ScreeningPotentialSection Ω where
  value z := U.value (z.1, z.2 - a)
  measurable_value := U.measurable_value.comp (measurable_fst.prodMk (measurable_snd.sub_const a))
  bound := U.bound
  bound_nonneg := U.bound_nonneg
  abs_le_bound z := U.abs_le_bound (z.1, z.2 - a)

private theorem measurePreserving_sub_torus (a : UnitTorus) :
    MeasurePreserving (fun z : UnitTorus ↦ z - a) (volume : Measure UnitTorus) volume := by
  simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
    measurePreserving_add_right (volume : Measure UnitTorus) (-a)

private theorem torusTranslationIsometry_apply_ae (a : UnitTorus) (u : UnitTorusL2) :
    ⇑(torusTranslationIsometry a u) =ᵐ[(volume : Measure UnitTorus)] fun z ↦ u (z - a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_torus a)

theorem ScreeningPotentialSection.operator_translate (U : ScreeningPotentialSection Ω)
    (a : UnitTorus) (ω : Ω) :
    (U.translate a).operator ω = torusTranslateOperator a (U.operator ω) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [torusTranslateOperator_apply, torusTranslationIsometry_symm]
  let T := torusTranslationIsometry (-a)
  apply Lp.ext
  have hShift := (measurePreserving_sub_torus a).quasiMeasurePreserving
  filter_upwards [(U.translate a).operator_coe ω u,
    torusTranslationIsometry_apply_ae a (U.operator ω (T u)),
    hShift.ae (U.operator_coe ω (T u)),
    hShift.ae (torusTranslationIsometry_apply_ae (-a) u)] with z h₁ h₂ h₃ h₄
  change ((U.translate a).operator ω u) z = (torusTranslationIsometry a (U.operator ω (T u))) z
  rw [h₁, h₂, h₃, show (T u) (z - a) = u (z - a - -a) from h₄]
  simp [ScreeningPotentialSection.translate]

private theorem torusTranslateOperator_inverse (a : UnitTorus) (U : UnitTorusOperator) :
    torusTranslateOperator (-a) (torusTranslateOperator a U) = U := by
  apply ContinuousLinearMap.ext
  intro u
  rw [torusTranslateOperator_apply, torusTranslateOperator_apply,
    ← torusTranslationIsometry_symm a, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

private theorem preimage_closedBall_sub (a x : UnitTorus) (b : ℝ) :
    (fun z ↦ z - a) ⁻¹' Metric.closedBall x b = Metric.closedBall (a + x) b := by
  ext z
  simp only [mem_preimage, Metric.mem_closedBall]
  have h : dist (z - a) x = dist z (a + x) := by
    simpa only [add_comm a x, add_sub_cancel_right] using dist_sub_right z (a + x) a
  rw [h]

/-- Translating the potential and the testing cube together preserves
the actual pre-screening Rayleigh infimum. -/
theorem screeningEnergy_translate (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (a : UnitTorus) (ω : Ω) (x : UnitTorus) :
    screeningEnergy m hm q (U.translate a) ω (a + x) = screeningEnergy m hm q U ω x := by
  unfold screeningEnergy
  rw [← preimage_closedBall_sub a x, unitTorusLocalEnergy_translate hm (pow_pos q.radius_pos 2),
    U.operator_translate, torusTranslateOperator_inverse]

theorem physicalScreeningIncrement_translate (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (a : UnitTorus) (ω : Ω) (x : UnitTorus) :
    physicalScreeningIncrement m hm q (U.translate a)
      (mapMarkedCentres (fun y ↦ a + y) ∘ c) (ω, a + x) =
        physicalScreeningIncrement m hm q U c (ω, x) := by
  classical
  unfold physicalScreeningIncrement addScreeningPotential
  have hMem :
      a + x ∈ screeningRegion q.width q.delta
        (fun j => a + ((c ω).2 j).1) (fun j => ((c ω).2 j).2)
        (screeningEnergy m hm q (U.translate a) ω) ↔
      x ∈ screeningRegion q.width q.delta
        (fun j => ((c ω).2 j).1) (fun j => ((c ω).2 j).2)
        (screeningEnergy m hm q U ω) := by
    simp only [screeningRegion, mem_setOf_eq, screeningEnergy_translate]
    have hDist (y : UnitTorus) : dist (a + x) (a + y) = dist x y := by
      simpa only [add_comm a] using dist_add_right x y a
    simp_rw [hDist]
  exact if_congr hMem rfl rfl

def ScreeningStep.translate (s : ScreeningStep Ω) (a : UnitTorus) : ScreeningStep Ω where
  radius := s.radius
  candidates := mapMarkedCentres (fun y ↦ a + y) ∘ s.candidates
  measurable_candidates := (measurePreserving_translateMarkedCentres a 0).measurable.comp
    s.measurable_candidates

theorem ScreeningPotentialSection.ext_value_bound
    {U V : ScreeningPotentialSection Ω} (h : U.value = V.value) (hB : U.bound = V.bound) :
    U = V := by
  cases U
  cases V
  cases h
  cases hB
  rfl

theorem ScreeningPotentialSection.advance_translate (U : ScreeningPotentialSection Ω)
    (m : ℝ) (hm : 0 < m) (s : ScreeningStep Ω) (a : UnitTorus) :
    (U.translate a).advance m hm (s.translate a).radius
        (s.translate a).candidates (s.translate a).measurable_candidates =
      (U.advance m hm s.radius s.candidates s.measurable_candidates).translate a := by
  apply ScreeningPotentialSection.ext_value_bound
  · funext p
    change (U.value (p.1, p.2 - a) - _) = (U.value (p.1, p.2 - a) - _)
    congr 1
    have h := physicalScreeningIncrement_translate m hm s.radius U s.candidates a p.1 (p.2 - a)
    rw [show a + (p.2 - a) = p.2 by abel] at h
    exact h
  · rfl

/-- The entire deterministic screening path commutes with simultaneous
translation of the initial potential and every marked candidate
configuration. -/
theorem physicalScreeningPath_translate (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω)) (a : UnitTorus) :
    physicalScreeningPath m hm (U.translate a) (ss.map fun s ↦ s.translate a) =
      (physicalScreeningPath m hm U ss).translate a := by
  induction ss generalizing U with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, physicalScreeningPath, ScreeningPotentialSection.advance_translate]
    exact ih _

end FixedMass
