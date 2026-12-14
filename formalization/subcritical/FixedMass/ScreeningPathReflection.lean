import FixedMass.ScreeningPathLaw
import FixedMass.TorusSpatialReflection

/-! Reflection symmetry of the actual screening construction. -/

open Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def ScreeningPotentialSection.reflect (U : ScreeningPotentialSection Ω) : ScreeningPotentialSection Ω where
  value z := U.value (z.1, -z.2)
  measurable_value := U.measurable_value.comp (measurable_fst.prodMk measurable_snd.neg)
  bound := U.bound
  bound_nonneg := U.bound_nonneg
  abs_le_bound z := U.abs_le_bound (z.1, -z.2)

theorem ScreeningPotentialSection.operator_reflect (U : ScreeningPotentialSection Ω)
    (ω : Ω) : U.reflect.operator ω = torusReflectOperator (U.operator ω) := by
  ext u : 1
  rw [torusReflectOperator_apply]
  let R := unitTorusReflectionIsometry
  apply Lp.ext
  have hNeg := measurePreserving_unitTorus_neg.quasiMeasurePreserving
  filter_upwards [U.reflect.operator_coe ω u,
    unitTorusReflectionIsometry_coe (U.operator ω (R u)),
    hNeg.ae (U.operator_coe ω (R u)), hNeg.ae (unitTorusReflectionIsometry_coe u)]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, show R u (-z) = u (- -z) from h₄]
  simp [ScreeningPotentialSection.reflect]

private theorem preimage_closedBall_neg (x : UnitTorus) (b : ℝ) :
    (Neg.neg : UnitTorus → UnitTorus) ⁻¹' Metric.closedBall x b = Metric.closedBall (-x) b := by
  ext z
  simp only [mem_preimage, Metric.mem_closedBall]
  rw [show dist (-z) x = dist z (-x) by
    simpa only [neg_neg] using dist_neg_neg z (-x)]

theorem screeningEnergy_reflect (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (x : UnitTorus) :
    screeningEnergy m hm q U.reflect ω (-x) = screeningEnergy m hm q U ω x := by
  unfold screeningEnergy
  rw [← preimage_closedBall_neg x, unitTorusLocalEnergy_reflect hm (pow_pos q.radius_pos 2),
    U.operator_reflect, torusReflectOperator_apply_twice]

theorem physicalScreeningIncrement_reflect (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (c : Ω → UnitTorusCandidate) (ω : Ω) (x : UnitTorus) :
    physicalScreeningIncrement m hm q U.reflect (mapMarkedCentres Neg.neg ∘ c) (ω, -x) =
      physicalScreeningIncrement m hm q U c (ω,x) := by
  classical
  unfold physicalScreeningIncrement addScreeningPotential
  have hMem :
      -x ∈ screeningRegion q.width q.delta
        (fun j => -((c ω).2 j).1) (fun j => ((c ω).2 j).2) (screeningEnergy m hm q U.reflect ω) ↔
      x ∈ screeningRegion q.width q.delta
        (fun j => ((c ω).2 j).1) (fun j => ((c ω).2 j).2) (screeningEnergy m hm q U ω) := by
    simp only [screeningRegion, mem_setOf_eq, screeningEnergy_reflect, dist_neg_neg]
  exact if_congr hMem rfl rfl

def ScreeningStep.reflect (s : ScreeningStep Ω) : ScreeningStep Ω where
  radius := s.radius
  candidates := mapMarkedCentres Neg.neg ∘ s.candidates
  measurable_candidates := (measurePreserving_mapMarkedCentres measurePreserving_unitTorus_neg 0)
    |>.measurable.comp s.measurable_candidates

theorem ScreeningPotentialSection.advance_reflect (U : ScreeningPotentialSection Ω)
    (m : ℝ) (hm : 0 < m) (s : ScreeningStep Ω) :
    U.reflect.advance m hm s.reflect.radius s.reflect.candidates s.reflect.measurable_candidates =
      (U.advance m hm s.radius s.candidates s.measurable_candidates).reflect := by
  apply ScreeningPotentialSection.ext_value_bound
  · funext p
    change (U.value (p.1, -p.2) - _) = (U.value (p.1, -p.2) - _)
    congr 1
    have h := physicalScreeningIncrement_reflect m hm s.radius U s.candidates p.1 (-p.2)
    rw [neg_neg] at h
    exact h
  · rfl

theorem physicalScreeningPath_reflect (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω)) :
    physicalScreeningPath m hm U.reflect (ss.map ScreeningStep.reflect) =
      (physicalScreeningPath m hm U ss).reflect := by
  induction ss generalizing U with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, physicalScreeningPath, ScreeningPotentialSection.advance_reflect]
    exact ih _

theorem physicalScreeningOnProduct_reflect {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (b : Ω → Ω) (hb : Measurable b) (hU : U.reindex b hb = U.reflect) :
    (physicalScreeningOnProduct m hm U q).reindex (mapScreeningSamples b Neg.neg)
      (hb.prodMap (measurable_pi_lambda _ fun i ↦
        (measurePreserving_mapMarkedCentres measurePreserving_unitTorus_neg 0).measurable.comp
          (measurable_pi_apply i))) =
      (physicalScreeningOnProduct m hm U q).reflect := by
  unfold physicalScreeningOnProduct
  rw [← physicalScreeningPath_reindex, ← physicalScreeningPath_reflect]
  congr 1
  · exact congrArg (fun V : ScreeningPotentialSection Ω ↦
      V.reindex (Prod.fst : Ω × (Fin n → UnitTorusCandidate) → Ω) measurable_fst) hU
  · simp only [List.map_ofFn]
    rfl

/-- Exact reflection invariance of all joint action probes of the
physical screening path under the law of the actual continuous
mollified input and the marked Poisson schedule. -/
theorem law_canonicalPhysicalScreening_reflect
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {I : Type*} (f : I → UnitTorusL2) :
    let μ := physicalScreeningProductLaw (P.map (φ.sample W ε)) L q
    let U := physicalScreeningOnProduct m hm
      (canonicalClampedScreeningInitial hB strength ε counterterm) q
    μ.map (fun p i ↦ torusReflectOperator (U.operator p) (f i)) =
      μ.map (fun p i ↦ U.operator p (f i)) := by
  let μ₀ := P.map (φ.sample W ε)
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map (φ.measurable_sample W ε).aemeasurable
  let μ := physicalScreeningProductLaw μ₀ L q
  let U₀ := canonicalClampedScreeningInitial hB strength ε counterterm
  let U := physicalScreeningOnProduct m hm U₀ q
  let b (u : C(UnitTorus, ℂ)) := u.comp ⟨Neg.neg, continuous_neg⟩
  have hb : MeasurePreserving b μ₀ μ₀ := φ.measurePreserving_sample_reflect W hε
  let F := mapScreeningSamples (n := n) b Neg.neg
  have hF : MeasurePreserving F μ μ :=
    measurePreserving_mapScreeningSamples L q hb measurePreserving_unitTorus_neg
  have hU₀ : U₀.reindex b hb.measurable = U₀.reflect := by
    apply ScreeningPotentialSection.ext_value_bound <;> rfl
  have hU : U.reindex F hF.measurable = U.reflect :=
    physicalScreeningOnProduct_reflect m hm U₀ q b hb.measurable hU₀
  let G (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (i : I) := U.operator p (f i)
  have hG : Measurable G := measurable_pi_lambda _ fun i ↦ U.operator_measurable (f i)
  have hIntertwine (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) :
      G (F p) = (fun i ↦ torusReflectOperator (U.operator p) (f i)) := by
    funext i
    change U.operator (F p) (f i) = _
    rw [← U.operator_reindex F hF.measurable, hU, U.operator_reflect]
  change μ.map (fun p i ↦ torusReflectOperator (U.operator p) (f i)) = μ.map G
  rw [← show G ∘ F = _ from funext hIntertwine, ← Measure.map_map hG hF.measurable, hF.map_eq]

end FixedMass
