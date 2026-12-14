import FixedMass.MicroscopicNoiseSymmetry
import FixedMass.ScreeningPathTranslation

/-! Stationarity of the actual finite screening path with the physical
mollified white noise and the marked Poisson schedule. -/

open Function MeasureTheory PAM4D
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def ScreeningPotentialSection.reindex (U : ScreeningPotentialSection Ω)
    (f : Ξ → Ω) (hf : Measurable f) : ScreeningPotentialSection Ξ where
  value z := U.value (f z.1, z.2)
  measurable_value := U.measurable_value.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  bound := U.bound
  bound_nonneg := U.bound_nonneg
  abs_le_bound z := U.abs_le_bound (f z.1,z.2)

theorem ScreeningPotentialSection.operator_reindex (U : ScreeningPotentialSection Ω)
    (f : Ξ → Ω) (hf : Measurable f) (ω : Ξ) :
    (U.reindex f hf).operator ω = U.operator (f ω) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(U.reindex f hf).operator_coe ω u, U.operator_coe (f ω) u] with x h₁ h₂
  rw [h₁, h₂]
  rfl

def ScreeningStep.reindex (s : ScreeningStep Ω) (f : Ξ → Ω) (hf : Measurable f) :
    ScreeningStep Ξ where
  radius := s.radius
  candidates := s.candidates ∘ f
  measurable_candidates := s.measurable_candidates.comp hf

theorem ScreeningPotentialSection.advance_reindex (U : ScreeningPotentialSection Ω)
    (m : ℝ) (hm : 0 < m) (s : ScreeningStep Ω) (f : Ξ → Ω) (hf : Measurable f) :
    (U.reindex f hf).advance m hm (s.reindex f hf).radius
        (s.reindex f hf).candidates (s.reindex f hf).measurable_candidates =
      (U.advance m hm s.radius s.candidates s.measurable_candidates).reindex f hf := by
  apply ScreeningPotentialSection.ext_value_bound
  · rfl
  · rfl

theorem physicalScreeningPath_reindex (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (ss : List (ScreeningStep Ω)) (f : Ξ → Ω) (hf : Measurable f) :
    physicalScreeningPath m hm (U.reindex f hf) (ss.map fun s ↦ s.reindex f hf) =
      (physicalScreeningPath m hm U ss).reindex f hf := by
  induction ss generalizing U with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, physicalScreeningPath, ScreeningPotentialSection.advance_reindex]
    exact ih _

theorem physicalScreeningOnProduct_translate {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (a : UnitTorus) (b : Ω → Ω) (hb : Measurable b)
    (hU : U.reindex b hb = U.translate a) :
    (physicalScreeningOnProduct m hm U q).reindex (mapScreeningSamples b (a + ·))
      (hb.prodMap (measurable_pi_lambda _ fun i ↦
        (measurePreserving_translateMarkedCentres a 0).measurable.comp (measurable_pi_apply i))) =
      (physicalScreeningOnProduct m hm U q).translate a := by
  unfold physicalScreeningOnProduct
  rw [← physicalScreeningPath_reindex, ← physicalScreeningPath_translate]
  congr 1
  · exact congrArg (fun V : ScreeningPotentialSection Ω ↦
      V.reindex (Prod.fst : Ω × (Fin n → UnitTorusCandidate) → Ω) measurable_fst) hU
  · simp only [List.map_ofFn]
    rfl

def canonicalClampedScreeningInitial {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) : ScreeningPotentialSection C(UnitTorus, ℂ) :=
  clampedScreeningInitial hB strength ε counterterm id measurable_id

/-- Every finite list of action probes has a stationary law for the
actual truncated, marked screening construction. -/
theorem law_canonicalPhysicalScreening_translate
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (a : UnitTorus)
    {I : Type*} (f : I → UnitTorusL2) :
    let μ := physicalScreeningProductLaw (P.map (φ.sample W ε)) L q
    let U := physicalScreeningOnProduct m hm
      (canonicalClampedScreeningInitial hB strength ε counterterm) q
    μ.map (fun p i ↦ torusTranslateOperator a (U.operator p) (f i)) =
      μ.map (fun p i ↦ U.operator p (f i)) := by
  let μ₀ := P.map (φ.sample W ε)
  letI : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map (φ.measurable_sample W ε).aemeasurable
  let μ := physicalScreeningProductLaw μ₀ L q
  let U₀ := canonicalClampedScreeningInitial hB strength ε counterterm
  let U := physicalScreeningOnProduct m hm U₀ q
  let b (u : C(UnitTorus, ℂ)) := u.comp ⟨(· - a), continuous_id.sub continuous_const⟩
  have hb : MeasurePreserving b μ₀ μ₀ := φ.measurePreserving_sample_translate W hε a
  let F := mapScreeningSamples (n := n) b (a + ·)
  have hF : MeasurePreserving F μ μ :=
    measurePreserving_mapScreeningSamples L q hb (measurePreserving_add_left volume a)
  have hU₀ : U₀.reindex b hb.measurable = U₀.translate a := by
    apply ScreeningPotentialSection.ext_value_bound
    · funext p
      rfl
    · rfl
  have hU : U.reindex F hF.measurable = U.translate a :=
    physicalScreeningOnProduct_translate m hm U₀ q a b hb.measurable hU₀
  let G (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (i : I) := U.operator p (f i)
  have hG : Measurable G := measurable_pi_lambda _ fun i ↦ U.operator_measurable (f i)
  have hIntertwine (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) :
      G (F p) = (fun i ↦ torusTranslateOperator a (U.operator p) (f i)) := by
    funext i
    change U.operator (F p) (f i) = _
    rw [← U.operator_reindex F hF.measurable, hU, U.operator_translate]
  change μ.map (fun p i ↦ torusTranslateOperator a (U.operator p) (f i)) = μ.map G
  rw [← show G ∘ F = _ from funext hIntertwine, ← Measure.map_map hG hF.measurable, hF.map_eq]

theorem physicalScreeningOnProduct_reindex {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (f : Ξ → Ω) (hf : Measurable f) :
    (physicalScreeningOnProduct m hm U q).reindex
      (Prod.map f (id : (Fin n → UnitTorusCandidate) → (Fin n → UnitTorusCandidate)))
      (hf.prodMap measurable_id) =
        physicalScreeningOnProduct m hm (U.reindex f hf) q := by
  unfold physicalScreeningOnProduct
  rw [← physicalScreeningPath_reindex, List.map_ofFn]
  rfl

/-- Stationarity on the original white-noise probability space and
the product of the actual independent candidate configurations. -/
theorem law_physicalScreening_translate
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (a : UnitTorus)
    {I : Type*} (f : I → UnitTorusL2) :
    let ξ := φ.sample W ε
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)) q
    μ.map (fun p i ↦ torusTranslateOperator a (U.operator p) (f i)) =
      μ.map (fun p i ↦ U.operator p (f i)) := by
  let ξ := φ.sample W ε
  have hξ : Measurable ξ := φ.measurable_sample W ε
  let T (p : Ω × (Fin n → UnitTorusCandidate)) := (ξ p.1,p.2)
  have hT : Measurable T := hξ.prodMap measurable_id
  let V₀ := canonicalClampedScreeningInitial hB strength ε counterterm
  let V := physicalScreeningOnProduct m hm V₀ q
  let U₀ := clampedScreeningInitial hB strength ε counterterm ξ hξ
  let U := physicalScreeningOnProduct m hm U₀ q
  let μ := physicalScreeningProductLaw P L q
  have hU₀ : V₀.reindex ξ hξ = U₀ := by
    apply ScreeningPotentialSection.ext_value_bound
    · funext p
      rfl
    · rfl
  have hU : V.reindex T hT = U := by
    change V.reindex (Prod.map ξ id) _ = U
    rw [physicalScreeningOnProduct_reindex, hU₀]
  have hMap : μ.map T = physicalScreeningProductLaw (P.map ξ) L q := by
    change (physicalScreeningProductLaw P L q).map (Prod.map ξ id) = _
    rw [physicalScreeningProductLaw, ← Measure.map_prod_map _ _ hξ measurable_id,
      Measure.map_id]
    rfl
  let A (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (i : I) := V.operator p (f i)
  let B₀ (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) (i : I) :=
    torusTranslateOperator a (V.operator p) (f i)
  have hA : Measurable A := measurable_pi_lambda _ fun i ↦ V.operator_measurable (f i)
  have hB₀ : Measurable B₀ := measurable_pi_lambda _ fun i ↦ (torusTranslationIsometry a).continuous.measurable.comp
    (V.operator_measurable ((torusTranslationIsometry a).symm (f i)))
  change μ.map (fun p i ↦ torusTranslateOperator a (U.operator p) (f i)) =
    μ.map (fun p i ↦ U.operator p (f i))
  have hPoint (p : Ω × (Fin n → UnitTorusCandidate)) : V.operator (T p) = U.operator p := by
    rw [← V.operator_reindex T hT, hU]
  simp_rw [← hPoint]
  change μ.map (B₀ ∘ T) = μ.map (A ∘ T)
  rw [← Measure.map_map hB₀ hT, ← Measure.map_map hA hT, hMap]
  exact law_canonicalPhysicalScreening_translate φ W m hm hB hε strength counterterm L q a f

end FixedMass
