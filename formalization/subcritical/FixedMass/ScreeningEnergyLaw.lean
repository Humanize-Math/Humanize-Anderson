import FixedMass.ScreeningPathLaw

/-! The local screening test has the same law at every centre. -/

open Function MeasureTheory PAM4D Set
open scoped ContinuousMap FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 800000

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem screeningEnergy_reindex (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (T : Ξ → Ω) (hT : Measurable T) (p : Ξ) (x : UnitTorus) :
    screeningEnergy m hm q (U.reindex T hT) p x = screeningEnergy m hm q U (T p) x := by
  unfold screeningEnergy
  rw [U.operator_reindex]

private theorem measurable_screeningEnergy_centre (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (x : UnitTorus) :
    Measurable (fun p : Ω ↦ screeningEnergy m hm q U p x) := by
  change Measurable ((fun p : Ω × UnitTorus ↦ screeningEnergy m hm q U p.1 p.2) ∘
    (fun p : Ω ↦ (p,x)))
  exact (measurable_screeningEnergy m hm q U).comp (measurable_prodMk_right (y := x))

private theorem law_canonicalPhysicalScreeningEnergy
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (s : ScreeningRadius) (x y : UnitTorus) :
    let μ := physicalScreeningProductLaw (P.map (φ.sample W ε)) L q
    let U := physicalScreeningOnProduct m hm
      (canonicalClampedScreeningInitial hB strength ε counterterm) q
    μ.map (fun p ↦ screeningEnergy m hm s U p x) =
      μ.map (fun p ↦ screeningEnergy m hm s U p y) := by
  let a := y - x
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
    apply ScreeningPotentialSection.ext_value_bound <;> rfl
  have hU : U.reindex F hF.measurable = U.translate a :=
    physicalScreeningOnProduct_translate m hm U₀ q a b hb.measurable hU₀
  let G (p : C(UnitTorus, ℂ) × (Fin n → UnitTorusCandidate)) := screeningEnergy m hm s U p y
  have hG : Measurable G := measurable_screeningEnergy_centre m hm s U y
  have hIntertwine : G ∘ F = fun p ↦ screeningEnergy m hm s U p x := by
    funext p
    have hXY : a + x = y := sub_add_cancel y x
    change screeningEnergy m hm s U (F p) y = _
    rw [← screeningEnergy_reindex m hm s U F hF.measurable, hU, ← hXY,
      screeningEnergy_translate]
  change μ.map (fun p ↦ screeningEnergy m hm s U p x) = μ.map G
  rw [← hIntertwine, ← Measure.map_map hG hF.measurable, hF.map_eq]

/-- Local Rayleigh energies on the original white-noise and Poisson space
have the same distribution at all centres. The tested radius need not
be one of the prefix radii. -/
theorem law_physicalScreeningEnergy_at_centre
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (s : ScreeningRadius) (x y : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)) q
    μ.map (fun p ↦ screeningEnergy m hm s U p x) =
      μ.map (fun p ↦ screeningEnergy m hm s U p y) := by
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
    apply ScreeningPotentialSection.ext_value_bound <;> rfl
  have hU : V.reindex T hT = U := by
    change V.reindex (Prod.map ξ id) _ = U
    rw [physicalScreeningOnProduct_reindex, hU₀]
  have hMap : μ.map T = physicalScreeningProductLaw (P.map ξ) L q := by
    change (physicalScreeningProductLaw P L q).map (Prod.map ξ id) = _
    rw [physicalScreeningProductLaw, ← Measure.map_prod_map _ _ hξ measurable_id, Measure.map_id]
    rfl
  have hEnergy (p : Ω × (Fin n → UnitTorusCandidate)) (z : UnitTorus) :
      screeningEnergy m hm s U p z = screeningEnergy m hm s V (T p) z := by
    rw [← hU, screeningEnergy_reindex]
  change μ.map (fun p ↦ screeningEnergy m hm s U p x) = μ.map (fun p ↦ screeningEnergy m hm s U p y)
  simp_rw [hEnergy]
  change μ.map ((fun p ↦ screeningEnergy m hm s V p x) ∘ T) =
    μ.map ((fun p ↦ screeningEnergy m hm s V p y) ∘ T)
  rw [← Measure.map_map (measurable_screeningEnergy_centre m hm s V x) hT,
    ← Measure.map_map (measurable_screeningEnergy_centre m hm s V y) hT, hMap]
  exact law_canonicalPhysicalScreeningEnergy φ W m hm hB hε strength counterterm L q s x y

/-- A lower-tail bound for a single centre is a bound at every centre
of the same screened law. -/
theorem measure_physicalScreeningEnergy_lt_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m : ℝ) (hm : 0 < m) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (s : ScreeningRadius) (x y : UnitTorus) (t : ℝ) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε)
        (φ.measurable_sample W ε)) q
    μ {p | screeningEnergy m hm s U p x < t} = μ {p | screeningEnergy m hm s U p y < t} := by
  intro μ U
  change μ ((fun p ↦ screeningEnergy m hm s U p x) ⁻¹' Iio t) =
    μ ((fun p ↦ screeningEnergy m hm s U p y) ⁻¹' Iio t)
  rw [← Measure.map_apply (measurable_screeningEnergy_centre m hm s U x) measurableSet_Iio,
    ← Measure.map_apply (measurable_screeningEnergy_centre m hm s U y) measurableSet_Iio]
  exact congrArg (fun ν : Measure ℝ ↦ ν (Iio t))
    (law_physicalScreeningEnergy_at_centre φ W m hm hB hε strength counterterm L q s x y)

end FixedMass
