import FixedMass.ScreeningPhysicalPath
import Mathlib.Probability.ProductMeasure

/-! A common space for the original noise and all cutoff-dependent
marked Poisson schedules. Observing one schedule recovers exactly the
physical product experiment for that cutoff. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section

namespace PAM4D

def WhiteNoiseLaw.pullback {X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure X} {P : Measure Ω} {Q : Measure Ω'} (W : WhiteNoiseLaw ν P)
    {f : Ω' → Ω} (hf : MeasurePreserving f Q P) : WhiteNoiseLaw ν Q where
  evaluate := fun u ↦ W.evaluate u ∘ f
  measurable_evaluate := fun u ↦ (W.measurable_evaluate u).comp hf.measurable
  finiteLaw u := by
    obtain ⟨d,a,hLaw,hGram⟩ := W.finiteLaw u
    refine ⟨d,a,?_,hGram⟩
    have hMeas : Measurable (fun ω i ↦ W.evaluate (u i) ω) :=
      measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (u i)
    change Q.map ((fun ω i ↦ W.evaluate (u i) ω) ∘ f) = _
    rw [← Measure.map_map hMeas hf.measurable, hf.map_eq, hLaw]

end PAM4D

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem measurePreserving_infinitePi_eval {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : I) : MeasurePreserving (fun x : ∀ j, X j ↦ x i) (Measure.infinitePi μ) (μ i) := by
  classical
  refine ⟨measurable_pi_apply i,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  let g : (j : I) → Set (X j) := update (fun _ ↦ univ) i s
  have hg : (fun x : ∀ j, X j ↦ x i) ⁻¹' s = Set.pi ({i} : Finset I) g := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.coe_singleton, Set.mem_singleton_iff]
    constructor
    · intro h j hj
      subst j
      simpa only [g, update_self] using h
    · intro h
      simpa only [g, update_self] using h i rfl
  have hgMeas : ∀ j ∈ ({i} : Finset I), MeasurableSet (g j) := by
    intro j hj
    have hj' : j = i := Finset.mem_singleton.mp hj
    subst j
    simpa only [g, update_self] using hs
  rw [hg, Measure.infinitePi_pi (μ := μ) (s := {i}) (t := g) hgMeas, Finset.prod_singleton]
  simp only [g, update_self]

variable {I Ω : Type*} [MeasurableSpace Ω]

def screeningSupply {n : I → ℕ} (L : I → ℝ) (q : ∀ i, Fin (n i) → ScreeningRadius) :
    Measure (∀ i, Fin (n i) → UnitTorusCandidate) :=
  Measure.infinitePi (fun i ↦ Measure.pi fun j ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i j).poissonRate (L i)))

private instance scheduleCandidateProbability {n : I → ℕ} (L : I → ℝ)
    (q : ∀ i, Fin (n i) → ScreeningRadius) (i : I) :
    IsProbabilityMeasure (Measure.pi fun j ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i j).poissonRate (L i))) := by
  letI : ∀ j : Fin (n i), IsProbabilityMeasure
      (poissonCandidates unitTorusMarkedCentreLaw ((q i j).poissonRate (L i))) :=
    fun _ ↦ poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  infer_instance

instance screeningSupply_isProbabilityMeasure {n : I → ℕ} (L : I → ℝ)
    (q : ∀ i, Fin (n i) → ScreeningRadius) : IsProbabilityMeasure (screeningSupply L q) := by
  unfold screeningSupply
  infer_instance

theorem measurePreserving_screeningSupply_projection {n : I → ℕ} (L : I → ℝ)
    (q : ∀ i, Fin (n i) → ScreeningRadius) (P : Measure Ω) [SFinite P] (i : I) :
    MeasurePreserving (fun p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate) ↦ (p.1,p.2 i))
      (P.prod (screeningSupply L q)) (physicalScreeningProductLaw P (L i) (q i)) := by
  have h := measurePreserving_infinitePi_eval (fun i ↦
    Measure.pi fun j ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i j).poissonRate (L i))) i
  refine ⟨measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd),?_⟩
  change (P.prod (screeningSupply L q)).map (Prod.map id (fun f ↦ f i)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i), Measure.map_id,
    screeningSupply, h.map_eq]
  rfl

end FixedMass
