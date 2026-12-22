import Critical.SamplingPhysical

/-!
# Simultaneous refresh of the sources in a masked layer

One pair of white-noise tapes generates a reference and every refreshed
source. The Bernoulli mask is independent of this entire array. We need
independence of each trigger from the reference and the mask, without
any independence assumption between the triggers.
-/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 80000

abbrev Sources (j k : ℕ) := Tape j × (Fin k → Tape j)
abbrev World (j k : ℕ) := Cells.Mask k × Sources j k

def baseline {j k : ℕ} (u : World j k) : Cells.Mask k × Tape j := (u.1,u.2.1)
def project {j k : ℕ} (t : Fin k) (u : World j k) : Experiment j k :=
  (u.1,u.2.2 t,u.2.1)

theorem measurable_baseline {j k : ℕ} : Measurable (baseline (j := j) (k := k)) :=
  measurable_fst.prodMk measurable_snd.fst

theorem measurable_project {j k : ℕ} (t : Fin k) : Measurable (project (j := j) t) :=
  measurable_fst.prodMk (((measurable_pi_apply t).comp measurable_snd.snd).prodMk measurable_snd.fst)

private theorem product_independent {A X Y : Type}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) [IsProbabilityMeasure μ] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g ν) : IndepFun (f ∘ Prod.snd)
      (fun z : A × X => (z.1,g z.2)) (μ.prod ν) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S U hS hU
  have hl := hS.preimage (hf.comp (measurable_snd : Measurable (Prod.snd : A × X → X)))
  have hr : MeasurableSet ((fun z : A × X => (z.1,g z.2)) ⁻¹' U) :=
    hU.preimage (measurable_fst.prodMk (hg.comp measurable_snd))
  have he : μ.prod ν ((f ∘ Prod.snd) ⁻¹' S) = ν (f ⁻¹' S) := by
    change μ.prod ν (Prod.snd ⁻¹' (f ⁻¹' S)) = _
    rw [← Measure.map_apply measurable_snd (hf hS),Measure.map_snd_prod,measure_univ,one_smul]
  rw [Measure.prod_apply (hl.inter hr),he,Measure.prod_apply hr,
    ← lintegral_const_mul' _ _ (measure_ne_top ν _)]
  apply lintegral_congr
  intro a
  exact h.measure_inter_preimage_eq_mul S (Prod.mk a ⁻¹' U) hS
    (hU.preimage measurable_prodMk_left)

private theorem mapped_independent {X A Y : Type}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure X} {p : X → A} {f : A → ℝ} {g : A → Y}
    (hp : Measurable p) (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (f ∘ p) (g ∘ p) μ) : IndepFun f g (μ.map p) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S U hS hU
  rw [Measure.map_apply hp ((hf hS).inter (hg hU)),Measure.map_apply hp (hf hS),
    Measure.map_apply hp (hg hU)]
  exact h.measure_inter_preimage_eq_mul S U hS hU

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)

def array (n : ℝ) (p : Twin Ω) : Sources j (r.tiles j).n :=
  (m.raw W φ i r j p.1,fun t => m.refresh W φ i r j t n p)

theorem measurable_array (n : ℝ) : Measurable (m.array W φ i r j n) :=
  ((m.raw_measurable W φ i r j).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun t => m.refresh_measurable W φ i r j t n)

def arrayLaw (n : ℝ) : Measure (Sources j (r.tiles j).n) :=
  (twin P).map (m.array W φ i r j n)

instance array_probability (n : ℝ) : IsProbabilityMeasure (m.arrayLaw W φ i r j n) :=
  isProbabilityMeasure_map (m.measurable_array W φ i r j n).aemeasurable

theorem probability_sfinite {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

theorem array_sfinite (n : ℝ) : SFinite (m.arrayLaw W φ i r j n) :=
  @probability_sfinite _ _ _ (m.array_probability W φ i r j n)

def world (n : ℝ) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    ProbabilityMeasure (World j (r.tiles j).n) :=
  ⟨(maskLaw (r.tiles j).n hp : Measure (Cells.Mask (r.tiles j).n)).prod
    (m.arrayLaw W φ i r j n),inferInstance⟩

def referenceWorld {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    ProbabilityMeasure (Cells.Mask (r.tiles j).n × Tape j) :=
  letI : IsProbabilityMeasure ((supply P).map (m.data W φ i r j)) :=
    isProbabilityMeasure_map (m.data_measurable W φ i r j).aemeasurable
  ⟨(maskLaw (r.tiles j).n hp : Measure (Cells.Mask (r.tiles j).n)).prod
    ((supply P).map (m.data W φ i r j)),inferInstance⟩

theorem baseline_law (n : ℝ) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    (m.world W φ i r j n hp).val.map baseline = (m.referenceWorld W φ i r j hp).val := by
  haveI := m.array_sfinite W φ i r j n
  refine (Sampling.right (maskLaw (r.tiles j).n hp : Measure (Cells.Mask (r.tiles j).n)) (m.arrayLaw W φ i r j n)
    measurable_fst).trans ?_
  have h : (m.arrayLaw W φ i r j n).map Prod.fst = (supply P).map (m.data W φ i r j) := by
    rw [arrayLaw,Measure.map_map measurable_fst (m.measurable_array W φ i r j n)]
    exact m.reference_law W φ i r j
  rw [h]
  rfl

theorem project_law (n : ℝ) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    (m.world W φ i r j n hp).val.map (project t) = m.pairLaw W φ i r j t n p₀ := by
  let f (z : Sources j (r.tiles j).n) := (z.2 t,z.1)
  have hf : Measurable f := ((measurable_pi_apply t).comp measurable_snd).prodMk measurable_fst
  haveI := m.array_sfinite W φ i r j n
  refine (Sampling.right (maskLaw (r.tiles j).n hp : Measure (Cells.Mask (r.tiles j).n))
    (m.arrayLaw W φ i r j n) hf).trans ?_
  have h : (m.arrayLaw W φ i r j n).map f = (twin P).map (m.pairData W φ i r j t n) := by
    rw [arrayLaw,Measure.map_map hf (m.measurable_array W φ i r j n)]
    rfl
  rw [h]
  haveI := isProbabilityMeasure_map
    ((m.measurable_pairData W φ i r j t n).aemeasurable (μ := twin P))
  haveI := probability_sfinite ((twin P).map (m.pairData W φ i r j t n))
  exact maskLaw_prod (r.tiles j).n hp ((twin P).map (m.pairData W φ i r j t n))

def trigger : Set (World j (r.tiles j).n) :=
  (fun z => z.2.2 t) ⁻¹' m.event i r B c d a hn j t

theorem trigger_measurable : MeasurableSet (m.trigger i r B c d a hn j t) :=
  (m.event_measurable i r B c d a hn j t).preimage
    ((measurable_pi_apply t).comp measurable_snd.snd)

theorem trigger_independent (hp : p₀ ∈ Set.Icc (0:ℝ) 1) (hn' : 1 ≤ n) (hj : j < r.k) :
    IndepFun ((m.trigger i r B c d a hn j t).indicator (fun _ => (1:ℝ))) baseline
      (m.world W φ i r j n hp).val := by
  let D := (fun z : Sources j (r.tiles j).n => z.2 t) ⁻¹' m.event i r B c d a hn j t
  have hD : MeasurableSet D := (m.event_measurable i r B c d a hn j t).preimage
    ((measurable_pi_apply t).comp measurable_snd)
  have h : IndepFun (D.indicator (fun _ => (1:ℝ))) Prod.fst (m.arrayLaw W φ i r j n) := by
    refine mapped_independent (m.measurable_array W φ i r j n)
      (measurable_const.indicator hD) measurable_fst ?_
    exact m.alarmSet_independent W φ i r B c d a hn j t hn' hj
  exact product_independent (maskLaw (r.tiles j).n hp : Measure (Cells.Mask (r.tiles j).n)) (measurable_const.indicator hD)
    measurable_fst h

theorem source_law (n : ℝ) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    (m.world W φ i r j n hp).val.map (fun z => z.2.2 t) =
      (supply P).map (m.data W φ i r j) := by
  let f := fun z : Sources j (r.tiles j).n => z.2 t
  have hf : Measurable f := (measurable_pi_apply t).comp measurable_snd
  haveI := m.array_sfinite W φ i r j n
  change ((maskLaw (r.tiles j).n hp : Measure (Cells.Mask (r.tiles j).n)).prod
    (m.arrayLaw W φ i r j n)).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map hf measurable_snd,Measure.map_snd_prod,measure_univ,one_smul,
    arrayLaw,Measure.map_map hf (m.measurable_array W φ i r j n)]
  exact m.refresh_law W φ i r j t n

theorem trigger_probability (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    (m.world W φ i r j n hp).val.real (m.trigger i r B c d a hn j t) =
      (supply P).real (m.active W φ i r B c d a hn j t) := by
  have he := m.event_measurable i r B c d a hn j t
  have hf : Measurable (fun z : World j (r.tiles j).n => z.2.2 t) :=
    (measurable_pi_apply t).comp measurable_snd.snd
  rw [trigger,Measure.real,← Measure.map_apply hf he,m.source_law W φ i r j t n hp,
    Measure.map_apply (m.data_measurable W φ i r j) he,m.active_eq]
  rfl

end Critical.Shield.Method
