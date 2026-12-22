import Critical.JointOffExclude

/-! The earlier data restricted to a closed ball generate a
sigma-algebra. Every measurable event for this algebra has a
representative in terms of the data on this ball. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

theorem conditional {Z : Type} [m₀ : MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {a : ℝ} {D : MeasurableSpace Z} (hd : D ≤ m₀)
    {E : Set Z} (hE : MeasurableSet[m₀] E) :
    let A := {z | a < (μ[E.indicator (fun _ => (1:ℝ))|D]) z}
    MeasurableSet[D] A ∧ a*μ.real A ≤ μ.real (A ∩ E) := by
  letI : MeasurableSpace Z := m₀
  let f := E.indicator (fun _ => (1:ℝ))
  let g := μ[f|D]
  intro A
  have hA : MeasurableSet[D] A := measurableSet_lt measurable_const
    stronglyMeasurable_condExp.measurable
  have hA' := hd _ hA
  have hf : Integrable f μ := (integrable_const _).indicator hE
  have hX := (integrable_const (μ := μ) a).indicator hA'
  have he : (∫ z, A.indicator (fun _ => a) z ∂μ) ≤ ∫ z, A.indicator g z ∂μ := by
    refine integral_mono hX (integrable_condExp.indicator hA') ?_
    intro z
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact le_of_lt hz
    rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz]
  unfold g at he
  rw [integral_indicator_const _ hA',smul_eq_mul,mul_comm,integral_indicator hA',
    setIntegral_condExp hd hf hA,← integral_indicator hA'] at he
  have hh : A.indicator f = (A ∩ E).indicator (fun _ => (1:ℝ)) := Set.indicator_indicator _ _ _
  rw [hh,integral_indicator_const _ (hA'.inter hE),smul_eq_mul,mul_one] at he
  exact ⟨hA,he⟩

variable {β N L B : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  (i : Cutoff) (b : Mesh q.setup N (micro L B i)) (l : ℕ) (x : UnitTorus) (R : ℝ)

def regional : MeasurableSpace (Space Ω) where
  MeasurableSet' := m.localized W φ i b l (testing R x)
  measurableSet_empty := ⟨∅,MeasurableSet.empty,rfl,fun _ _ _ hu => hu.elim⟩
  measurableSet_compl := by
    rintro E ⟨S,hs,rfl,he⟩
    exact ⟨Sᶜ,hs.compl,rfl,fun u v huv hu hv =>
      hu (he v u (fun k z hz => (huv k z hz).symm) hv)⟩
  measurableSet_iUnion := by
    intro E hE
    choose S hs he hl using hE
    refine ⟨⋃ n, S n,MeasurableSet.iUnion hs,?_,?_⟩
    · simp only [Set.preimage_iUnion,he]
    intro u v huv hu
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨n,hl n u v huv hn⟩

theorem regional_le : regional W φ m i b l x R ≤ (inferInstance : MeasurableSpace (Space Ω)) := by
  rintro E ⟨S,hs,rfl,_⟩
  exact hs.preimage (m.data_measurable W φ i b l)

theorem regional_sees : m.sees W φ i b (regional W φ m i b l x R) l x R := by
  intro S hs he
  refine ⟨S,hs,rfl,?_⟩
  intro u v huv hu
  refine he u v ?_ hu
  funext k
  exact ContinuousMap.ext fun z => huv _ z.val z.property

end Critical.Shield.Alarm.OffBall
