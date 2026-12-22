import Critical.JointCrowdCost
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The small-ball test used for a single later alarm. The sigma
algebra may contain all source variables on the ball, rather than
only the finitely many smoothed input fields used by the algorithm. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

theorem Cloud.conditional {Z : Type} [m₀ : MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {a e : ℝ} {D : MeasurableSpace Z} (hd : D ≤ m₀)
    {A E : Set Z} (hA : MeasurableSet[D] A) (hE : MeasurableSet[m₀] E) (ha : 0 ≤ a)
    (h : μ.real {z | a < (μ[E.indicator (fun _ => (1:ℝ))|D]) z} ≤ e) :
    μ.real (E ∩ A) ≤ a*μ.real A + e := by
  letI : MeasurableSpace Z := m₀
  let f := E.indicator (fun _ => (1:ℝ))
  let g := μ[f|D]
  let S := {z | a < g z}
  have hm : MeasurableSet S := measurableSet_lt measurable_const
    (stronglyMeasurable_condExp.mono hd).measurable
  have hf : Integrable f μ := (integrable_const _).indicator hE
  have h₀ : f ≤ᵐ[μ] (fun _ => (1:ℝ)) :=
    .of_forall fun z => by by_cases hz : z ∈ E <;> simp [f,hz]
  have h₁ := condExp_mono (m := D) hf (integrable_const _) h₀
  rw [condExp_const hd] at h₁
  have hA' := hd _ hA
  have hX := (integrable_const (μ := μ) a).indicator hA'
  have hY := (integrable_const (μ := μ) (1:ℝ)).indicator hm
  have he : (∫ z, A.indicator g z ∂μ) ≤
      ∫ z, A.indicator (fun _ => a) z + S.indicator (fun _ => (1:ℝ)) z ∂μ := by
    refine integral_mono_ae (integrable_condExp.indicator hA') (hX.add hY) ?_
    filter_upwards [h₁] with z hz
    change A.indicator g z ≤ _ + S.indicator (fun _ => (1:ℝ)) z
    by_cases hzA : z ∈ A
    · rw [Set.indicator_of_mem hzA,Set.indicator_of_mem hzA]
      by_cases hzS : z ∈ S
      · rw [Set.indicator_of_mem hzS]
        exact hz.trans (le_add_of_nonneg_left ha)
      rw [Set.indicator_of_not_mem hzS,add_zero]
      exact le_of_not_gt hzS
    rw [Set.indicator_of_not_mem hzA,Set.indicator_of_not_mem hzA,zero_add]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold g at he
  rw [integral_indicator hA',setIntegral_condExp hd hf hA,← integral_indicator hA',
    integral_add hX hY,integral_indicator_const _ hA',integral_indicator_const _ hm,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ a] at he
  have hh : A.indicator f = (E ∩ A).indicator (fun _ => (1:ℝ)) := by
    unfold f
    rw [Set.indicator_indicator,Set.inter_comm]
  rw [hh,integral_indicator_const _ (hE.inter hA'),smul_eq_mul,mul_one] at he
  exact he.trans (add_le_add le_rfl h)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def sees (u : MeasurableSpace (Space Ω)) (l : ℕ) (x : UnitTorus) (R : ℝ) :=
  ∀ A : Set (Tape l), MeasurableSet A →
    (∀ v v' : Tape l, parts (testing R x) v = parts (testing R x) v' → v ∈ A → v' ∈ A) →
    MeasurableSet[u] (m.data W φ i b l ⁻¹' A)

def SmallInput (c κ γ H : ℝ) : Prop :=
  let μ := supply P
  let u : MeasurableSpace (Space Ω) := inferInstance
  ∀ j < b.k, ∀ p : Fin (b.tiles j).n, ∀ l < j, ∀ (x : UnitTorus) (R : ℝ), 0 < R →
    R + m.padding φ i b l ≤ κ*Real.sqrt (b.t (j+1)) →
    ∃ D : MeasurableSpace (Space Ω), D ≤ u ∧ m.sees W φ i b D l x R ∧
      ∀ E : Set (Space Ω), MeasurableSet[u] E →
        E ⊆ m.loose W φ i b B c (matrixKinetic G hG) (matrixHeat G hG) hn j
          ((b.tiles j).center p) →
        μ.real {z | Real.exp (-γ*i.length) < (μ[E.indicator (fun _ => (1:ℝ))|D]) z} ≤
          Real.exp (-H*i.length)

end Critical.Shield.Method





