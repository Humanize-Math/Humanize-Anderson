import PaperAlignment.SmallActivation
import Critical.AnnulusBallPieces

/-! Appendix T. Conditional tails imply a simultaneous bound for
polynomial unions with no independence required among the events. -/
noncomputable section
namespace Critical.SmallBall
open MeasureTheory ProbabilityTheory Filter Set
open Tangent.Even
set_option maxHeartbeats 420000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} [IsProbabilityMeasure μ] {D : MeasurableSpace α}
  {E : Set α} {n N H κ γ : ℝ}

theorem Tail.joint_bound (hd : D ≤ m₀) (hE : MeasurableSet[m₀] E)
    (h : Tail μ D E (Real.exp (-κ*n)) (Real.exp (-H*n))) : joint μ D E n κ H := by
  letI : MeasurableSpace α := m₀
  let δ := Real.exp (-κ*n)
  let f := E.indicator (fun _ => (1:ℝ))
  let g := μ[f|D]
  let T := {z | δ < g z}
  obtain ⟨ht,_⟩ := Shield.Alarm.OffBall.conditional (μ:=μ) (a:=δ) hd hE
  intro X hx
  let A := X \ T
  have hA : MeasurableSet[D] A := hx.diff ht
  have hA' := hd _ hA
  have hf : Integrable f μ := (integrable_const _).indicator hE
  have hX := (integrable_const (μ := μ) δ).indicator hA'
  have he : (∫ z, A.indicator g z ∂μ) ≤ ∫ z, A.indicator (fun _ => δ) z ∂μ := by
    refine integral_mono (integrable_condExp.indicator hA') hX ?_
    intro z
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      exact le_of_not_gt hz.2
    rw [indicator_of_not_mem hz,indicator_of_not_mem hz]
  unfold g at he
  rw [integral_indicator_const _ hA',smul_eq_mul,mul_comm _ δ,integral_indicator hA',
    setIntegral_condExp hd hf hA,← integral_indicator hA'] at he
  have hh : A.indicator f = (A ∩ E).indicator (fun _ => (1:ℝ)) := Set.indicator_indicator _ _ _
  rw [hh,integral_indicator_const _ (hA'.inter hE),smul_eq_mul,mul_one] at he
  have hu : E ∩ X ⊆ (A ∩ E) ∪ T := by
    rintro z ⟨hz,hx⟩
    by_cases ht : z ∈ T
    · exact .inr ht
    · exact .inl ⟨⟨hx,ht⟩,hz⟩
  exact (measureReal_mono hu).trans ((measureReal_union_le _ _).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (show A ⊆ X from fun _ hz => hz.1)) (Real.exp_pos _).le)) h))

theorem indicator_union {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {p : ℕ}
    {F : Z → V} {ι : Type*} (I : Finset ι) (S : ι → Set Z)
    (hp : p ≠ 0) (hm : AEStronglyMeasurable F μ) (hS : ∀ i ∈ I, MeasurableSet (S i))
    (h : ∀ i ∈ I, Bound μ p ((S i).indicator F) H) :
    Bound μ p ((⋃ i ∈ I, S i).indicator F) (I.card*H) := by
  classical
  have hm' := hm.indicator (I.measurableSet_biUnion hS)
  have he := Bound.uniform_sum (T := fun i z => ‖(S i).indicator F z‖) hp I
    (fun i hi => (h i hi).norm)
  refine he.major hm' (.of_forall fun z => ?_)
  by_cases hz : z ∈ ⋃ i ∈ I, S i
  · rw [indicator_of_mem hz]
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    refine le_trans ?_ (le_trans (Finset.single_le_sum (f:=fun i => ‖(S i).indicator F z‖)
      (fun _ _ => norm_nonneg _) hi) (le_abs_self _))
    dsimp only
    rw [indicator_of_mem hz]
  rw [indicator_of_not_mem hz,norm_zero]
  exact norm_nonneg _

end Critical.SmallBall
