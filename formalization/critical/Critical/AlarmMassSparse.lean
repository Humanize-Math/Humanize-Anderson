import Critical.AlarmMassPacking
import Critical.AlarmMassCov

/-! A local insertion can contribute only if a nearby mask is active.
The neighboring group has bounded cardinality, without any dependence
on the total number of cells or the cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Set
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {w D B P : ℝ} (b : Cover w)

def neighborhood (b : Cover w) (i : Fin b.n) (D : ℝ) :=
  Finset.univ.filter (fun j => dist (b.center i) (b.center j) < D*w)

theorem nearby (i : Fin b.n) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D) :
    ((neighborhood b i D).card:ℝ) ≤ (2*D+1)^4 := by
  classical
  have hh := b.overlap hw hu hd (b.center i)
  simpa only [Set.indicator,Metric.mem_ball,Finset.sum_boole,neighborhood] using hh

theorem rare_charge (i : Fin b.n) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D)
    (hP : 0 ≤ P) (A : Fin b.n → Set Z) (hm : ∀ j, MeasurableSet (A j))
    (ha : ∀ j, μ.real (A j) ≤ P) (F : Z → ℝ) (hf : Measurable F)
    (hb : ∀ z, |F z| ≤ B)
    (hn : ∀ z, (∀ j ∈ neighborhood b i D, z ∉ A j) → F z = 0) :
    (∫ z, (F z)^2 ∂μ) ≤ B^2*(2*D+1)^4*P := by
  let s := neighborhood b i D
  let G (j) := (A j).indicator (fun _ => B^2)
  have hg (j) : Integrable (G j) μ := (integrable_const _).indicator (hm j)
  have he (j) : (∫ z, G j z ∂μ) ≤ B^2*P := by
    unfold G
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (ha j) (sq_nonneg _)
  have hi : MemLp F 2 μ := MemLp.of_bound hf.aestronglyMeasurable B
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hh : (∫ z, (F z)^2 ∂μ) ≤ ∫ z, (∑ j ∈ s, G j z) ∂μ := by
    refine integral_mono hi.integrable_sq (integrable_finset_sum s (fun j _ => hg j)) ?_
    intro z
    have h₀ (j) (_ : j ∈ s) : 0 ≤ G j z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases hz : ∀ j ∈ s, z ∉ A j
    · change (F z)^2 ≤ _
      rw [hn z hz,zero_pow (by decide : 2 ≠ 0)]
      exact Finset.sum_nonneg h₀
    push_neg at hz
    obtain ⟨j,hj,hz⟩ := hz
    refine le_trans ?_ (Finset.single_le_sum h₀ hj)
    change (F z)^2 ≤ (A j).indicator (fun _ => B^2) z
    rw [indicator_of_mem hz,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  rw [integral_finset_sum s (fun j _ => hg j)] at hh
  refine hh.trans ((Finset.sum_le_sum (s := s) fun j _ => he j).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (nearby b i hw hu hd)
    (mul_nonneg (sq_nonneg _) hP)).trans_eq (by ring)

end Critical.Shield.Alarm.Mass
