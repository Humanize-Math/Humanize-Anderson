import PaperAlignment.BoundedTests

noncomputable section
namespace Critical.Paper.BL
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
set_option maxHeartbeats 440000

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

variable (μ ν : ProbabilityMeasure Z)

theorem Test.integrable {f : Z → ℝ} (h : Test f) (ρ : Measure Z) [IsProbabilityMeasure ρ] :
    Integrable f ρ := by
  refine (integrable_const (1 : ℝ)).mono' h.cont.aestronglyMeasurable (.of_forall ?_)
  exact fun x => by rw [Real.norm_eq_abs]; exact h.1 x

theorem ramp_test {δ : ℝ} (hu : δ ≤ 1) (s : Set Z) :
    Test (fun x => max (δ - infDist x s) 0) := by
  have hh (x y : Z) : max (δ-infDist x s) 0 - max (δ-infDist y s) 0 ≤ dist x y := by
    have h := (lipschitz_infDist_pt s).dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
    rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg dist_nonneg (le_max_right _ _))
    linarith only [(abs_le.mp h).1, le_max_left (δ-infDist y s) 0]
  constructor
  · intro x
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ infDist_nonneg).trans hu) zero_le_one
  intro x y
  exact abs_le.mpr ⟨by linarith only [hh y x,dist_comm x y],hh x y⟩

theorem ramp_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    {s : Set Z} (hs : MeasurableSet s) (hne : s.Nonempty) :
    (μ : Measure Z).real s * δ ≤
      (ν : Measure Z).real (thickening δ s) * δ + ld μ ν := by
  let f : Z → ℝ := fun x => max (δ - infDist x s) 0
  have hf : Test f := ramp_test hu s
  have h₀ : (μ : Measure Z).real s * δ ≤ ∫ x, f x ∂(μ : Measure Z) := by
    have hm := integral_mono ((integrable_const δ).indicator hs)
      (hf.integrable (μ : Measure Z)) (fun x => by
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx,f,infDist_zero_of_mem hx,sub_zero]
          exact le_max_left _ _
        rw [Set.indicator_of_not_mem hx]
        exact le_max_right _ _)
    simpa only [integral_indicator_const _ hs,smul_eq_mul] using hm
  have h₁ : (∫ x, f x ∂(ν : Measure Z)) ≤ (ν : Measure Z).real (thickening δ s) * δ := by
    have ht : MeasurableSet (thickening δ s) := isOpen_thickening.measurableSet
    have hm := integral_mono (hf.integrable (ν : Measure Z))
      ((integrable_const δ).indicator ht) (fun x => by
        by_cases hx : x ∈ thickening δ s
        · rw [Set.indicator_of_mem hx]
          exact max_le (sub_le_self _ infDist_nonneg) hd.le
        rw [Set.indicator_of_not_mem hx]
        exact max_le (sub_nonpos.mpr (not_lt.mp (mt (mem_thickening_iff_infDist_lt hne).mpr hx))) le_rfl)
    simpa only [integral_indicator_const _ ht,smul_eq_mul] using hm
  linarith only [h₀,h₁,(abs_le.mp (test_le μ ν hf)).2]

theorem lp_le_sqrt :
    levyProkhorovDist (μ : Measure Z) (ν : Measure Z) ≤ Real.sqrt (ld μ ν) := by
  apply levyProkhorovDist_le_of_forall_le _ _ (Real.sqrt_nonneg _)
  intro δ s hδ hs
  have hd := (Real.sqrt_nonneg _).trans_lt hδ
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd.le]
  change (μ : Measure Z).real s ≤ (ν : Measure Z).real (thickening δ s) + δ
  rcases le_total 1 δ with hu|hu
  · exact (measureReal_le_one.trans hu).trans
      (le_add_of_nonneg_left measureReal_nonneg)
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simp only [measureReal_empty]
    exact add_nonneg measureReal_nonneg hd.le
  have ht := ramp_bound μ ν hd hu hs hne
  have hh := pow_lt_pow_left₀ hδ (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (nonneg μ ν)] at hh
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul]
  linarith only [ht,hh]

end Critical.Paper.BL
