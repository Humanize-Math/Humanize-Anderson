import Critical.UnitLevel

/-! The reference measure of a partial insertion. It includes the
physical randomness and the independent choices of all cells, also at
Bernoulli parameters zero and one. -/
noncomputable section
namespace Critical.Seed
open MeasureTheory Filter
set_option maxHeartbeats 370000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ} {t : ℝ} (μ : Measure Z)

def mix (n : ℕ) (t : ℝ) : Measure (Cells.Mask n × Z) :=
  ∑ x : Cells.Mask n, ENNReal.ofReal (Cells.weight x t) • μ.map (Prod.mk x)

theorem mix_probability [IsProbabilityMeasure μ] (n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (mix μ n t) := by
  constructor
  rw [mix,Measure.finset_sum_apply]
  have hm (x : Cells.Mask n) : Measurable (Prod.mk x : Z → Cells.Mask n × Z) :=
    measurable_const.prodMk measurable_id
  simp only [Measure.smul_apply,Measure.map_apply (hm _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => Cells.weight_nonneg x ht),
    Cells.total,ENNReal.ofReal_one]

theorem joint {f : Cells.Mask n → Z → ℝ} (hf : ∀ x, Measurable (f x)) :
    Measurable (Function.uncurry f) := by
  intro s hs
  have he : Function.uncurry f ⁻¹' s =
      ⋃ x : Cells.Mask n, {x} ×ˢ (f x ⁻¹' s) := by
    ext z
    simp [Function.uncurry]
  rw [he]
  exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod (hf x hs)

variable {μ}

theorem mixed {f : Cells.Mask n → Z → ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ x, Measurable (f x)) (hi : ∀ x, Integrable (f x) μ) :
    Integrable (Function.uncurry f) (mix μ n t) ∧
    (∫ z, Function.uncurry f z ∂mix μ n t) = Cells.mean (fun x => ∫ ω, f x ω ∂μ) t := by
  have hp (x : Cells.Mask n) : Measurable (Prod.mk x : Z → Cells.Mask n × Z) :=
    measurable_const.prodMk measurable_id
  have h (x : Cells.Mask n) (_ : x ∈ Finset.univ) : Integrable (Function.uncurry f)
      (ENNReal.ofReal (Cells.weight x t) • μ.map (Prod.mk x)) := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact (integrable_map_measure (joint hm).aestronglyMeasurable
      (hp x).aemeasurable).mpr (hi x)
  refine ⟨integrable_finset_sum_measure.mpr h,?_⟩
  rw [mix,integral_finset_sum_measure h,Cells.mean]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (Cells.weight_nonneg x ht),
    integral_map (hp x).aemeasurable (joint hm).aestronglyMeasurable]
  rfl

variable (l : UnitLevel μ n) (N : ℝ)

theorem measurable_Y (x : Cells.Mask n) : Measurable (l.Y N x) := by
  let f (j : ℕ) (ω : Z) := LowProject.weight N (l.v x ω) j * (1+(l.e x ω j)^2)⁻¹
  have hf (j : ℕ) : Measurable (f j) :=
    (LowProject.weight_measurable N j (l.modes x j)).mul
      (measurable_const.add ((l.eigen x j).pow_const (2:ℕ))).inv
  have hs (ω : Z) : Summable (fun j => f j ω) :=
    (LowProject.summable_weight N (l.v x ω)).of_nonneg_of_le
      (fun j => mul_nonneg (LowProject.weight_range N _ _).1 (by positivity))
      (fun j => mul_le_of_le_one_right (LowProject.weight_range N _ _).1
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))
  exact measurable_of_tendsto_metrizable' (f := fun J : Finset ℕ => fun ω => ∑ j ∈ J, f j ω)
    atTop (fun J => Finset.measurable_sum J (fun j _ => hf j))
    (tendsto_pi_nhds.mpr fun ω => (hs ω).hasSum)

def Ztrace (z : Cells.Mask n × Z) := 1 + l.Y N z.1 z.2

theorem trace_mix [IsProbabilityMeasure μ] (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Integrable (Ztrace l N) (mix μ n t) ∧
    (∫ z, Ztrace l N z ∂mix μ n t) = Cells.mean (traceMean μ (l.Y N)) t := by
  have h := mixed (μ := μ) (f := fun x ω => 1+l.Y N x ω) ht
    (fun x => measurable_const.add (measurable_Y l N x))
    (fun x => (integrable_const _).add (l.integrable N x))
  refine ⟨h.1,h.2.trans ?_⟩
  congr 1
  funext x
  rw [integral_add (integrable_const _) (l.integrable N x),traceMean]
  simp

end Critical.Seed
