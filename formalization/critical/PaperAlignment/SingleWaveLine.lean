import PaperAlignment.SingleWaveEntries

/-! Absolute interpolation for two different unit-ball test vectors. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveLineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}

variable {p : Data} {V : Operator} {M : ℝ} {Z : ℕ → Ω → Operator} {u v : UnitTorusL2}

def row (u v : UnitTorusL2) (Z : ℕ → Ω → Operator) (j : ℕ) (ω : Ω) :=
  read u v (Z j ω)

theorem read_ext (u v : UnitTorusL2) (n : ℕ) (Z : ℕ → Operator) :
    read u v (extrapolate n Z) = extrapolate n (fun j => read u v (Z j)) := by
  simp only [read, extrapolate, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right_eq_smul,
    Complex.re_sum, Complex.smul_re]

theorem row_measurable (u v : UnitTorusL2) {F : Ω → Operator} (h : Measurable F) :
    Measurable (fun ω => read u v (F ω)) :=
  Complex.continuous_re.measurable.comp
    ((innerSL ℂ u).measurable.comp (h.apply_continuousLinearMap v))

theorem row_integrable (q : Pair u v) (h : DampedLine p V M Z)
    (hm : ∀ j ≤ p.n, Measurable (Z j)) {j : ℕ} (hj : j ≤ p.n) :
    Integrable (row u v Z j) (μ : Measure Ω) :=
  (integrable_const M).mono' (row_measurable u v (hm j hj)).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le
      ((read_le q.1 q.2.1 _).trans (h.bound j hj ω)))

theorem row_error (μ : ProbabilityMeasure Ω) (q : Pair u v) (h : DampedLine p V M Z)
    (hm : ∀ j ≤ p.n, Measurable (Z j)) :
    err (μ : Measure Ω) (extendGrid p.n (row u v Z)) (row u v Z 0) ≤
      interpolationCost p.n V M := by
  have hh : Integrable (extendGrid p.n (row u v Z)) (μ : Measure Ω) :=
    integrable_grid (fun _ hj => row_integrable q h hm (mem_range.mp hj))
  refine le_trans (integral_mono (hh.sub (row_integrable q h hm (Nat.zero_le _))).abs
    (integrable_const (interpolationCost p.n V M)) ?_) ?_
  · intro ω
    obtain ⟨T,ht,hs⟩ := h.inverses ω
    change |extrapolate p.n (fun j => read u v (Z j ω)) - read u v (Z 0 ω)| ≤ _
    rw [← read_ext, read_sub]
    exact (read_le q.1 q.2.1 _).trans (inverse_interpolation
      (Z := fun j => Z j ω) ht hs le_rfl (fun j hj => h.bound j hj ω))
  simp

theorem aux_meas {b : Sample Ω} {h : ℝ} {j : ℕ} (H : ControlLine p h M b.A j) :
    ∀ k ≤ p.n, Measurable (nodes p h b.A j k) := by
  intro k hk
  exact b.inverse_measurable (p.P * p.W j * p.P + (k:ℂ) • scalarStep h)
    (fun ω => (H.regular k hk ω).some.resolved_spec.1)

theorem final_meas {b : Sample Ω} {h : ℝ} (H : EndLine p h M b.A) :
    ∀ j ≤ p.n, Measurable (nodes p h b.A j 0) := by
  intro j hj
  exact b.inverse_measurable (p.P * p.W j * p.P + ((0:ℕ):ℂ) • scalarStep h)
    (fun ω => (H.regular j hj ω).some.resolved_spec.1)

end Critical.Readout.WaveControl
