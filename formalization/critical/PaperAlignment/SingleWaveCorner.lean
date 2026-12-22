import PaperAlignment.SingleWaveLine

/-! Transfer from strictly positive damping nodes to the undamped corner. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveCornerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}

variable (x : WaveControl r i μ K A) {u v : UnitTorusL2}

local notation "p" => (s.data i)
local notation "L" => (nodes (s.data i) (s.scalar i) x.left.A)
local notation "R" => (nodes (s.data i) (s.scalar i) x.right.A)

def target (u v : UnitTorusL2) (ω : Ω) := read u v (R 0 0 ω)

private theorem row_aux {d : Data} {V : Operator} {M t : ℝ} {a b : ℕ → Ω → Operator}
    (h : Pair u v) (l : DampedLine d V M a) (z : DampedLine d V M b)
    (ml : ∀ j ≤ d.n, Measurable (a j)) (mr : ∀ j ≤ d.n, Measurable (b j))
    (he : ∀ k ∈ range d.n, err (μ : Measure Ω) (row u v a (k+1)) (row u v b (k+1)) ≤ t) :
    err (μ : Measure Ω) (row u v a 0) (row u v b 0) ≤
      interpolationCost d.n V M + weightSum d.n * t + interpolationCost d.n V M := by
  have hl (k) (hk : k ∈ range d.n) : Integrable (row u v a (k+1))
      (μ : Measure Ω) := row_integrable h l ml (mem_range.mp hk)
  have hr (k) (hk : k ∈ range d.n) : Integrable (row u v b (k+1))
      (μ : Measure Ω) := row_integrable h z mr (mem_range.mp hk)
  have hi := row_integrable (μ := μ) h l ml (Nat.zero_le _)
  have hj := row_integrable (μ := μ) h z mr (Nat.zero_le _)
  exact triangle hi (integrable_grid hr) hj
    (triangle hi (integrable_grid hl) (integrable_grid hr)
      ((err_symm _ _ _).trans_le (row_error μ h l ml)) (compare hl hr he))
    (row_error μ h z mr)

theorem row_transfer (h : Pair u v) (j : ℕ) (hj : j ∈ range (p).n) :
    err (μ : Measure Ω) (row u v x.original (j+1))
      (row u v (R (j+1)) 0) ≤ interpolationCost (p).n (scalarStep (s.scalar i)) (r.aux i) +
        weightSum (p).n * (2*r.liftCost i) +
        interpolationCost (p).n (scalarStep (s.scalar i)) (r.aux i) := by
  have l := x.ends.left_aux j hj
  have t := x.ends.right_aux j hj
  refine row_aux h l.line t.line (aux_meas l) (aux_meas t) ?_
  intro k hk
  unfold err row
  simp_rw [read_sub]
  exact x.bilinear h j hj k hk

theorem integrable_original (h : Pair u v) (j : ℕ) (hj : j ∈ range (p).n) :
    Integrable (row u v x.original (j+1)) (μ : Measure Ω) :=
  row_integrable h (x.ends.left_aux j hj).line (aux_meas (x.ends.left_aux j hj)) (Nat.zero_le _)

theorem integrable_target (h : Pair u v) : Integrable (x.target u v) (μ : Measure Ω) :=
  row_integrable h x.ends.final.line (final_meas x.ends.final) (Nat.zero_le _)

theorem corner (h : Pair u v) :
    ((p).K⁻¹)^2 * err (μ : Measure Ω) (extendGrid (p).n (row u v x.original))
      (x.target u v) ≤ 2*x.pair.error := by
  let Z (j) := R j 0
  have hl := x.integrable_original h
  have hr (j) (hj : j ∈ range (p).n) : Integrable (row u v Z (j+1)) (μ : Measure Ω) :=
    row_integrable h x.ends.final.line (final_meas x.ends.final) (mem_range.mp hj)
  have hh := x.row_transfer h
  have he := triangle (integrable_grid hl) (integrable_grid hr)
    (x.integrable_target h) (compare hl hr hh) (row_error μ h x.ends.final.line (final_meas x.ends.final))
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  let a := interpolationCost (p).n (scalarStep (s.scalar i)) (r.aux i)
  let b := interpolationCost (p).n (localStep p) (r.final i)
  let w := weightSum (p).n
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha : 0 ≤ a := by have := x.estimates.aux.1; change 0 ≤ r.aux i at this; unfold a interpolationCost; positivity
  have hb : 0 ≤ b := by have := x.estimates.final.1; change 0 ≤ r.final i at this; unfold b interpolationCost; positivity
  change ((p).K⁻¹)^2*(w*(a+w*(2*r.liftCost i)+a)+b) ≤
    2*(((p).K⁻¹)^2*(w*(a+w*r.liftCost i+a)+b))
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_nonneg hw ha,hb]

end Critical.Readout.WaveControl
