import PaperAlignment.SingleWaveWood

/-! Absolute exponential accuracy for a mixed entry. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveErrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}

open Waves
variable (x : WaveControl r i μ K A) {u v : UnitTorusL2}

local notation "p" => (s.data i)


def point (p₁ : Data) (u v : UnitTorusL2) (K : Ω → Fourier) (j : ℕ) (ω : Ω) :=
  read u v (damped p₁ (j-1) (K ω))

theorem point_eq (p₁ : Data) (u v : UnitTorusL2) (K : Ω → Fourier) :
    interpolate p₁ u v ∘ K = extendGrid p₁.n (point p₁ u v K) := by
  funext ω
  simp only [Function.comp_apply,interpolate,extendGrid,point,extrapolate,
    omega_formula (Nat.succ_pos _),Nat.succ_eq_add_one,Nat.add_sub_cancel,smul_eq_mul,read]

theorem integrable_point (q : Pair u v) (hm : Measurable K)
    (j : ℕ) (hj : j ∈ range s.n) :
    Integrable (point p u v K (j+1)) (μ : Measure Ω) :=
  (integrable_const (p).sampleBound).mono'
    (row_measurable u v ((damped_continuous p j hj).measurable.comp hm)).aestronglyMeasurable
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (crude (s := s) (i := i) q j hj (K ω)))

theorem coupled (q : Pair u v) (hm : Measurable K) :
    err (μ : Measure Ω) (extendGrid s.n (point p u v K))
      (extendGrid s.n (row ((p).P u) ((p).P v) x.original)) ≤
      weightSum s.n * ((p).sampleLip * r.tolerance i +
        (μ : Measure Ω).real x.bad * ((p).sampleBound + r.aux i)) := by
  have ht := q.smooth s i
  have hi := integrable_point (s := s) (i := i) (μ := μ) q hm
  have hr := x.integrable_original ht
  apply compare hi hr
  intro j hj
  refine Absolute.split (hi j hj) (hr j hj) x.bad_meas
    (mul_nonneg (by unfold Data.sampleLip; positivity) (r.tolerance_nonneg _))
    (fun ω hω => x.wood_good q j hj ω hω) ?_
  intro ω _
  refine (abs_sub _ _).trans (add_le_add (crude (s := s) (i := i) q j hj _) ?_)
  exact (read_le ht.1 ht.2.1 _).trans ((x.ends.left_aux j hj).line.bound 0 (Nat.zero_le _) ω)

theorem accuracy (q : Pair u v) (hm : Measurable K)
    (hp : Parameters p s.budget.n s.budget.H s.budget.b s.budget.β s.budget.ι (scale i)) :
    ((p).K⁻¹)^2 * err (μ : Measure Ω) (interpolate p u v ∘ K)
      (x.target ((p).P u) ((p).P v)) ≤
      (r.returnCoeff + 2*r.pairCoeff) * Real.exp (-r.margin*scale i) := by
  rw [point_eq]
  have ht := q.smooth s i
  have hi := integrable_grid (integrable_point (s := s) (i := i) (μ := μ) q hm)
  have hr := integrable_grid (x.integrable_original ht)
  have h := triangle hi hr (x.integrable_target ht) (x.coupled q hm) (le_refl _)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [mul_add,add_mul,mul_assoc (2:ℝ)]
  exact add_le_add (r.real_return hp x.estimates)
    ((x.corner ht).trans (mul_le_mul_of_nonneg_left (r.extrapolation hp x.estimates) (by norm_num)))

end Critical.Readout.WaveControl
