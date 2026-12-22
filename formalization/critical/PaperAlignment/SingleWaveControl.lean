import PaperAlignment.SingleWavePlan
import PaperAlignment.SingleInterpolation
import Critical.RecordedReadout

/-! Part II, §19. A common coupling for all real quadratic probes. -/
noncomputable section
namespace Critical.Readout
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes
open scoped FixedMass InnerProductSpace
local instance singleWaveControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}

structure WaveControl (r : Rates s.budget) (i : ℕ) (μ : ProbabilityMeasure Ω)
    (K : Ω → Fourier) (A : Ω → Hamiltonian) where
  left : Sample Ω
  right : Sample Ω
  identify : right.A = A
  real₁ : ∀ ω, Collar.Node.Reflects (left.A ω)
  real₂ : ∀ ω, Collar.Node.Reflects (right.A ω)
  ends : TensorEndpoints r i left right
  positive : ∀ (f : RealVector), ∀ j ∈ range s.n, ∀ k ∈ range s.n,
    err (μ : Measure Ω) (waveObs f s i left.A (j+1) (k+1))
      (waveObs f s i right.A (j+1) (k+1)) ≤ r.liftCost i
  bad : Set Ω
  bad_meas : MeasurableSet bad
  rare : (μ : Measure Ω).real bad ≤ r.B*Real.exp ((-r.t/2)*scale i)
  good : ∀ ω ∉ bad, ∃ U V : Operator, K ω = kernel16 U ∧
    U.adjoint = U ∧ V.adjoint = V ∧ IsDomainInverse (left.A ω) V ∧ ‖U-V‖ ≤ r.tolerance i

namespace WaveControl
variable (x : WaveControl r i μ K A)

def original (j : ℕ) := nodes (s.data i) (s.scalar i) x.left.A j 0

def pair : DampedPair (s.data i) μ x.original (reading s i μ x.right.A) where
  ρ := μ
  left := nodes (s.data i) (s.scalar i) x.left.A
  right := nodes (s.data i) (s.scalar i) x.right.A
  left_zero _ := rfl
  right_zero := rfl
  h := s.scalar i
  hpos := s.scalar_pos i
  auxBound := r.aux i
  finalBound := r.final i
  left_aux j hj := (x.ends.left_aux j hj).line
  right_aux j hj := (x.ends.right_aux j hj).line
  final := x.ends.final.line
  τ := r.liftCost i
  compare j hj k hk := by
    let f : RealVector := ⟨(s.data i).e,(s.data i).unit,by
      change unitTorusL2Conjugation zeroMode = zeroMode
      rw [zeroMode,unitTorusL2Conjugation_mode,neg_zero]⟩
    have hl := x.ends.left_aux j hj
    have hr := x.ends.right_aux j hj
    have hi (b : Sample Ω) (h : ControlLine (s.data i) (s.scalar i) (r.aux i) b.A (j+1)) :
        Integrable (waveObs f s i b.A (j+1) (k+1)) (μ : Measure Ω) :=
      integrable_line h.line (mem_range.mp hk)
    have ht := x.positive f j hj k hk
    have hb := abs_integral_le_integral_abs (μ := (μ : Measure Ω))
      (f := fun ω => waveObs f s i x.left.A (j+1) (k+1) ω -
        waveObs f s i x.right.A (j+1) (k+1) ω)
    rw [integral_sub (hi x.left hl) (hi x.right hr)] at hb
    exact hb.trans ht

theorem estimates : r.At i x.pair x.bad (r.tolerance i) (r.aux i) :=
  r.estimates i x.pair rfl rfl rfl rfl x.rare

end WaveControl
end Critical.Readout
