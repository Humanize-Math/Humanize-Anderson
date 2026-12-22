import Critical.LoopTraceMode
import Critical.LoopFluxSeries

/-! All ten probe sums are absolutely convergent. Summing the
four diagonals first preserves the cancellation in the trace. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}
variable (m : UnitTorusMollifier) {C N δ : ℝ}

theorem weighted {w f : I → ℝ} (hw : Summable w) (hp : ∀ k, 0 ≤ w k)
    (hu : (∑' k, w k) ≤ C) (h : ∀ k, |f k| ≤ M) :
    Summable (fun k => f k*w k) ∧ |∑' k, f k*w k| ≤ M*C := by
  have hn (k : I) : ‖f k*w k‖ ≤ M*w k := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp k)]
    exact mul_le_mul_of_nonneg_right (h k) (hp k)
  have he := hw.mul_left M
  have hs : Summable (fun k => f k*w k) := Summable.of_norm_bounded _ he hn
  refine ⟨hs,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hn he).trans
    (by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hu ((abs_nonneg _).trans (h 0))))

def read (ε τ : ℝ) (Q : KineticMatrix) (d : I) :=
  ∑' k, green Q τ k d * covariance m ε k

theorem read_bound (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance m ε)) (hc : (∑' k, covariance m ε k) ≤ C)
    (hd : squareSum (periodicFrequency 1 d) ≤ 128) :
    Summable (fun k => green Q τ k d*covariance m ε k) ∧
    |read m ε τ Q d| ≤ 1024*τ^2*C :=
  weighted hf (covariance_nn m ε) hc (fun k => green_bound ht hQ k hd)

theorem read_trace (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance m ε)) :
    HasSum (fun k => traceGreen Q τ k * covariance m ε k)
      (∑ i : Fin 4, read m ε τ Q (axis i)) := by
  have hh (i : Fin 4) : HasSum (fun k => green Q τ k (axis i)*covariance m ε k)
      (read m ε τ Q (axis i)) :=
    (read_bound m ht hQ hf le_rfl (d := axis i)
      (by rw [freq_sq];linarith only [unit_range.2])).1.hasSum
  refine (hasSum_sum (s := Finset.univ) (fun i _ => hh i)).congr_fun fun k => ?_
  rw [traceGreen,Finset.sum_mul]

end Critical.TwoLoop.Return.Difference
