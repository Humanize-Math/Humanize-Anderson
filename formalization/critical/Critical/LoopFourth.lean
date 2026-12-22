import Critical.LoopPairs
import Critical.LoopLow

/-! Exact infinite-mode Wick identity for the quadratic and cubic
terms on the original white-noise space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ : ℝ}
local notation "I" => Grid 4

theorem fourth_sum (h : Summable (TwoLoop.Return.first φ i.ε τ Q))
    (hz : HasSum (lattice φ i.ε τ Q) (sumZ φ i.ε τ Q)) :
    HasSum (fourthTerm φ W i Q τ) (sumZ φ i.ε τ Q +
      4*greenAt Q τ 0*(∑' j, TwoLoop.Return.first φ i.ε τ Q j)) := by
  have hc : Summable (crossTerm φ i Q τ) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ?_ hz.summable
    intro k
    unfold crossTerm greenAt lattice
    dsimp only
    exact mul_le_mul_of_nonneg_right
      (by linarith only [sq_nonneg (covariance φ i.ε k),covariance_nn φ i.ε k]) (sq_nonneg _)
  have he : HasSum (outerTerm φ i Q τ)
      (2*greenAt Q τ 0*(∑' j, TwoLoop.Return.first φ i.ε τ Q j)) := h.hasSum.mul_left _
  rw [show ∀ x y : ℝ, 4*x*y = 2*(2*x*y) by intros;ring]
  exact (combined_sum hz hc he).congr_fun fun p => fourth_decomposition φ W i p.1 Q τ p.2

theorem cubic_identity (p : TwoLoop.Endpoint) (c : ℝ)
    (hi : i.ε = Real.exp (-p.L)) (hτ : τ = p.microscopicSquare)
    (h : Summable (TwoLoop.Return.first φ i.ε τ Q))
    (hz : HasSum (lattice φ i.ε τ Q) (sumZ φ i.ε τ Q)) :
    p.q + p.q^2*(∑' a, fourthTerm φ W i Q τ a) - 4*p.q*greenAt Q τ 0*(c-1) =
      p.q + p.q^2*contraction φ p Q +
        4*p.q*(1-Real.exp (-p.microscopicSquare))*lower_scalar φ p Q c := by
  rw [(fourth_sum φ W i h hz).tsum_eq,green_zero,hi,hτ]
  unfold contraction lower_scalar TwoLoop.Return.first
  ring

end Critical.Trajectory.FirstContact.Outer
