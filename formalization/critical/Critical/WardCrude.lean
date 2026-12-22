import Critical.WardEquation

/-! A direct positive majorant for the fourth-order polynomial.
No ordering of the retained cutoffs is required. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward

theorem symbol_limits (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (k : I) :
    0 < greenAt Q τ k ∧ greenAt Q τ k ≤ τ :=
  ⟨cutoffGreenSymbol_pos ht ((matrixHeat Q hQ).pos k),
    cutoffGreenSymbol_le_time ((matrixHeat Q hQ).pos k)⟩

theorem fourth_positive (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (p : I × I) :
    0 ≤ fourthTerm φ W i Q τ p := by
  rw [fourthTerm,two_contractions,three_contractions]
  have h₁ := (symbol_limits ht hQ p.1).1
  have h₂ := (symbol_limits ht hQ p.2).1
  have hc := covariance_nn φ i.ε p.1
  have hd := covariance_nn φ i.ε p.2
  have hh (P : Prop) [Decidable P] (x : ℝ) (hx : 0 ≤ x) : 0 ≤ if P then x else 0 := by
    split
    exacts [hx,le_rfl]
  exact mul_nonneg (mul_nonneg h₁.le h₂.le)
    (add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (hh _ _ zero_le_one) (hh _ _ zero_le_one)))
      (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hh _ _ hd) (hh _ _ hc)) (hh _ _ hc))))

theorem lattice_bound (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (hz : HasSum (lattice φ i.ε τ Q) (sumZ φ i.ε τ Q)) :
    sumZ φ i.ε τ Q ≤ 4*τ^2*(∑' j, covariance φ i.ε j) := by
  refine hasSum_le ?_ hz (hf.hasSum.mul_left _)
  intro k
  obtain ⟨hg,hu⟩ := symbol_limits ht hQ k
  have hc := covariance_nn φ i.ε k
  have hh : covariance φ i.ε k ≤ 1 := (spectrum_range _ _).2
  have he : 2*(covariance φ i.ε k ^ 2 + covariance φ i.ε k) ≤ 4*covariance φ i.ε k := by
    linarith only [mul_le_mul_of_nonneg_left hh hc]
  exact (mul_le_mul he (pow_le_pow_left₀ hg.le hu 2) (sq_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem fourth_bound (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (h : Summable (TwoLoop.Return.first φ i.ε τ Q))
    (hz : HasSum (lattice φ i.ε τ Q) (sumZ φ i.ε τ Q)) (s : Finset I) :
    (∑ p ∈ s ×ˢ s, fourthTerm φ W i Q τ p) ≤ 8*τ^2*(∑' j, covariance φ i.ε j) := by
  have hc := fourth_sum φ W i h hz
  have he : 4*greenAt Q τ 0*(∑' j, TwoLoop.Return.first φ i.ε τ Q j) ≤
      4*τ^2*(∑' j, covariance φ i.ε j) := by
    refine hasSum_le ?_ (h.hasSum.mul_left _) (hf.hasSum.mul_left _)
    intro k
    have hh := covariance_nn φ i.ε k
    have h₀ := symbol_limits ht hQ 0
    have hk := symbol_limits ht hQ k
    change 4*greenAt Q τ 0*(covariance φ i.ε k*greenAt Q τ k) ≤ _
    rw [show ∀ x y z : ℝ, 4*x*(z*y) = 4*(x*y)*z by intros;ring,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul h₀.2 hk.2 hk.1.le ht.le) (by norm_num)) hh
  refine (hc.summable.sum_le_tsum _ (fun k _ => fourth_positive φ W i ht hQ k)).trans ?_
  rw [hc.tsum_eq]
  linarith only [he,lattice_bound φ i ht hQ hf hz]

end Critical.Trajectory.FirstContact.Outer
