import Critical.LoopKineticDerivative

/-! The cost of evaluating the derivative away from identity is
O(η ℓ⁴) in the narrow initial window. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

variable (m : UnitTorusMollifier)

theorem product_error (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b) (hh : b/2 ≤ a)
    (he : 0 ≤ η) (h : |a-b| ≤ 4*η*b) (hr : 0 ≤ R) (hd : |d| ≤ 4*R*b) :
    |cutoffGreenSymbol τ a * slope τ a d - cutoffGreenSymbol τ b * slope τ b d| ≤
      224*R*η*τ^2 := by
  have hf := (green_error ht ha hb hh he h).1
  have hg := slope_error ht ha hb hh he h hr hd
  have hs := (slope_bound ht ha hh hr hd).trans
    (mul_le_mul_of_nonneg_left (cutoffGreenSymbol_le_time ha) (by positivity))
  rw [show cutoffGreenSymbol τ a*slope τ a d - cutoffGreenSymbol τ b*slope τ b d =
    (cutoffGreenSymbol τ a - cutoffGreenSymbol τ b)*slope τ a d +
    cutoffGreenSymbol τ b * (slope τ a d - slope τ b d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (cutoffGreenSymbol_pos ht hb)]
  exact (add_le_add (mul_le_mul hf hs (abs_nonneg _) (by positivity))
    (mul_le_mul (cutoffGreenSymbol_le_time hb) hg (abs_nonneg _) ht.le)).trans_eq (by ring)

theorem perturb (ht : 0 < τ) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (hr : 0 ≤ R) (hH : ∀ i j, |H i j| ≤ R) (ε : ℝ) (k : I) :
    |secondTerm m ε τ Q H k - secondTerm m ε τ 1 H k| ≤
      (1792*R*η*τ^2)*covariance m ε k := by
  have hq : matrixCube Q (1/8) := fun i j => (hQ i j).trans hu
  have hx : |matrixSymbol Q k-massiveFrequency 1 k| ≤ 4*η*massiveFrequency 1 k :=
    (hQ.bound he k).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity))
  have hh := product_error ht (symbol_pos hq k) (massiveFrequency_pos zero_lt_one k) (lower hq k)
    he hx hr (tangent_bound hr hH k)
  have hc : covariance m ε k ∈ Icc (0:ℝ) 1 := spectrum_range _ _
  have hn := hc.1
  have hb : 4*(covariance m ε k^2 + covariance m ε k) ≤ 8*covariance m ε k := by
    nlinarith only [hc.1,hc.2]
  simp only [secondTerm,response,matrixSymbol_one,mul_assoc (4*(covariance m ε k^2+covariance m ε k))]
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(covariance m ε k^2+covariance m ε k))]
  exact (mul_le_mul hb hh (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem perturb_sum (ht : 0 < τ) (he : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (hr : 0 ≤ R) (hH : ∀ i j, |H i j| ≤ R) (hc : Summable (covariance m ε))
    (hz : Summable (lattice m ε τ 1)) :
    |variance m ε τ Q H - variance m ε τ 1 H| ≤
      (1792*R*η*τ^2)*(∑' k, covariance m ε k) := by
  obtain ⟨hi,hb⟩ := estimate (hc.hasSum.mul_left (1792*R*η*τ^2))
    (g := fun k => secondTerm m ε τ Q H k - secondTerm m ε τ 1 H k)
    (perturb m ht he hu hQ hr hH ε)
  have hh := (second_sum m ht identity_cube hr hH hz).1
  have hs := (hi.add hh).congr_fun (g := secondTerm m ε τ Q H) (fun _ => (sub_add_cancel _ _).symm)
  have hy : variance m ε τ Q H = _ := hs.tsum_eq
  rw [hy,add_sub_cancel_right]
  exact hb

end Critical.TwoLoop.Return.Kinetic
