import PaperAlignment.CommonModePrice

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}

local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


theorem squared_tail (hr : Real.exp (-6*M) ≤ r^2) (hm : 0 ≤ M) (hg : 48 ≤ γ*M) :
    Real.exp (-γ*M^2) ≤ (r^2)^3 * (r^2 * Real.exp (-(γ/2)*M^2)) := by
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hr 3)
    (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le) (by positivity) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hg hm]

def price (C γ r M D : ℝ) (k : Grid 4) :=
  Real.exp (4*frequency k)*(16*M^8*(1+M^4)*scaleCost k*(r^2*D) +
    4*C*(r^2*Real.exp (-(γ/2)*M^2)))

theorem scalar_comparison (hy : Short y hσ hu r C γ) (hz : Short z hσ hu r C γ)
    (P : ProbabilityMeasure Ω) (hG : matrixCube G (1/8)) (hy' : y.a.ω = matrixSymbol G)
    (hz' : z.a.ω = matrixSymbol G) (k : Grid 4) (ht : z.S = y.S)
    (hr : 0 < r) (hC : 0 ≤ C) (hM : 0 < M) (hD : 0 ≤ D) (hs : y.S = r^2)
    (hl : Real.exp (-6*M) ≤ r^2) (hu' : r^2 ≤ 1) (hg : 48 ≤ γ*M)
    (h : ∀ p : Pair,
      (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    |difference (diagonalMean P y) k-difference (diagonalMean P z) k| ≤
      price C γ r M D k := by
  have he := scalar_cost hy hz P hG hy' hz' k ht hr hC hM hD hs h
  have hd : Real.exp (-(4*frequency k)) ≤ damp G σ y.S k := by
    rw [damp,neg_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact (argument hσ hu hG y.positive.le k).2.trans
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (frequency_nn k)) (hs.trans_le hu'))
  let T := 16*M^8*(1+M^4)*scaleCost k*(r^2*D) + 4*C*(r^2*Real.exp (-(γ/2)*M^2))
  have hh : y.S^3*Real.exp (-(4*frequency k))*
      |difference (diagonalMean P y) k-difference (diagonalMean P z) k| ≤ y.S^3*T := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (pow_nonneg y.positive.le _)) (abs_nonneg _)) (he.trans ?_)
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (squared_tail hl hM.le hg) (by positivity : 0 ≤ 4*C))) (le_of_eq ?_)
    rw [hs]
    unfold nearCost T
    ring
  rw [mul_assoc] at hh
  have h₀ := le_of_mul_le_mul_left hh (pow_pos y.positive 3)
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h₀
  exact h₀

end Comparison
end Critical.Shield.Reset
