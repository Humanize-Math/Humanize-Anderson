import PaperAlignment.CommonRecenterDecay

/-! Stability of low modes under a change of measurement, using the same physical test basis. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRecenterModeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonRecenterModeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}



theorem difference_bound (P : ProbabilityMeasure Ω) (hγ : 0 < γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {y z : Contact (Space Ω) β} {r σ : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}
      {C B : ℝ}, Bounded y hσ hu B → Bounded z hσ hu B → 0 ≤ C →
      (∀ p : Pair, ‖sampleMean P y hσ hu p - sampleMean P z hσ hu p‖ ≤
        C*Real.exp (-γ*(dist p.1 p.2/r))) →
      0 < r → r^2 ≤ 1 → y.S = r^2 → z.S = y.S →
      ∀ {G : KineticMatrix}, matrixCube G (1/8) → y.a.ω = matrixSymbol G →
      z.a.ω = matrixSymbol G →
      ∀ k : Grid 4, |difference (diagonalMean P y) k - difference (diagonalMean P z) k| ≤
        capPrice C γ A k := by
  obtain ⟨A,hA,h⟩ := exists_unitTorus_integral_exp_distance_le_all_scales (half_pos hγ)
  refine ⟨A,hA,?_⟩
  intro y z r σ hσ hu C B hy' hz' hC hs hr hr' ht ht' G hG hy hz k
  have hk := cost_nn k
  let f (p : Pair) := Real.exp (-(γ/2)*(dist p.1 p.2/r))
  have hI : Integrable f ρ := by
    have hc : Continuous f := by unfold f; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : (∫ p, f p ∂ρ) ≤ A*r^4 := by
    rw [integral_prod f hI]
    exact (integral_mono hI.integral_prod_left (integrable_const _) (h hr)).trans_eq (by simp)
  have hd : Real.exp (-(4*frequency k)) ≤ damp G σ y.S k := by
    rw [damp,neg_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact (argument hσ hu hG y.positive.le k).2.trans
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (frequency_nn k)) (ht.trans_le hr'))
  let D := scaleCost k*C*(1+(4/γ)^2)*r^2
  have hD : 0 ≤ D := by unfold D; positivity
  have h₀ : y.S^3*Real.exp (-(4*frequency k))*
      |difference (diagonalMean P y) k - difference (diagonalMean P z) k| ≤
      y.S^3*(scaleCost k*C*(1+(4/γ)^2)*A) := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (pow_nonneg y.positive.le _)) (abs_nonneg _)) ?_
    refine (test_comparison hy' hz' P hG hy hz k ht' (hI.const_mul D) ?_).trans ?_
    · intro p
      rw [ht]
      have h₁ := cosine_bound hσ hu hG (sq_nonneg r) k p
      refine (mul_le_mul h₁ (hs p) (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (radial_bound hγ hr
        (dist_nonneg (x := p.1) (y := p.2))) (by positivity : 0 ≤ scaleCost k*C)).trans_eq ?_)
      · ring
      · unfold D f; ring
    rw [integral_const_mul,ht]
    exact (mul_le_mul_of_nonneg_left hJ hD).trans_eq (by unfold D; ring)
  rw [mul_assoc] at h₀
  have h₁ := le_of_mul_le_mul_left h₀ (pow_pos y.positive 3)
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
  exact h₁

end Comparison
end Critical.Shield.Reset
