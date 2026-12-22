import PaperAlignment.CommonAnchorTest

/-! Recover the Fourier tests of the unsmoothed field at the physical heat width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup} {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open TwoLoop.Return.Difference.Fourth
variable {G : KineticMatrix}
variable {U : Reference y} {V : Reference z}

variable {hσ : 0 < σ} {hu : σ ≤ 1}
local instance commonAnchorBoundVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem AnchorShort.outer (h : AnchorShort U hσ hu r C γ) (P : ProbabilityMeasure Ω) (p : Pair)
    (hu' : M^2*r ≤ dist p.1 p.2) : ‖anchorMean P U hσ hu p‖ ≤ C * Real.exp (-γ*M^2) := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (anchor_integrable _ _ _ P _).norm (integrable_const _) (fun w => h w p _ hu')).trans_eq ?_)
  simp

theorem anchor_piece_cost (hy : AnchorShort U hσ hu r C γ) (hz : AnchorShort V hσ hu r C γ)
    (hG : matrixCube G (1/8)) (P : ProbabilityMeasure Ω) (k : Grid 4)
    (_hD : 0 ≤ D) (hs : y.S = r^2) (p : Pair)
    (h : (∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    ‖cosine G σ y.S k p‖*‖anchorMean P U hσ hu p - anchorMean P V hσ hu p‖ ≤
      sectionFee (M^2*r) (nearCost r M D k) (4*C*Real.exp (-γ*M^2)) p := by
  rw [sectionFee,hs]
  split
  next hp =>
    have h₀ := pow_le_pow_left₀ dist_nonneg hp.le 2
    have hc := cost_nn k
    exact mul_le_mul ((cosine_bound hσ hu hG (sq_nonneg r) k p).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₀) hc))
      ((anchor_difference P U V hσ hu p).trans h) (norm_nonneg _) (by positivity)
  next hp =>
    refine (mul_le_mul (cosine_le hσ hu hG (sq_nonneg r) k p)
      ((norm_sub_le _ _).trans (add_le_add (hy.outer P p (le_of_not_gt hp))
        (hz.outer P p (le_of_not_gt hp)))) (norm_nonneg _) (by norm_num)).trans_eq ?_
    ring

theorem anchor_scalar_cost (hy : AnchorShort U hσ hu r C γ) (hz : AnchorShort V hσ hu r C γ)
    (P : ProbabilityMeasure Ω) (hG : matrixCube G (1/8)) (hy' : U.heat.ω = matrixSymbol G)
    (hz' : V.heat.ω = matrixSymbol G) (k : Grid 4) (ht : z.S = y.S)
    (hr : 0 < r) (hC : 0 ≤ C) (hM : 0 < M) (hD : 0 ≤ D) (hs : y.S = r^2)
    (h : ∀ p : Pair,
      (∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    y.S^3*damp G σ y.S k*|difference (U.modeAverage P U.G) k-difference (V.modeAverage P V.G) k| ≤
      (2*(M^2*r))^4*nearCost r M D k + 4*C*Real.exp (-γ*M^2) := by
  have hc := cost_nn k
  obtain ⟨hi,he⟩ := fee_inside (T := M^2*r) (U := nearCost r M D k)
    (V := 4*C*Real.exp (-γ*M^2)) (by positivity) (by unfold nearCost; positivity) (by positivity)
  exact (anchor_test_comparison hy hz P hG hy' hz' k ht hi
    (fun p => anchor_piece_cost hy hz hG P k hD hs p (h p))).trans he

theorem anchor_scalar (hy : AnchorShort U hσ hu r C γ) (hz : AnchorShort V hσ hu r C γ)
    (P : ProbabilityMeasure Ω) (hG : matrixCube G (1/8)) (hy' : U.heat.ω = matrixSymbol G)
    (hz' : V.heat.ω = matrixSymbol G) (k : Grid 4) (ht : z.S = y.S)
    (hr : 0 < r) (hC : 0 ≤ C) (hM : 0 < M) (hD : 0 ≤ D) (hs : y.S = r^2)
    (hl : Real.exp (-6*M) ≤ r^2) (hu' : r^2 ≤ 1) (hg : 48 ≤ γ*M)
    (h : ∀ p : Pair,
      (∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    |difference (U.modeAverage P U.G) k-difference (V.modeAverage P V.G) k| ≤
      price C γ r M D k := by
  have he := anchor_scalar_cost hy hz P hG hy' hz' k ht hr hC hM hD hs h
  have hd : Real.exp (-(4*frequency k)) ≤ damp G σ y.S k := by
    rw [damp,neg_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact (argument hσ hu hG y.positive.le k).2.trans
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (frequency_nn k)) (hs.trans_le hu'))
  let T := 16*M^8*(1+M^4)*scaleCost k*(r^2*D) + 4*C*(r^2*Real.exp (-(γ/2)*M^2))
  have hh : y.S^3*Real.exp (-(4*frequency k))*
      |difference (U.modeAverage P U.G) k-difference (V.modeAverage P V.G) k| ≤ y.S^3*T := by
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
