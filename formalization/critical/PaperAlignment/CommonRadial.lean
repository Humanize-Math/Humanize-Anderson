import PaperAlignment.CommonKinetic
import FixedMass.PhysicalMarkedMiddleChain

/-! Deterministic control of the kinetic coordinate by physical spatial decay. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonRadialUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonRadialProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {hσ : 0 < σ} {hu : σ ≤ 1}


theorem radial_bound (hγ : 0 < γ) (hr : 0 < r) {d : ℝ} (hd : 0 ≤ d) :
    (r^2 + d^2)*Real.exp (-γ*(d/r)) ≤
      (1+(4/γ)^2)*r^2*Real.exp (-(γ/2)*(d/r)) := by
  let a := γ/4*(d/r)
  have he : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr (by unfold a; positivity)
  have he' : d ≤ (4/γ)*r*Real.exp a := by
    refine le_trans (b := (4/γ)*r*a) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp a]) (by positivity))
    unfold a
    field_simp
    ring
  have hh : r^2+d^2 ≤ (1+(4/γ)^2)*r^2*Real.exp a^2 := by
    refine (add_le_add (pow_le_pow_left₀ hr.le (le_mul_of_one_le_right hr.le he) 2)
      (pow_le_pow_left₀ hd he' 2)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc ((1+(4/γ)^2)*r^2),sq (Real.exp a),← Real.exp_add,← Real.exp_add]
  rw [show a+a + -γ*(d/r) = -(γ/2)*(d/r) by unfold a; ring]

theorem Short.mean (h : Short y hσ hu r C γ) (P : ProbabilityMeasure Ω)
    (hr : 0 < r) (p : Pair) :
    ‖sampleMean P y hσ hu p‖ ≤ C*Real.exp (-γ*(dist p.1 p.2/r)) := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (legEntry_integrable _ _ _ P).norm (integrable_const _)
    (fun z => h z p _ (le_of_eq (div_mul_cancel₀ _ hr.ne')))).trans_eq ?_)
  simp

def capPrice (C γ A : ℝ) (k : Grid 4) :=
  Real.exp (4*frequency k)*(scaleCost k*C*(1+(4/γ)^2)*A)

theorem measured_bound (P : ProbabilityMeasure Ω) (hγ : 0 < γ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {y : Contact (Space Ω) β} {r σ : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1},
      Short y hσ hu r C γ → 0 < r → r^2 ≤ 1 → y.S = r^2 →
      ∀ {G : KineticMatrix}, matrixCube G (1/8) → y.a.ω = matrixSymbol G →
      ∀ k : Grid 4, |difference (diagonalMean P y) k| ≤ capPrice C γ A k := by
  obtain ⟨A,hA,h⟩ := exists_unitTorus_integral_exp_distance_le_all_scales (half_pos hγ)
  refine ⟨A,hA,?_⟩
  intro y r σ hσ hu hs hr hr' ht G hG hy k
  obtain ⟨hi,he⟩ := hs.bounded.cosine_test P hG hy k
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
  have h₀ : y.S^3*Real.exp (-(4*frequency k))*|difference (diagonalMean P y) k| ≤
      y.S^3*(scaleCost k*C*(1+(4/γ)^2)*A) := by
    have hn : 0 ≤ y.S^3*damp G σ y.S k := by
      have := y.positive
      unfold damp
      positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (pow_nonneg y.positive.le _)) (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg hn,← abs_mul,← he]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm (hI.const_mul D) (fun p => ?_)).trans ?_))
    · rw [norm_mul,ht]
      have h₁ := cosine_bound hσ hu hG (sq_nonneg r) k p
      refine (mul_le_mul h₁ (hs.mean P hr p) (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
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
