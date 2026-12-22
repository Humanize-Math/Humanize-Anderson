import PaperAlignment.CommonShiftTape

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftRadialTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonShiftRadialTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)


theorem radial_three (hγ : 0 < γ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {w : ℝ}, 0 < w →
      Integrable (fun p : Quad => Real.exp (-(γ*(diameter p/w)))) ν₄ ∧
      (∫ p : Quad, Real.exp (-(γ*(diameter p/w))) ∂ν₄) ≤ U*w^12 := by
  obtain ⟨A,hA,h⟩ := exists_unitTorus_integral_exp_distance_le_all_scales
    (by positivity : 0 < γ/3)
  refine ⟨A^3,by positivity,?_⟩
  intro w hw
  let f (x z : UnitTorus) := Real.exp (-(γ/3)*(dist x z/w))
  let g (p : Quad) := Real.exp (-(γ*(diameter p/w)))
  have hi : Integrable g ν₄ := by
    have hc : Measurable g := by unfold g diameter; fun_prop
    refine .mono' (integrable_const (1:ℝ)) hc.aestronglyMeasurable (.of_forall fun p => ?_)
    unfold g
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff,neg_nonpos]
    exact mul_nonneg hγ.le (div_nonneg (le_max_of_le_left dist_nonneg) hw.le)
  have hj : Integrable (fun p : Pair => f p.1 p.2) ρ := by
    have hc : Continuous (fun p : Pair => f p.1 p.2) := by unfold f; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : UnitTorus) : (∫ z, f x z) ≤ A*w^4 := h hw x
  have hh : (∫ p : Pair, f p.1 p.2 ∂ρ) ≤ A*w^4 := by
    rw [integral_prod _ hj]
    exact (integral_mono hj.integral_prod_left (integrable_const _) he).trans_eq (by simp)
  have hm (p : Pair) : (∫ q, g (p,q) ∂ρ) ≤ f p.1 p.2*(A*w^4)^2 := by
    have hj₁ : Integrable (fun q : Pair => g (p,q)) ρ := by
      have hc : Continuous (fun q : Pair => g (p,q)) := by unfold g diameter; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj₂ : Integrable (fun q : Pair => f p.1 q.1 * f p.1 q.2) ρ := by
      have hc : Continuous (fun q : Pair => f p.1 q.1 * f p.1 q.2) := by unfold f; fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_mono hj₁ (hj₂.const_mul (f p.1 p.2)) (fun q => ?_)).trans ?_
    · unfold g f diameter
      rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      let d := max (dist p.1 p.2) (max (dist p.1 q.1) (dist p.1 q.2))
      have hd : dist p.1 p.2 + dist p.1 q.1 + dist p.1 q.2 ≤ 3*d := by
        have h₀ : dist p.1 p.2 ≤ d := le_max_left _ _
        have h₁ : max (dist p.1 q.1) (dist p.1 q.2) ≤ d := le_max_right _ _
        linarith only [h₀,(max_le_iff.mp h₁).1,(max_le_iff.mp h₁).2]
      have heq := neg_le_neg (mul_le_mul_of_nonneg_left hd (show 0 ≤ γ / 3 / w by positivity))
      convert heq using 1 <;> (try unfold d) <;> ring
    rw [integral_const_mul,integral_prod_mul (f p.1) (f p.1),←sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (integral_nonneg (fun _ => (Real.exp_pos _).le)) (he p.1) _) (Real.exp_pos _).le
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hj.mul_const _) hm).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring)

end Comparison
end Critical.Shield.Reset
