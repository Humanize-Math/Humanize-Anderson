import Critical.TangentFlowWarmSandwich

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdWarmPlanesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


variable (z : Z) (E : Set Z) (v : State) (M : Z → Op)


theorem price_leg (hu : a.S ≤ 1) (k : I) :
    a.base/shortAt a k ≤ 2*(1+a.S*frequency k) := by
  have ht := a.positive
  have hp := a.a.pos k
  have hk := short_pos a k
  refine (div_le_div_of_nonneg_right
    (show a.base ≤ a.S from cutoffGreenSymbol_le_time zero_lt_one) hk.le).trans ?_
  have hi : 1/shortAt a k = a.a.ω k + correctionSymbol a.S (a.a.ω k) := by
    rw [div_eq_iff hk.ne',mul_comm,shortAt,cutoffGreenSymbol_mul_regularized ht hp]
  rw [div_eq_mul_inv,← one_div (shortAt a k),hi]
  refine (mul_le_mul_of_nonneg_left (add_le_add (a.a.upper k)
    (correctionSymbol_le_inv_time ht hp)) ht.le).trans ?_
  rw [mul_add,mul_inv_cancel₀ ht.ne']
  linarith only [hu]

theorem price_pair (hu : a.S ≤ 1) (k l : I) (x : H) :
    ‖(a.base^2/(shortAt a l*shortAt a k)) • ⟪e l,x⟫_ℂ‖ ≤ legCost a.S k l x := by
  have h₁ := short_pos a k
  have h₂ := short_pos a l
  have he := price_leg a hu k
  have hv := a.base_pos
  have hs : 0 ≤ Cubic.spread a.S k l :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg a.positive.le (squareSum_nonneg _)))
      (add_nonneg zero_le_one (mul_nonneg a.positive.le (squareSum_nonneg _)))
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [show a.base^2/(shortAt a l*shortAt a k) = a.base/shortAt a k*(a.base/shortAt a l)
    by field_simp;ring]
  refine (mul_le_mul he (price_leg a hu l) (by positivity)
    (le_trans (by positivity) he)).trans ?_
  unfold Cubic.spread at *
  linarith only [hs]

theorem columns (hu : a.S ≤ 1)
    (h : z ∈ E → ∀ u w, ⟪M z u,w⟫_ℂ = ⟪u,M z w⟫_ℂ) (k : I) :
    Columns (Cubic.readings a.a a.b.V v E M (-a.s)) a.S k z
      (ordinaryColumn a z k) (movingColumn a z E v M k) := by
  have hv (l : I) : (Cubic.readings a.a a.b.V v E M (-a.s) k l).value z =
      conj ⟪e l,a.field z (e k)⟫_ℂ := by
    change ⟪e k,arcPotential a.a a.b (-a.s) z (e l)⟫_ℂ = _
    rw [a.arc_field,inner_conj_symm,a.field_symmetric]
  refine ⟨fun l => ?_,fun l => ?_,fun l => ?_,fun l => ?_⟩
  · rw [hv,RCLike.norm_conj,ordinary_entry]
    exact price_pair a hu k l _
  · change ‖⟪e l,arcPotential a.a a.b (-a.s) z (e k)⟫_ℂ‖ ≤ _
    rw [a.arc_field,ordinary_entry]
    exact price_pair a hu k l _
  · rw [← swap_motion a z E v M h l k,RCLike.norm_conj,moving_entry]
    exact price_pair a hu k l _
  · rw [moving_entry]
    exact price_pair a hu k l _
end Critical.Shield.Method.Vary.Gauge.Shot
