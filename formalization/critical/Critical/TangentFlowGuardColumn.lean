import Critical.TangentFlowJumpGate


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

variable {U : Ω → Op} {Q : ℝ} {M : Op} {v : State}

def planeFee (s : ℝ) (i : I) := 1+s*frequency i
theorem planeFee_one (s : ℝ) : planeFee s 0 = 1 := by
  simp [planeFee,frequency,squareSum,periodicFrequency,gridPoint]
theorem planeFee_pos {s : ℝ} (hs : 0 ≤ s) (i : I) : 0 < planeFee s i :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hs (squareSum_nonneg _)))

structure ColumnBounds (a : RealAxis.HeatSymbol) (t : ℝ) (U : Ω → Op) (Q : ℝ) : Prop where
  large : 20 ≤ Q
  start : (radiusTime t)⁻¹ ≤ Q^6
  bare : ∀ z, ‖U z‖ ≤ Q^7
  tested : ∀ z i, ‖wave a U t z (e i)‖ ≤ Q*planeFee (radiusTime t) i

variable (h : ColumnBounds a t U Q) (ha : Active a t U)
include h ha

theorem ColumnBounds.vector (z : Ω) (k : I) :
    ‖analytic a U t z (e k)‖ ≤ Q^8*planeFee (radiusTime t) k := by
  have hp := h.large
  have hQ : 0 ≤ Q := by linarith only [hp]
  rw [← norm_neg,← ha.wave_resolves]
  exact ((U z).le_opNorm _).trans ((mul_le_mul (h.bare z) (h.tested z k)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem ColumnBounds.ordinary (z : Ω) {i j : I} (hk : i = 0 ∨ j = 0) :
    ‖⟪e i,analytic a U t z (e j)⟫_ℂ‖ ≤ Q^8 := by
  have hn := (torusOperatorMode_orthonormal 1).norm_eq_one
  have hh := h.vector ha z 0
  rw [planeFee_one,mul_one] at hh
  rcases hk with rfl|rfl
  · rw [← ha.sym]
    exact (norm_inner_le_norm _ _).trans (by rw [hn,mul_one];exact hh)
  exact (norm_inner_le_norm _ _).trans (by rw [hn,one_mul];exact hh)

theorem ColumnBounds.gradient_price (z : Ω) (v : State) (k : I) :
    ‖gradient a v t (analytic a U t z) k‖ ≤ Q^9*‖kinetic v‖*planeFee (radiusTime t) k := by
  have hQ : 1 ≤ Q := by linarith only [h.large]
  have hQQ := zero_lt_one.trans_le hQ
  have hP := planeFee_pos (pos t).le k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : frequency k ≤ Q^8 * planeFee (radiusTime t) k := by
    refine le_trans (le_of_eq ?_) (mul_le_mul (h.start.trans
      (pow_le_pow_right₀ hQ (by decide : 6 ≤ 8)))
      (le_add_of_nonneg_left zero_le_one) (mul_nonneg (pos t).le hf) (by positivity))
    rw [inv_mul_cancel_left₀ (pos t).ne']
  have hu := h.vector ha z k
  have hv := ((heat a _).le_of_opNorm_le (norm_heat a (radiusTime t)) _).trans
    ((one_mul _).le.trans hu)
  unfold gradient
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    (torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
  have hg := matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k
  have hy := ((fraction a v).le_of_opNorm_le (fraction_norm a v)
    (analytic a U t z (e k) - heat a (radiusTime t) (analytic a U t z (e k)))).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hu hv)) (by positivity))
  refine (add_le_add (hg.trans (mul_le_mul_of_nonneg_left hx (by positivity))) hy).trans ?_
  have hx' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.large
      (by positivity : 0 ≤ Q^8)) (norm_nonneg (kinetic v))) hP.le
  exact le_trans (le_of_eq (by ring)) (hx'.trans_eq (by ring))

theorem ColumnBounds.mark (z : Ω) (i j : I) (v : State) (M : Op) :
    ‖⟪wave a U t z (e i),drive a v M t (analytic a U t z) j⟫_ℂ‖ ≤
      (Q^10*‖kinetic v‖+Q^2*‖M‖)*spread (radiusTime t) i j := by
  have hQ : 0 ≤ Q := by linarith only [h.large]
  have hi := planeFee_pos (pos t).le i
  rw [drive]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_neg]
  refine (mul_le_mul (h.tested z i) ((norm_add_le _ _).trans
    (add_le_add (h.gradient_price ha z v j) (((M).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h.tested z j) (norm_nonneg _))))) (norm_nonneg _)
      (by positivity)).trans_eq ?_
  simp only [planeFee,spread]
  ring

end Critical.Tangent.Cubic
