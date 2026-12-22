import Critical.TangentThirdPaymentRule


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {V : Channels Ω}

/-- The disconnected source of a scalar covariance is supported exactly
at the zero mode. Its size there is twice the sum of the two lower
products, both involving real physical readings before any absolute
estimate. No extra power of the volume is used. -/
theorem Balanced.diagonal (h : Balanced μ V) {B : ℝ} (hb : 0 ≤ B)
    (hp : Price (radiusTime t) C (third μ V))
    (h₀ : radiusTime t*‖lowerOrders μ V 0‖ ≤ B)
    (a : RealAxis.HeatSymbol) :
    ‖connected μ a t V‖ ≤ 256*Stay.traceMass*C + 16*B := by
  let G := (2:ℝ) • lowerOrders μ V
  have hoff (k : I) (hk : k ∉ ({0}:Finset I)) : G k = 0 := by
    simp only [Finset.mem_singleton] at hk
    simp [G,h.low hk]
  have ht := pos t
  have hG (k : I) (hk : k ∈ ({0}:Finset I)) :
      ‖G k‖*(radiusTime t)^2 ≤ 2*B*weight (radiusTime t) k := by
    rw [Finset.mem_singleton] at hk
    subst k
    unfold G
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hw : radiusTime t ≤ weight (radiusTime t) 0 :=
      warm_small ht.le 0
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))
        hw ht.le (by positivity))
  have hz : varianceSource μ V = (2:ℝ) • third μ V + G := by
    ext1 k
    rw [variance_source]
    simp only [G,Pi.add_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_ofNat,mul_add]
  unfold connected
  rw [hz]
  simp only [Pi.add_apply]
  refine (connector_payment a {0} (hp.scale 2) (by positivity : 0 ≤ 2*B) hoff hG).trans_eq ?_
  rw [Finset.card_singleton,Nat.cast_one,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem scalar_low {D E F G : ℝ}
    (hm : radiusTime t * ‖avg μ (V 0 0).value‖ ≤ D)
    (hn : ‖pair μ (V 0 0).value (V 0 0).value‖ ≤ E)
    (ht : radiusTime t * ‖avg μ (V 0 0).tangent‖ ≤ F)
    (hv : ‖d2 μ (V 0 0) (V 0 0)‖ ≤ G) :
    radiusTime t * ‖lowerOrders μ V 0‖ ≤ 2*(G*D + E*F) := by
  have hz := (pos t).le
  have hh := mul_le_mul hv hm (mul_nonneg hz (norm_nonneg _)) ((norm_nonneg _).trans hv)
  have he := mul_le_mul hn ht (mul_nonneg hz (norm_nonneg _)) ((norm_nonneg _).trans hn)
  unfold lowerOrders
  dsimp only
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) hz).trans ?_
  simp only [norm_mul]
  linarith only [hh,he]

end Critical.Tangent.Cubic
