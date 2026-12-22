import Critical.TangentThirdShift


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextBalancedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {D : Type} [MeasurableSpace D] {μ}

/-- A common shift of the ordinary sample is sufficient. No assumption
about the coupling or equivariance of any differentiated row is used. -/
theorem Action.balanced (r : Action μ D) {V : Channels Ω}
    (h : ∀ i j, r.Frequency i j (V i j).value) : Balanced μ V := by
  refine ⟨fun i j he => (h i j).vanish he,?_,?_⟩
  · intro i j k l he
    rw [pair,((h i j).mul (h k l)).vanish he]
    by_cases hz : i = j
    · have hk : k ≠ l := fun e => he (congrArg₂ (· + ·) hz e)
      rw [(h k l).vanish hk,mul_zero,sub_zero]
    rw [(h i j).vanish hz,zero_mul,sub_zero]
  intro i j k l p q he
  have hx : avg μ ((V i j).value*(V k l).value)*avg μ (V p q).value = 0 := by
    by_cases hz : p = q
    · have hi : i+k ≠ j+l := fun e => he (congrArg₂ (· + ·) e hz)
      rw [((h i j).mul (h k l)).vanish hi,zero_mul]
    rw [(h p q).vanish hz,mul_zero]
  have hy : avg μ ((V i j).value*(V p q).value)*avg μ (V k l).value = 0 := by
    by_cases hz : k = l
    · have hi : i+p ≠ j+q := by
        intro e
        apply he
        rw [add_right_comm,e,hz,add_right_comm]
      rw [((h i j).mul (h p q)).vanish hi,zero_mul]
    rw [(h k l).vanish hz,mul_zero]
  have hz : avg μ ((V k l).value*(V p q).value)*avg μ (V i j).value = 0 := by
    by_cases hw : i = j
    · have hi : k+p ≠ l+q := by
        intro e
        apply he
        rw [add_assoc,e,hw,add_assoc]
      rw [((h k l).mul (h p q)).vanish hi,zero_mul]
    rw [(h i j).vanish hw,mul_zero]
  rw [triple,(((h i j).mul (h k l)).mul (h p q)).vanish he,hx,hy,hz,
    sub_zero,sub_zero,sub_zero,zero_add]
  by_cases hi : i = j
  · by_cases hk : k = l
    · have hp : p ≠ q := fun e => he (congrArg₂ (· + ·) (congrArg₂ (· + ·) hi hk) e)
      rw [(h p q).vanish hp,mul_zero]
    rw [(h k l).vanish hk,mul_zero,zero_mul]
  rw [(h i j).vanish hi,mul_zero,zero_mul,zero_mul]

end Critical.Tangent.Cubic
