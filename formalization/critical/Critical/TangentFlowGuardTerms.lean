import Critical.TangentFlowGuardSlot
import Critical.TangentFlowGuardBudget


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardTermsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Even
variable {F : Set Ω} {U V D : Channels Ω} {g H J A : ℝ}

/-- The switch can be presented as an integral on a physical mesh cell. Only
the marked switch is restricted to the common event. -/
structure SwitchTerms (μ : Measure Ω) (U V D : Channels Ω) (g H t J : ℝ) : Prop where
  pair₁ : ‖d2 μ (D 0 0) (V 0 0)‖ ≤ J*g^3*H/4
  pair₂ : ‖d2 μ (D 0 0) (U 0 0)‖ ≤ J*g^3*H/4
  term₁ : ∀ k, ‖d3 μ (D 0 0) (V 0 k) (V k 0)‖ ≤
    J*g^3*H * weight (radiusTime t) k/6
  term₂ : ∀ k, ‖d3 μ (D 0 k) (U 0 0) (V k 0)‖ ≤
    J*g^3*H * weight (radiusTime t) k/6
  term₃ : ∀ k, ‖d3 μ (D k 0) (U 0 0) (U 0 k)‖ ≤
    J*g^3*H * weight (radiusTime t) k/6


structure Guard (μ : Measure Ω) (F : Set Ω) (U V D : Channels Ω) (t A H : ℝ) : Prop where
  large : 40 ≤ Real.exp A
  start : (radiusTime t)⁻¹ ≤ Real.exp A^6
  common : ∀ i j, D i j = commonGap F (V i j) (U i j)
  meas : MeasurableSet F
  before : ∀ i j, Admissible μ (U i j)
  after : ∀ i j, Admissible μ (V i j)
  old : ∀ i j, i = 0 ∨ j = 0 → ∀ z, ‖(U i j).value z‖ ≤ Real.exp A^8
  fresh : ∀ i j, i = 0 ∨ j = 0 → ∀ z, ‖(V i j).value z‖ ≤ Real.exp A^8
  vanish : ∀ i j, ∀ z ∉ F, (V i j).tangent z = 0
  cut : ∀ i j, Capped μ 1 (Fᶜ.indicator (U i j).tangent)
    (Real.exp (-25*A)*H*spread (radiusTime t) i j)

theorem Guard.jump [IsProbabilityMeasure μ] (r : Guard μ F U V D t A H)
    (h : SwitchTerms μ U V D g H t J)
    (hj : Real.exp (-A) ≤ J) (hg : Real.exp (-A) ≤ g^3) (hh : 0 ≤ H) :
    JumpTerms μ U V g H t J := by
  obtain ⟨hp,ht⟩ := Discard.enough r.large r.start hj hg hh
  have h₀ := r.cut 0 0
  have hf : spread (radiusTime t) 0 0 = 1 := by
    change planeFee (radiusTime t) 0 * planeFee (radiusTime t) 0 = 1
    rw [planeFee_one,mul_one]
  rw [hf,mul_one] at h₀
  have hu := r.old 0 0 (.inl rfl)
  have hv := r.fresh 0 0 (.inl rfl)
  have hc : 0 ≤ Real.exp A^8 := by positivity
  have h₁ := Discard.d2_gap (r.after 0 0) (r.before 0 0) (r.after 0 0)
    r.meas (r.vanish _ _) h₀ hc hv
  have h₂ := Discard.d2_gap (r.after 0 0) (r.before 0 0) (r.before 0 0)
    r.meas (r.vanish _ _) h₀ hc hu
  rw [← r.common] at h₁ h₂
  refine ⟨(Real.exp_pos _).le.trans hj, h₁.trans ((add_le_add h.pair₁ hp).trans_eq (by ring)),
    h₂.trans ((add_le_add h.pair₂ hp).trans_eq (by ring)),fun k => ?_,fun k => ?_,fun k => ?_⟩
  · have hy : 1 ≤ planeFee (radiusTime t) k :=
      le_add_of_nonneg_right (mul_nonneg (pos t).le (squareSum_nonneg _))
    have h₃ := Discard.d3_gap (r.after 0 0) (r.before 0 0) (r.after 0 k)
      (r.after k 0) r.meas (r.vanish _ _) (h₀.mono (le_mul_of_one_le_right h₀.pos hy))
      hc (r.fresh 0 k (.inl rfl)) (r.fresh k 0 (.inr rfl))
    rw [← r.common] at h₃
    exact h₃.trans ((add_le_add (h.term₁ k) (ht k)).trans_eq (by ring))
  · have he := r.cut 0 k
    rw [show spread (radiusTime t) 0 k = planeFee (radiusTime t) k by
      change planeFee (radiusTime t) 0 * planeFee (radiusTime t) k = _
      rw [planeFee_one,one_mul]] at he
    have h₃ := Discard.d3_gap (r.after 0 k) (r.before 0 k) (r.before 0 0)
      (r.after k 0) r.meas (r.vanish _ _) he hc hu (r.fresh k 0 (.inr rfl))
    rw [← r.common] at h₃
    exact h₃.trans ((add_le_add (h.term₂ k) (ht k)).trans_eq (by ring))
  have he := r.cut k 0
  rw [show spread (radiusTime t) k 0 = planeFee (radiusTime t) k by
    change planeFee (radiusTime t) k * planeFee (radiusTime t) 0 = _
    rw [planeFee_one,mul_one]] at he
  have h₃ := Discard.d3_gap (r.after k 0) (r.before k 0) (r.before 0 0) (r.before 0 k)
    r.meas (r.vanish _ _) he hc hu (r.old 0 k (.inl rfl))
  rw [← r.common] at h₃
  exact h₃.trans ((add_le_add (h.term₃ k) (ht k)).trans_eq (by ring))

end Critical.Tangent.Cubic
