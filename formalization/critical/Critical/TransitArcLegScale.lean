import Critical.TransitArcLegBudget

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegScaleSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}

variable {C : ℝ}

variable {ξ X : ℝ}

def legLimit (ξ N : ℝ) := N^(ξ/16)

structure LegWindow (κ ξ N : ℝ) : Prop where
  lower : 1 ≤ legLimit ξ N
  price : ∀ {K D : ℝ}, 0 ≤ K → 0 < D → K ≤ legLimit ξ N → D ≤ legLimit ξ N →
    LegPrices (rowFactor κ K) D (κ/8) (Real.sqrt (N^ξ))
  test : ∀ {A σ : ℝ}, 0 ≤ A → 0 ≤ σ → A ≤ legLimit ξ N →
    thermalFactor κ*σ*(1+packing κ*A) ≤ N^ξ*σ

theorem leg_window (hk : 0 < κ) (hx : 0 < ξ) :
    ∀ᶠ N in atTop, LegWindow κ ξ N := by
  let c := |thermalFactor κ| * (1+packing κ)
  have he : Tendsto (legLimit ξ) atTop atTop := tendsto_rpow_atTop (show 0 < ξ/16 by positivity)
  have h₀ := packing_nonneg κ
  filter_upwards [he.eventually (eventually_ge_atTop (1:ℝ)),
    he.eventually (eventually_ge_atTop (legFactor κ)),
    he.eventually (eventually_ge_atTop c),eventually_gt_atTop (0:ℝ)] with N h h₁ h₂ hn
  let X := legLimit ξ N
  have hh : X ≤ X^8 := le_self_pow₀ h (by decide)
  have hp := zero_lt_one.trans_le h
  have hi : N^ξ = X^8*X^8 := by
    unfold X legLimit
    rw [← pow_add,← Real.rpow_mul_natCast hn.le]
    congr 1
    norm_num
  refine ⟨h,fun hc hd hu hw => leg_cost hk h hc hd hu hw ?_,?_⟩
  · rw [hi]
    exact mul_le_mul_of_nonneg_right (h₁.trans hh) (by positivity)
  intro A σ ha hs hu
  have he' : 1+packing κ*A ≤ (1+packing κ)*X := by
    linarith only [mul_le_mul_of_nonneg_left hu h₀,h,show X = legLimit ξ N from rfl]
  rw [hi,mul_right_comm (thermalFactor κ)]
  refine mul_le_mul_of_nonneg_right ?_ hs
  refine le_trans ?_ (mul_le_mul (h₂.trans hh) hh hp.le (by positivity))
  exact (mul_le_mul (le_abs_self _) he' (by positivity) (abs_nonneg _)).trans_eq
    (by unfold c; ring)

end Critical.LinearFlow.Meter
