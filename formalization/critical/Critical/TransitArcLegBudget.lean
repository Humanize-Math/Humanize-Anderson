import Critical.TransitArcLegWindow
import Critical.TransitArcLegThermal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegBudgetSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

def legFactor (κ : ℝ) :=
  (128*(1+2*packing κ)^2)^2*(3^4+2*packing (κ/8)+2)

theorem row_upper (hx : 1 ≤ X) (hh : K ≤ X) (κ : ℝ) :
    rowFactor κ K ≤ (1+2*packing κ)*X := by
  unfold rowFactor
  linarith only [hx,mul_le_mul_of_nonneg_left hh (packing_nonneg κ)]

theorem cluster_upper (hx : 1 ≤ X) (hd : 0 < D) (hh : D ≤ X) (κ : ℝ) :
    clusterCost D κ ≤ (3^4+2*packing κ+2)*X^4 := by
  have he : 2*D+1 ≤ 3*X := by linarith only [hx,hh]
  have hv := one_le_pow₀ hx (n:=4)
  have hc := mul_le_mul_of_nonneg_left hv (packing_nonneg κ)
  have hs := pow_le_pow_left₀ (by positivity) he 4
  rw [mul_pow] at hs
  unfold clusterCost
  linarith only [hv,hc,hs]

theorem leg_cost (hk : 0 < κ) (hx : 1 ≤ X) (hc : 0 ≤ K) (hd : 0 < D)
    (hu : K ≤ X) (hw : D ≤ X) (hp : legFactor κ*X^8 ≤ Z) :
    LegPrices (rowFactor κ K) D (κ/8) (Real.sqrt Z) := by
  have ha := packing_nonneg κ
  have hb := packing_nonneg (κ/8)
  have hx' := zero_lt_one.trans_le hx
  have hf : 0 ≤ legFactor κ := by unfold legFactor; positivity
  have hr : 1 ≤ rowFactor κ K := le_add_of_nonneg_right (by positivity)
  have hr' := zero_lt_one.trans_le hr
  have ht := (by positivity : 0 ≤ legFactor κ*X^8).trans hp
  refine ⟨hr,hd,by positivity,?_⟩
  rw [Real.sq_sqrt ht]
  refine le_trans ?_ hp
  have hv : 0 ≤ clusterCost D (κ/8) := by unfold clusterCost; positivity
  have h₀ := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le
      (row_upper hx hu κ) 2) (by norm_num : (0:ℝ) ≤ 128)) 2
  exact (mul_le_mul h₀ (cluster_upper hx hd hw (κ/8)) hv (sq_nonneg _)).trans_eq (by
    unfold legFactor
    ring)

end Critical.LinearFlow.Meter
