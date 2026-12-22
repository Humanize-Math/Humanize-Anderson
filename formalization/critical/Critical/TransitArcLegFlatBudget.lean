import Critical.TransitArcLegScale
import Critical.TransitArcLegSmooth

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegFlatBudgetSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


def rowEnergy (κ K : ℝ) := 1+packing κ*(K+K)

def FlatWindow (κ ξ N : ℝ) : Prop :=
  LegWindow κ ξ N ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ k : Grid 4, frequency k ≤ 128 →
      SmoothAt (Trajectory.FirstContact.Outer.Modulation.shift k)
        (stripHeat flatLeg t) (Real.sqrt t) C) ∧
    ∀ {K σ : ℝ}, 0 ≤ K → 0 ≤ σ → K ≤ legLimit ξ N →
      (4+40*C)*(σ*shellFactor κ*(rowEnergy κ K+rowEnergy κ K)) ≤ N^ξ*σ

theorem flat_window (hk : 0 < κ) (hx : 0 < ξ) :
    ∀ᶠ N in atTop, FlatWindow κ ξ N := by
  obtain ⟨C,hc,hs⟩ := flat_smooth
  let c := (4+40*C)*|shellFactor κ| *(2+4*packing κ)
  have he : Tendsto (legLimit ξ) atTop atTop := tendsto_rpow_atTop (show 0 < ξ/16 by positivity)
  have h₀ := packing_nonneg κ
  filter_upwards [leg_window hk hx,he.eventually (eventually_ge_atTop c),
    eventually_gt_atTop (0:ℝ)] with N h h₂ hn
  let X := legLimit ξ N
  have hh : X ≤ X^8 := le_self_pow₀ h.lower (by decide)
  have hp := zero_lt_one.trans_le h.lower
  have hi : N^ξ = X^8*X^8 := by
    unfold X legLimit
    rw [← pow_add,← Real.rpow_mul_natCast hn.le]
    congr 1
    norm_num
  refine ⟨h,C,hc,hs,?_⟩
  intro K σ ha hσ hu
  have he' : rowEnergy κ K+rowEnergy κ K ≤ (2+4*packing κ)*X := by
    unfold rowEnergy
    linarith only [mul_le_mul_of_nonneg_left hu h₀,h.lower,show X = legLimit ξ N from rfl]
  rw [hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (h₂.trans hh) hh hp.le
    (by positivity)) hσ)
  have hn' : 0 ≤ rowEnergy κ K := by unfold rowEnergy; positivity
  have hb : (4+40*C)*shellFactor κ*(rowEnergy κ K+rowEnergy κ K) ≤
      (4+40*C)*|shellFactor κ| *((2+4*packing κ)*X) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      he' (by positivity) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb hσ).trans_eq ?_)
  · exact le_of_eq (by ring)
  unfold c
  ring

end Critical.LinearFlow.Meter
