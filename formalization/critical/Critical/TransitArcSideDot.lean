import Critical.TransitArcSideRaw

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSideDotSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcSideDotOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

theorem RawMoment.implies (h : RawMoment p μ P σ A)
    (hp : Mark P) (hw : 0 < ρ) (hu : ρ ≤ 1) (ht : ρ^2 = t)
    (ha : ‖a‖ ≤ 1/8) (hs : 0 < σ) (hA : 0 ≤ A)
    (hb : ∀ i z, |cellPulse p d t a L 0 σ i z| ≤ 64*A)
    (hU : 8*((4*A)^4+(64*A)^4) < U) :
    SideMoment p μ d t a L P σ U := by
  intro i
  subst t
  let c := (refSum (ρ^2) a 0)^2/ρ^2 * σ⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have h₀ : c*(ρ^6*σ*A) ≤ 4*A := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (short_factor hw hu ha) (inv_nonneg.mpr hs.le)) (by positivity)) ?_
    apply le_of_eq
    field_simp
    ring
  have h₁ : c^4*(∫ z, (sideRaw p P i z)^4 ∂μ) ≤ (4*A)^4 := by
    refine (mul_le_mul_of_nonneg_left (h i) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₀ _
  have hi := (side_raw_integrable (μ:=μ) p i hp).const_mul (c^4)
  have he : (∫ z, (cellPulse p d (ρ^2) a L P σ i z)^4 ∂μ) ≤
      ∫ z, 8*(c^4*(sideRaw p P i z)^4+(64*A)^4) ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      (by decide : Even 4).pow_nonneg _) ((hi.add (integrable_const _)).const_mul _) ?_
    filter_upwards with z
    rw [side_raw_split,← mul_pow]
    exact side_fourth_upper (hb i z)
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const_mul,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at he
  exact he.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) (by norm_num)) hU)

end Drop
end Critical.LinearFlow.Meter
