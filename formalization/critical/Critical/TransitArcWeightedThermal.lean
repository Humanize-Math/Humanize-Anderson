import Critical.TransitArcWeightedSamples
import Critical.TransitArcWeightedFilter

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcWeightedThermalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Seed Shield.Alarm.Mass
variable {b : Seed.Cover (Real.sqrt t)} {W : Fin b.n → ℝ}

variable [IsProbabilityMeasure μ] {Z : Fin b.n → Ω → ℝ}

open RealAxis

structure ThermalCells (μ : Measure Ω) (d : HeatSymbol) (b : Seed.Cover (Real.sqrt t))
    (a : Coordinates.Kinetic) (s κ C A : ℝ) (P : Ω → Op) where
  Z : Fin b.n → Ω → ℝ
  moments : ∀ l, MemLp (Z l) 2 μ
  second : ∀ l, (∫ z, (Z l z)^2 ∂μ) ≤ A^2
  floor : ∀ᵐ z ∂μ, ∀ l, 1 ≤ Z l z
  outer : ∀ᵐ z ∂μ, ∀ τ, SmallHeat (t/512) τ → ∀ u, SmallHeat (t/512) u →
    CellDecay b (heat d τ*P z*heat d u) κ (t*C) (fun l => Z l z)
  inner : ∀ᵐ z ∂μ, ∀ u, SmallHeat (t/512) u →
    CellDecay b (connector t a s*P z*heat d u) κ (14000000*‖a‖*C) (fun l => Z l z)

def thermalFactor (κ : ℝ) := (tripleMax+tripleMax^2)*shellFactor κ*2

variable {d₀ : HeatSymbol}

theorem ThermalCells.pin (h : ThermalCells μ d₀ b a s κ C A P)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hc : 0 ≤ C) (hA : 0 < A) (i j : Fin 4) :
    ∃ Y : Ω → ℝ, Integrable Y μ ∧ (∫ z, Y z ∂μ) ≤ thermalFactor κ*C*A ∧
      ∀ᵐ z ∂μ, PinMeasured t a s i j (P z) (Y z) := by
  let k := direction i j
  have hr : 0 < t/512 := by positivity
  have hv : t/512 ≤ 1/512 := by linarith
  have hk : frequency k ≤ 128 := direction_bound i j
  have h₀ : 0 ≤ tripleMax := by unfold tripleMax; positivity
  obtain ⟨hl,hh⟩ := filter_bound k d₀ hr hv hk
  let J := (tripleMax+tripleMax^2)*C
  have hj : 0 ≤ J := by unfold J; positivity
  rw [show thermalFactor κ*C*A = J*shellFactor κ*(A+A) by unfold thermalFactor J; ring]
  refine weighted_waves (threeFilter_preserves d₀ hr k) (threeFilter_symmetric _ _ _)
    ht hu ha hs hκ hj hA h.moments h.second h.floor ?_ ?_
  · filter_upwards [h.floor,h.outer] with z hw hz
    refine (both_filters k d₀ hr hz).increase (fun l => zero_le_one.trans (hw l)) ?_
    have he : filterCost d₀ (t/512) k^2 ≤ tripleMax+tripleMax^2 :=
      (pow_le_pow_left₀ hl hh 2).trans (le_add_of_nonneg_left h₀)
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he hc) ht.le) : _ ≤ t*J)
  · filter_upwards [h.floor,h.inner] with z hw hz
    refine (right_filter k d₀ hr hz).increase (fun l => zero_le_one.trans (hw l)) ?_
    have he := hh.trans (le_add_of_nonneg_right (sq_nonneg tripleMax))
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he hc) (by positivity)) : _ ≤ 14000000*‖a‖*J)

end Critical.LinearFlow.Meter
