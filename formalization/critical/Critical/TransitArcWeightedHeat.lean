import Critical.TransitArcWeightedStack
import Critical.SpatialQuarter

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcWeightedHeatSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {α β γ v₀ : ℝ}

def threeHeat (α β γ : ℝ) (T : Op) : Op :=
  ((α+β+γ:ℝ):ℂ) • T - ((α*β+α*γ+β*γ:ℝ):ℂ) • (T*T) +
    ((α*β*γ:ℝ):ℂ) • (T*T*T)

theorem threeHeat_symm (h : Symmetric T) (α β γ : ℝ) : Symmetric (threeHeat α β γ T) := by
  intro f g
  simp only [threeHeat,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h _ _]

theorem threeHeat_value (h : T e = (v₀:ℂ) • e)
    (hf : α*v₀ = 1 ∨ β*v₀ = 1 ∨ γ*v₀ = 1) : threeHeat α β γ T e = e := by
  have he : (α+β+γ)*v₀ - (α*β+α*γ+β*γ)*(v₀*v₀) + α*β*γ*(v₀*(v₀*v₀)) = 1 := by
    rw [show (α+β+γ)*v₀ - (α*β+α*γ+β*γ)*(v₀*v₀) + α*β*γ*(v₀*(v₀*v₀)) =
      1-(1-α*v₀)*(1-β*v₀)*(1-γ*v₀) by ring]
    rcases hf with he|he|he <;> simp [he]
  simp only [threeHeat,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,h,map_smul,smul_smul,
    ← sub_smul,← add_smul,← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_add]
  rw [he,Complex.ofReal_one,one_smul]

open RealAxis

def heatRefund (d : HeatSymbol) (r : ℝ) (k : I) := (freeHeatSymbol r (d.ω k))⁻¹

def threeFilter (d : HeatSymbol) (r : ℝ) (k : I) :=
  threeHeat (heatRefund d r 0) (heatRefund d r k) (heatRefund d r (-k)) (heat d r)

theorem threeFilter_symmetric (d : HeatSymbol) (r : ℝ) (k : I) :
    Symmetric (threeFilter d r k) :=
  threeHeat_symm (Shield.Spatial.heat_symm d r) _ _ _

theorem threeFilter_preserves (d : HeatSymbol) (hr : 0 < w) (k : I) :
    PreservesThree (threeFilter d w k) k := by
  have hm (j : I) : heat d w (mode j) = (freeHeatSymbol w (d.ω j):ℂ) • mode j := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext l
    rw [heat_repr d hr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : l = j
    · rw [h]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
        (torusOperatorMode_orthonormal 1).inner_eq_zero h,mul_zero,mul_zero]
  have he (j : I) : heatRefund d w j * freeHeatSymbol w (d.ω j) = 1 :=
    inv_mul_cancel₀ (freeHeatSymbol_pos _ _).ne'
  exact ⟨threeHeat_value (hm 0) (Or.inl (he _)),threeHeat_value (hm k) (Or.inr (Or.inl (he _))),
    threeHeat_value (hm (-k)) (Or.inr (Or.inr (he _)))⟩

end Critical.LinearFlow.Meter
