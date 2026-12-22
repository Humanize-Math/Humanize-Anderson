import Critical.TransitArcShiftedMotion

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcStepEntrySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcStepEntryOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed

def measuredSlope (b : ℝ → Modes.Sample Ω) (r t : ℝ) (a L : Coordinates.Kinetic)
    (σ h : ℝ) (z : Ω) :=
  h⁻¹*(ordinary (b (shiftBy r σ h)) t (a + h • L) 0 z - ordinary (b r) t a 0 z)

theorem shift_price (t h : ℝ) (a L : Coordinates.Kinetic) :
    refSum t (a+h • L) 0 = refSum t a 0 := by
  simp only [refSum,refShift,symbol_add,symbol_zero,mul_zero,add_zero]

theorem measuredSlope_eq (b : ℝ → Modes.Sample Ω) (r t : ℝ) (a L : Coordinates.Kinetic)
    (σ h : ℝ) (z : Ω) :
    measuredSlope b r t a L σ h z = differential (torusOperatorMode 1 0) (refSum t a 0)
      (h⁻¹ • (stepped b r t a L σ h z - reaction (b r) t a z)) := by
  simp only [measuredSlope,ordinary,shift_price,diagonal,differential,entry,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,ContinuousLinearMap.sub_apply,inner_sub_right,
    Complex.sub_re,stepped]
  ring

theorem measuredSlope_limit (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (h₁ : ∀ᶠ u in 𝓝 r, Secure (b u) t a M)
    (h₂ : ∀ᶠ h in 𝓝[>] (0:ℝ), Secure (b (shiftBy r σ h)) t (a + h • L) M)
    (hp : HasDerivAt (fun u => reaction (b u) t a z) (P z) r) :
    Tendsto (fun h => measuredSlope b r t a L σ h z) (𝓝[>] 0)
      (𝓝 (observed (b r) t a L P σ z)) := by
  simp only [measuredSlope_eq,differential,observed]
  exact ((entry_cont _).continuousAt.tendsto.comp
    (step_motion ht ha hl h₁ h₂ hp)).const_mul _

def insertionSlope (p : Cover ρ) (b f : ℝ → Modes.Sample Ω) (r t : ℝ)
    (a L : Coordinates.Kinetic) (σ h : ℝ) (i : Fin p.n) (z : Ω) :=
  h⁻¹*(tile p b f (shiftBy r σ h) t (a+h • L) i z - tile p b f r t a i z)

variable {p : Cover ρ}

theorem insertionSlope_off {i : Fin p.n} (h₀ : Clear p b f i z r)
    (h₁ : Clear p b f i z (shiftBy r σ h)) :
    insertionSlope p b f r t a L σ h i z = 0 := by
  rw [insertionSlope,tile_off p h₁,tile_off p h₀,sub_zero,mul_zero]

theorem insertionSlope_sum (hw : 0 < ρ)
    (h₀ : Secure (b r) t a M) (h₁ : Secure (f r) t a H)
    (h₂ : Secure (b (shiftBy r σ h)) t (a+h • L) M)
    (h₃ : Secure (f (shiftBy r σ h)) t (a+h • L) H)
    (he : (b r).ref.D = (f r).ref.D)
    (he' : (b (shiftBy r σ h)).ref.D = (f (shiftBy r σ h)).ref.D)
    (p : Cover ρ) (z : Ω) :
    measuredSlope f r t a L σ h z - measuredSlope b r t a L σ h z =
      ρ^2 * ∑ i, insertionSlope p b f r t a L σ h i z := by
  have hh {x : ℝ} {a : Coordinates.Kinetic} (hb : Secure (b x) t a M)
      (hf : Secure (f x) t a H) (h : (b x).ref.D = (f x).ref.D) :
      ordinary (f x) t a 0 z - ordinary (b x) t a 0 z = ρ^2 * ∑ i, tile p b f x t a i z :=
    (unmarked (difference hb hf h z) (hf.symmetric z) _ _).trans (pair_sum p hw z)
  simp only [measuredSlope,insertionSlope,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [← mul_sub,sub_sub_sub_comm,hh h₂ h₃ he',hh h₀ h₁ he]
  ring

end Drop
end Critical.LinearFlow.Meter
