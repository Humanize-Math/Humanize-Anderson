import Critical.TransitArcLegTransfer
import Critical.TransitArcPinNull

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegMotionSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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




open Trajectory.Body
local instance arcLegMotionOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {x : Coordinates.Kinetic}
local notation "I" => Grid 4


variable {y : Coordinates.Kinetic} {M M' : ℝ} {Y U : (ℕ → Ω) → Op}

theorem Secure.switch_motion (h : Secure d t a M) (g : Secure d t y M')
    (x : Coordinates.Kinetic) (Q : (ℕ → Ω) → Op) (z : ℕ → Ω) :
    moved d t a (moved d t x Q a) y z = moved d t x Q y z := by
  let V := screen t y-screen t x
  let U := screen t a-screen t x
  have he : V-U = screen t y-screen t a := sub_sub_sub_cancel_right _ _ _
  have he' : U-V = screen t a-screen t y := sub_sub_sub_cancel_right _ _ _
  have hf : reaction d t a z-reaction d t y z =
      reaction d t a z*(V-U)*reaction d t y z := by
    rw [he]
    exact resolvent_sub (h.solve z).1 (g.solve z).1
  have hg : reaction d t y z-reaction d t a z =
      reaction d t y z*(U-V)*reaction d t a z := by
    rw [he']
    exact resolvent_sub (g.solve z).1 (h.solve z).1
  have hh := transport_trans hf hg (Q z)
  rw [he] at hh
  exact hh.symm

theorem Safe.switch_pin (h : Safe d t a M) (hs : s ∈ Icc (0:ℝ) 1)
    (x : Coordinates.Kinetic) (Y U : (ℕ → Ω) → Op) :
    pinChange d t a (moved d t x Y a) s (moved d t x U (line a s)) =
      moved d t x (Y+U) (line a s) := by
  funext z
  rw [pinChange,h.origin.switch_motion (h s hs) x Y z]
  simp only [moved,transport,Pi.add_apply,mul_add,add_mul]

theorem switch_kernel (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512)
    (h₁ : KernelRowData W p hr (switchedColumn d ht hx ha) (K*(t*η⁻¹)) D κ)
    (h₂ : KernelRowData W p hr (fun z => stripJet flatLeg t a L*switchedColumn d ht hx ha z)
      (K*(‖L‖*η⁻¹)) D κ) :
    CenteredKernel W p hr d a L η K D κ :=
  ⟨_,switched_constant ht hx ha,h₁,h₂⟩

end Critical.LinearFlow.Meter
