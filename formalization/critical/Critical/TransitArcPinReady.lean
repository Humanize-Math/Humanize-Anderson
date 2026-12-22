import Critical.TransitArcPinTests

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinReadySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure PinReady (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (M A : ℝ) : Prop where
  safe : Safe d t a M
  small : t ≤ 1
  large : 65536 ≤ A
  smooth : ∃ C : ℝ, 0 ≤ C ∧ pinPrice C ≤ A ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ i j z,
      SmoothAt (modShift (direction i j)) (reaction d t (line a s) z)
        (Real.sqrt t) (C*t)

theorem PinReady.increase (h : PinReady d t a M A) (hh : A ≤ B) :
    PinReady d t a M B := by
  obtain ⟨C,hC,hc,h₀⟩ := h.smooth
  exact ⟨h.safe,h.small,h.large.trans hh,C,hC,hc.trans hh,h₀⟩

theorem PinReady.bound (h : PinReady d t a M A) (hs : s ∈ Ioo (0:ℝ) 1)
    (hB : 0 ≤ B) (hf : PinTests μ d t a P s i j B) :
    (∀ k, Switched i j k → t*|mean μ (tangentEntry d t a P (line a s)) k| ≤ A*B) ∧
    |cosine (mean μ (markedEnergy d t a P s)) i j| ≤ ‖a‖*(2*shellPrice (A*B) (A*B)) := by
  obtain ⟨C,hC,hc,h₀⟩ := h.smooth
  have hh := Ioo_subset_Icc_self hs
  have ha := h.safe.origin.small
  refine ⟨fun _ hk => (hf.low_bound h.safe.origin.positive h.small ha hh hk).trans
    (mul_le_mul_of_nonneg_right h.large hB),?_⟩
  refine (hf.mixed_bound hh h.safe h.small hC (h₀ _ hh _ _)).trans ?_
  rw [mul_assoc ‖a‖,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have hab : 0 ≤ A*B := mul_nonneg (by linarith only [h.large]) hB
  unfold shellPrice
  linarith only [hab,mul_nonneg jetPrice_nonneg hab,mul_le_mul_of_nonneg_right hc hB]

open Shield.Alarm Shield.Alarm.Mass Seed TwoLoop.Return Modes Stay

theorem pin_ready (g : Safe d t a M) (hu : t ≤ 1) (hc : 0 ≤ C) (hk : 0 < κ)
    (hh : ∀ s ∈ Icc (0:ℝ) 1, ∀ z, Rapid (reaction d t (line a s) z) (Real.sqrt t) C κ) :
    PinReady d t a M (max 65536 (pinPrice (C*Real.exp (8*κ)*shellFactor κ))) := by
  have ht := g.origin.positive
  refine ⟨g,hu,le_max_left _ _,_,?_,le_max_right _ _,?_⟩
  · have hs : 0 ≤ shellFactor κ := by
      have h₀ := packing_nonneg κ
      have h₁ := packing_nonneg (κ/2)
      have h₂ := packing_nonneg (κ/2/2)
      unfold shellFactor
      positivity
    positivity
  intro s hs i j z
  have hr := rapid_modulation _ (fun {_ _} hf => hh s hs z hf) hc
    (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr hu) hk (direction_bound i j)
  rwa [Real.sq_sqrt ht.le] at hr

end Critical.LinearFlow.Meter
