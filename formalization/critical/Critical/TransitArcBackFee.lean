import Critical.TransitArcBackGap
import Critical.TransitArcOriginFee

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackFeeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcBackFeeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)}



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)



variable {γ t : ℝ}

include hw in
theorem signal_total {i : ℕ} (X : Bloc) (hj : j ≤ s.grid.k) (hn : 1 ≤ N) (hl : N ≤ A)
    (hσ : 0 ≤ σ) (he : JumpWindow A b C γ q.setup.loss.K K)
    (hg : ∀ l ∈ Ico i j, ∀ h₀ : l < s.grid.k, h.GapAt h₀ (forward t x.2.1 X) σ b C γ) :
    Cubic.Feed.fees s.grid.logPoint (h.massSignal t X) i j ≤ σ/N := by
  let L₀ := jumpLimit K A b σ
  have hh : 0 ≤ L₀ := by
    have hc := zero_le_one.trans (he.cells zero_lt_one le_rfl).one
    unfold L₀ jumpLimit
    positivity
  have hp := zero_lt_one.trans_le hn
  have hcount : ((Finset.Ico i j).card:ℝ) ≤ q.setup.loss.K*A := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj)).trans s.grid.count
  refine le_trans (b:=∑ _l ∈ Finset.Ico i j, L₀) (Finset.sum_le_sum ?_) ?_
  · intro l hh'
    have h₀ := Finset.mem_Ico.mp hh'
    have hj' := h₀.2.trans_le hj
    obtain ⟨U,V,p,q₁,c,d,h₁,h₂,hgap⟩ := hg l h₀ hj'
    refine (h.signal_estimate hw hj' t X).trans ?_
    rw [h.switch_adjusted hw hj' _ c d h₁ h₂]
    exact he.switch (Alarm.Mass.pos _) (by rw [jump_clock hj'];exact s.grid.unit _ hj') hσ hgap
  rw [Finset.sum_const,nsmul_eq_mul,le_div_iff₀ hp]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hcount hh) hl hp.le
    (mul_nonneg ((Nat.cast_nonneg _).trans hcount) hh)).trans (he.fee hσ)

end Room
end Gauge
end Critical.Shield.Method.Vary
