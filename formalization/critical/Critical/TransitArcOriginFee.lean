import Critical.TransitArcOriginWindow
import Critical.TransitArcOriginForce
import Critical.TransitArcOriginAdjusted

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginFeeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcOriginFeeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def GapAt (hj : j < s.grid.k) (v : Input) (σ b C γ : ℝ) : Prop :=
  ∃ (U V : (ℕ → Ω) → Op) (p : Shot.MotionData s U) (q₁ : Shot.MotionData s V)
    (c d : ℝ),
    p.Transports (h.contact hj.le (s.grid.arc_right j)).G ∧
    q₁.Transports (h.contact hj (s.grid.arc_left (j+1))).G ∧
    SparseGap ν₀ (h.adjustedForm U c hj.le (s.grid.arc_right j) v)
      (h.adjustedForm V d hj (s.grid.arc_left (j+1)) v) (radiusTime (τ₀)) A σ b C γ

include hw in
theorem switch_total {i : ℕ} (X : Bloc) (hj : j ≤ s.grid.k) (hn : 1 ≤ N) (hl : N ≤ A)
    (hσ : 0 ≤ σ) (he : JumpWindow A b C γ q.setup.loss.K K)
    (hg : ∀ l ∈ Ico i j, ∀ h₀ : l < s.grid.k, h.GapAt h₀ (forward t x.2.1 X) σ b C γ) :
    Cubic.jumps s.grid.logPoint (h.kineticTrace t X) i j ≤ driftScale N σ := by
  let L₀ := jumpLimit K A b σ
  have hh : 0 ≤ L₀ := by
    have hc := zero_le_one.trans (he.cells zero_lt_one le_rfl).one
    unfold L₀ jumpLimit
    positivity
  have hp := zero_lt_one.trans_le hn
  have hx : 1 ≤ root N := Real.one_le_rpow hn (by norm_num)
  have hy : root N^2 ≤ A :=
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 100)).trans ((hundred hp).le.trans hl)
  have hr := zero_lt_one.trans_le hx
  have hcount : ((Finset.Ico i j).card:ℝ) ≤ q.setup.loss.K*A := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj)).trans s.grid.count
  refine le_trans (b:=∑ _l ∈ Finset.Ico i j, L₀) (Finset.sum_le_sum ?_) ?_
  · intro l hh'
    have h₀ := Finset.mem_Ico.mp hh'
    have hj' := h₀.2.trans_le hj
    obtain ⟨U,V,p,q₁,c,d,h₁,h₂,hgap⟩ := hg l h₀ hj'
    refine (h.switch_estimate hw hj' t X).trans ?_
    rw [h.switch_adjusted hw hj' _ c d h₁ h₂]
    exact he.switch (Alarm.Mass.pos _) (by rw [jump_clock hj'];exact s.grid.unit _ hj') hσ hgap
  rw [Finset.sum_const,nsmul_eq_mul,driftScale,le_div_iff₀ (pow_pos hr 2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hcount hh) hy (sq_nonneg _)
    (mul_nonneg ((Nat.cast_nonneg _).trans hcount) hh)).trans (he.fee hσ)

end Room
end Gauge
end Critical.Shield.Method.Vary
