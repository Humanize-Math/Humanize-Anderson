import Critical.AnnulusFrozenPatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)


private theorem absorb_edge {A c ε H : ℝ} (ha : 4 ≤ A) (he : 0 < ε)
    (ht : (c+17)/ε ≤ A) (hH : 0 ≤ H) :
    Real.exp (-(ε*A^2)) * ((Real.exp (c*A)*H + Real.exp (c*A)*H) +
      (Real.exp (c*A)*H + Real.exp (c*A)*H)) ≤ Real.exp (-(16:ℝ)*A)*H := by
  have hh : 4 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hi : 0 < A := by linarith only [ha]
  refine le_trans (b:=(4 * (Real.exp (-(ε*A^2))*Real.exp (c*A)))*H) (le_of_eq (by ring)) ?_
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_) hH
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) hi.le]

theorem frozen_far (hj : j < endIndex) (hr : Regime C N θ)
    (hh : d.FrozenHigh X 256 H c) (he : 0 < ε) (ht : (c+17)/ε ≤ A) :
    Even.Capped ν₀ 128 (fun z => d.frozenSpent hj z X * Real.exp (-(ε*A^2)))
      (Real.exp (-(16:ℝ)*A)*H) := by
  have hk := (s.scheduled d.fit d.small hj).bound
  have hl := d.level_le hj (Nat.le_succ j) hr
  have hc := d.frozen_higher_coarse (k:=j+1) (i:=level s N θ j) hj hk hh le_rfl
  obtain ⟨Y,hY,hy⟩ := hc _ (Finset.mem_Icc.mpr ⟨hl,le_rfl⟩)
  obtain ⟨Z,hZ,hz⟩ := hc _ (Finset.mem_Icc.mpr ⟨le_rfl,hl⟩)
  let a := Real.exp (-(ε*A^2))
  have ha : 0 < a := Real.exp_pos _
  have hx := (hY.add hZ (by decide)).scale a
  rw [Real.norm_of_nonneg ha.le] at hx
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
  refine ⟨_,hx.mono (absorb_edge (by linarith only [s.large]) he ht hH),?_⟩
  have hσ : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [hy,hz] with z h₁ h₂
  have hp : 0 ≤ d.frozenSpent hj z X := norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hp (Real.exp_pos _).le),mul_comm,frozenSpent]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ha.le
  have ho (T : UnitTorusOperator) : ‖-(σ₀) • T‖ = (σ₀)*‖T‖ := by
    rw [_root_.norm_smul (-(σ₀)) T,norm_neg,Real.norm_of_nonneg hσ.le]
  rw [frozenForce,frozenForce,ho,ho]
  exact add_le_add h₁ h₂

end Board
end Gauge
end Critical.Shield.Method.Vary
