import Critical.SpatialRestartCross

import Critical.AnnulusFrozenObserve
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartUncenteredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartUncenteredSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartUncenteredBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "ε₀" => Real.exp (-16*A)

/-- Before subtraction of the deterministic mean, estimate only the old
pulse and the difference with the previous contact.  The index may
be selected from the observed environment. -/
def OldWitness (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ) (x : UnitTorus) (ρ a₁ a₂ : ℝ) :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F (a₁/2) (a₂/2) (ε₀) ∧ Bound ν₀ 128 Q ((ε₀)/2) ∧
    ∀ᵐ z ∂ν₀, ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖d.oldIntegral hk hi X x z‖ / scaling w A (r₀) X ≤ ‖F (Pieces.project W z)‖ + ‖Q z‖

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem shift_cost {F : Pieces.Tape → ℝ} (h : RawMajor W ρ 128 F (a₁/2) (a₂/2) r₁)
    (hc : 0 ≤ c) (h₁ : c ≤ a₁/2) (h₂ : c ≤ a₂/2) :
    RawMajor W ρ 128 (fun ω => ‖F ω‖ + c) a₁ a₂ r₁ := by
  have he := (Real.norm_of_nonneg hc).le
  have hf : RawMajor W ρ 128 (fun _ => c) (a₁/2) (a₂/2) 0 :=
    RawMajor.single (G:=fun _ => c) (x:=0) measurable_const measurable_const
      (fun _ _ _ => rfl) (Bound.constant (he.trans h₁)) (Bound.constant (he.trans h₂))
      (Bound.constant (by simp))
  simpa only [max_self,two_mul,add_halves,add_zero] using h.norm.add (by decide) hf

theorem old_selected {hk : k ≤ endIndex} {x : UnitTorus}
    (h : d.OldWitness hk X lo x ρ a₁ a₂)
    (h₁ : ‖d.cubeProbe hk x (d.oldMean hk X)‖ / (σ₀) ≤ a₁/2)
    (h₂ : ‖d.cubeProbe hk x (d.oldMean hk X)‖ / (σ₀) ≤ a₂/2) :
    d.Selected hk X lo x ρ a₁ a₂ := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hs : 0 < (σ₀) := hσ
  have hc := div_nonneg (norm_nonneg (d.cubeProbe hk x (d.oldMean hk X))) hs.le
  refine ⟨_,Q,shift_cost hF hc h₁ h₂,hQ,?_⟩
  filter_upwards [hh] with z hz
  obtain ⟨i,hl,hi,hb⟩ := hz
  refine ⟨i,hl,hi,?_⟩
  rw [d.earlier_formula, norm_div,Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hc)]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hs.le).trans ?_
  rw [add_div,add_right_comm _ _ ‖Q z‖]
  exact add_le_add hb le_rfl

def OldWindows (j l lo : ℕ) (u a₁ : ℝ) (X : TangentV) :=
  ∀ k, j-depth θ ≤ k → k ≤ j → ∀ hk : k < endIndex, ∀ x : UnitTorus,
    d.OldWitness hk.le X lo x (sensorRadius s l) a₁ (Real.exp ((u-15)*A))


end Board
end Gauge
end Critical.Shield.Method.Vary
