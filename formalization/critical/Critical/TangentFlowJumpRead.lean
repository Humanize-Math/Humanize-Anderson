import Critical.TangentFlowJumpDensity

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpReadTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
variable (h : s.Room w)
local notation "a₀" => Readout.reference h.data
local notation "ν" => (volume : Measure UnitTorus)

def outWave (j : ℕ) (z : ℕ → Ω) (i : I) :=
  Cubic.wave (a₀) (h.fixedField (j+1)) (s.grid.logPoint (j+1)) z (e i)

def inPush (j : ℕ) (v : Input) (z : ℕ → Ω) (i : I) :=
  Cubic.pushed (a₀) (h.fixedField j) (s.grid.logPoint (j+1)) v.2.1 (h.tangentJet j z v) z i

def outPush (j : ℕ) (v : Input) (z : ℕ → Ω) (i : I) :=
  Cubic.pushed (a₀) (h.fixedField (j+1)) (s.grid.logPoint (j+1)) v.2.1
    (h.tangentJet (j+1) z v).adjoint z i

def valueDensity (j : ℕ) (z : ℕ → Ω) (i k : I) (x : UnitTorus) :=
  -s.inserted j (h.mask j z) (h.outWave j z i) (h.inWave j z k) x

def markDensity (j : ℕ) (v : Input) (z : ℕ → Ω) (i k : I) (x : UnitTorus) :=
  -s.inserted j (h.mask j z) (h.outWave j z i) (h.inPush j v z k) x -
    s.inserted j (h.mask j z) (h.outPush j v z i) (h.inWave j z k) x -
    s.inserted j (h.maskRate j z v (h.jet v s.surface j z)) (h.outWave j z i) (h.inWave j z k) x

theorem density_silent (j : ℕ) (v : Input) (z : ℕ → Ω) (i k : I) (x : UnitTorus)
    (hx : h.mask j z x = 0) :
    h.valueDensity j z i k x = 0 ∧ h.markDensity j v z i k x = 0 := by
  simp only [valueDensity,markDensity,s.inserted_zero j _ _ _ hx,
    s.inserted_zero j _ _ _ (h.inactive_rate j z v _ x hx),neg_zero,sub_zero,and_self]

theorem valueDensity_integrable (j : ℕ) (z : ℕ → Ω) (i k : I) :
    Integrable (h.valueDensity j z i k) ν :=
  (s.inserted_integrable j _ _ _).neg

theorem markDensity_integrable (j : ℕ) (v : Input) (z : ℕ → Ω) (i k : I) :
    Integrable (h.markDensity j v z i k) ν :=
  ((s.inserted_integrable j _ _ _).neg.sub (s.inserted_integrable j _ _ _)).sub
    (s.inserted_integrable j _ _ _)

theorem read_value (j : ℕ) (v : Input) (z : ℕ → Ω) (i k : I) :
    (h.jumpInsertion j v i k).value z = ∫ x, h.valueDensity j z i k x ∂ν := by
  unfold jumpInsertion Cubic.jumpSlot valueDensity
  simp only [integral_neg,s.inserted_value,h.jump_value]
  rfl

private theorem minus_three {f g l : UnitTorus → ℂ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hl : Integrable l ν) :
    (∫ x, -f x - g x - l x ∂ν) =
      -(∫ x, f x ∂ν) - (∫ x, g x ∂ν) - (∫ x, l x ∂ν) := by
  change (∫ x, (-f-g) x - l x ∂ν) = _
  rw [integral_sub (hf.neg.sub hg) hl]
  change (∫ x, (-f) x - g x ∂ν) - _ = _
  rw [integral_sub hf.neg hg]
  simp [integral_neg]

theorem read_mark (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k) (v : Input)
    (i k : I) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe (j+1) → (h.jumpInsertion j v i k).tangent z =
      ∫ x, h.markDensity j v z i k x ∂ν := by
  filter_upwards [h.jump_mark hw hj v] with z hz
  intro hf
  unfold jumpInsertion Cubic.jumpSlot markDensity
  rw [minus_three (s.inserted_integrable j _ _ _) (s.inserted_integrable j _ _ _)
    (s.inserted_integrable j _ _ _)]
  simp only [integral_neg,s.inserted_value,Set.indicator_of_mem hf,
    Set.indicator_of_not_mem (show z ∉ h.safe j \ h.safe (j+1) from fun he => he.2 hf),
    sub_zero,Cubic.markChange,h.jump_value,jetAt,hz hf]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
