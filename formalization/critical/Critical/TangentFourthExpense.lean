import Critical.TangentFourthThree

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthExpenseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthExpenseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

structure FirstThree (X : Bloc →ₗ[ℝ] (I → ℝ)) (σ g α t : ℝ) : Prop where
  positive : 0 < σ
  strength : 0 < g
  large : 40960 ≤ t
  clock : Estimate (X (1,0,0,0)) (σ^2*(t^(-104:ℤ)+α))
  mass : Estimate (X (0,1,0,0)) (σ^2*t^(-20:ℤ))
  noise : Estimate (X (0,0,g,0)) (σ^2*(1/50))

theorem Flight.three (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t) (hr : p.liftRows h σ t)
    (hu : p.Signal h σ t d₀.up) (hd : p.Signal h σ t d₀.down)
    (hf : p.Signal h σ t φ) (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0)
    (hs : Estimate (shifted φ h.data.i.ε (c₀).S h.data.G) (b*σ^2))
    (hl : Estimate (mode φ h.data.i.ε (c₀).S h.data.G (w.2.1.2.1) 0) (σ^2*a))
    (ht : 40960 ≤ t) (hj : 20480*(|d₀.a|+|d₀.b|+1) ≤ t) (hb : 0 ≤ b) (hb' : b ≤ t)
    (hg : 0 < w.2.1.2.1) (ho : Scale t (-49) (w.2.1.2.1)) (hi : 1 ≤ 2*(w.2.1.2.1)*t^50) :
    FirstThree (p.pairedSymbol h hw σ) σ (w.2.1.2.1) a t := by
  refine ⟨f.room,hg,ht,?_,?_,?_⟩
  · have hh := (r.time_symbol hw f hu hd hm).add hl
    rw [sub_add_cancel,← mul_add] at hh
    refine hh.weaken (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (sq_nonneg _))
    exact time_cheap ho.big hj
  · exact (r.mass_symbol hw f hr).weaken
      (mul_le_mul_of_nonneg_left (mass_cheap ht) (sq_nonneg _))
  · exact (r.noise_symbol hw f hf hm hg hs).weaken
      (mul_le_mul_of_nonneg_left (noise_cheap ht hg ho hi hb hb') (sq_nonneg _))

variable {X : Bloc →ₗ[ℝ] (I → ℝ)} {α : ℝ}

theorem FirstThree.matching (r : FirstThree X σ g α t) (a b : ℝ) :
    Estimate (X (1,a,b,0))
      (σ^2*(t^(-104:ℤ)+α+|a| * t^(-20:ℤ)+|b/g| * (1/50))) := by
  have he : (1,a,b,0) = (1,0,0,0) + a • (0,1,0,0) + (b/g) • ((0,0,g,0) : Bloc) := by
    simp [Prod.smul_mk,r.strength.ne']
  rw [he,map_add,map_add,map_smul,map_smul]
  exact ((r.clock.add (r.mass.scale a)).add (r.noise.scale (b/g))).weaken (le_of_eq (by ring))

def firstFourth (X : Bloc →ₗ[ℝ] (I → ℝ)) (σ : ℝ) (x : Bloc) : ℝ :=
  TwoLoop.Return.Difference.Fourth.limit (σ^2) (X x)

theorem firstFourth_le {x : Bloc} (hs : 0 < σ) (h : Estimate (X x) (σ^2*K)) :
    firstFourth X σ x ≤ K := by
  unfold firstFourth TwoLoop.Return.Difference.Fourth.limit
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact h.upper

theorem FirstThree.cost (r : FirstThree X σ g α t)
    (u : ∀ v, ∃ d, Estimate (X (0,0,0,v)) d) : InitialCost (firstFourth X σ) := by
  refine Fourth.initial_cost (p := X) ?_ (sq_pos_of_pos r.positive)
  rintro ⟨a,b,c,v⟩
  obtain ⟨d,hd⟩ := u v
  have he : (a,b,c,v) = a • (1,0,0,0) + b • (0,1,0,0) +
      (c/g) • (0,0,g,0) + ((0,0,0,v) : Bloc) := by
    simp [Prod.smul_mk,r.strength.ne']
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  exact ⟨_,(((r.clock.scale a).add (r.mass.scale b)).add (r.noise.scale (c/g))).add hd⟩
end Shot
end Gauge
end Critical.Shield.Method.Vary
