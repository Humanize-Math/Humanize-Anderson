import Critical.TransitArcVisitField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitSweepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 128000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


variable {a₀ : State} {c : ℝ}



open Tangent Tangent.Match Tangent.Radii
open Critical.Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {g : Gauge W φ m B A} {θ K₀ K₁ K₂ : ℝ} {k : ℕ}
    {X : Tangent.Match.Velocity MatrixData}
local notation "rad" => Tangent.Radii.radius M A θ

theorem sweep_allowed (b : Board g w M θ E)
    (hreg : Regime C M θ) (hk : k ≤ Tangent.Radii.count M A θ)
    (hready : VisitReady W φ m B J V γ κ M C c)
    (hcover : Covered W φ m B J V M) (hactive : ActiveCenter W φ m B J V M n w)
    (hn : ⌊A⌋₊ = n) (ha : A = max M (n:ℝ)) (hP : w ∈ Plate d.s.β J A)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hx : X.1 = 1)
    (hv : ‖direction (reverseVelocity (rad 0) w.2.1.2.1 X)‖ ≤ Real.exp (8*A)) (hkin : ‖kinetic (reverseVelocity (rad 0) w.2.1.2.1 X)‖ ≤ A^2)
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    (hc : b.charge hk X ≤ 4*(1+C)*Real.exp (-6*A/25))
    (hctrl : b.UnderControl c) (hstage : Board.SweepStages g K₀ K₁ K₂ c)
    (hs : b.SweepRuns hk X J V n K₀ K₁ K₂) :
    ∀ᶠ u in 𝓝[Trajectory.stateBox n] w, (reverseVelocity (rad 0) w.2.1.2.1 X) ∈ HarmonicAllowed W φ m B J V γ M κ n u := by
  refine hready.allowed hcover hactive hn ha b.room hv hkin ?_
  have hM : M ≤ A := (le_max_left _ _).trans ha.ge
  obtain ⟨_,hT,hf⟩ := hready.surface A hM g
  have hfl := hs.filtered hreg hf.middle hstage hP.1 hg hctrl hx hv hlo hhi
  have hcell : b.CellsTo hk X g V :=
    (hfl.assign hready.positive hn hP hf hctrl hx hv hlo hhi hc).1
  intro y p hy hy' hs' hex hl
  exact b.cells_fixed hreg hk (Prefix.refl g) hx hv hlo hhi b.small
    (hready.absorb A hM _ hc) (hready.relay A hM) hcell b.room p hy hs'
    b.room.self_of_nhds hex hT hP hy' hs' hl


end Batch
end Critical.Shield.Method.Vary
