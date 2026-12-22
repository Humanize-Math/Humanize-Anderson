import Critical.TransitArcRawChord

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

variable {n : ℕ} {Y F : ℝ → Modes.Sample (ℕ → Ω)}

local notation "Input" => ℝ × State × State
variable {w v₀ : Input} {α : ℕ → ℝ} {a₁ a₂ : ℕ → Input} {S : Set (ℕ → Ω)}
open Tangent

variable {v₁ : State}

theorem Line.raw_deriv (hf : g.Line b r l) (hd : HasDerivAt (fun t => kinetic (b t)) (σ • L) r) :
    HasDerivAt b (deriv (fun t => (b t).1) r,l,σ • L) r :=
  hf.mass.hasDerivAt.prodMk (hf.smooth.prodMk hd)

theorem Room.raw_grid_field (h : g.Room (-M,x,0)) (n : ℕ) (z : ℕ → Ω) :
    (g.gridPhase n x).V z = g.potentialAt n (-M,x,0) z := by
  rw [h.gridPhase_eq,h.potential]
  rfl

theorem Room.raw_field_limit (h : g.Room (-M,b r,0)) (hw : ∀ᶠ u in 𝓝 (-M,b r,(0:State)), g.Room u)
    (hj : n ≤ g.grid.k) (hg : ∀ᵐ z ∂(law₀).restrict S, h.good n z)
    (hf : HasDerivAt b v₁ r) (ht : Tendsto α atTop (𝓝[≠] 0))
    (h₁ : ∀ i, g.Room (-M,b (r+α i),0)) :
    ∀ᵐ z ∂(law₀).restrict S, Tendsto (fun i => (α i)⁻¹ •
      ((g.gridPhase n (b (r+α i))).V z - (g.gridPhase n (b r)).V z)) atTop
      (𝓝 (h.jet (0,v₁,0) g.surface n z)) := by
  have he : HasDerivAt (fun u => (-M,b u,(0:State))) (0,v₁,0) r :=
    (hasDerivAt_const _ _).prodMk (hf.prodMk (hasDerivAt_const _ _))
  have hp := raw_curve_chord he ht
  filter_upwards [h.raw_chord_limit hw hj hg h₁ (fun _ => h) hp] with z hz
  simp_rw [fun i => (h₁ i).raw_grid_field n z,h.raw_grid_field n z]
  exact hz

theorem Room.raw_clean (h : g.Room w) (hk : k ≤ g.grid.k) (hn : n ≤ k) :
    ∀ᵐ z ∂(law₀).restrict (h.safe k), h.good n z := by
  filter_upwards [ae_restrict_mem (h.safe_meas hk)] with z hz
  have hc := h.safe_good hz
  exact ⟨hc.1,fun i hi => hc.2 i (hi.trans_le hn)⟩

end Gauge
end Critical.Shield.Method.Vary
