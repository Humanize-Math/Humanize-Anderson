import Critical.SpatialRestartOrbitInput
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}

open Tangent.Origin (root)

structure SafeOrbitSite (g : Gauge W φ m B M) (b : ℝ → State) (r l y N σ J R C : ℝ)
    (L : Coordinates.Kinetic) : Prop where
  lower : N ≤ M
  upper : M ≤ 2*N
  start : -M/100 ≤ y
  stop : y ≤ -(2*β)*M
  interior : MeanPath.Interior (g.sample (b r)) P R (terminalValue (g.sample (b r)) P)
  safe : Trajectory.Body.Safe β J M (b r)
  free : g.FreeLevel (b r)
  regular : g.Line b r l
  positive : 0 < σ
  unit : ‖L‖ ≤ 1
  mass : cellMassSpeed M N J σ b r
  slope : |σ⁻¹*l| ≤ 800/Real.sqrt N
  small : ‖kinetic (b r)‖ ≤ Meter.radius
  size : ‖kinetic (b r)‖ ≤ 1/root N^50
  terminal : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ)
  scale_le_one : σ ≤ 1

def SafeOrbitSupply (g : Gauge W φ m B M) (y N J R C ξ C₁ α₁ f₀ K₀ A₀ : ℝ) : Prop :=
  ∀ {b : ℝ → State} {r l σ : ℝ} {L : Coordinates.Kinetic},
    g.SafeOrbitSite b r l y N σ J R C L →
    ∀ {a : Coordinates.Kinetic} {Q : (ℕ → Ω) → UnitTorusOperator}
      (h : g.Room (-M,b r,0)), r ∈ Ioo (0:ℝ) 1 →
      (∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024) → ‖a‖ ≤ β/2048 →
      HasDerivAt (fun t => kinetic (b t)) (σ • L) r →
      (∀ᵐ z ∂law₀, HasDerivAt (fun u =>
        Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (τ (-y)) a z) (Q z) r) →
      Meter.KernelReader W Q → Meter.Mark Q →
      Nonempty (Room.OrbitBundle g (g.grid.firstFace y) (b r) (τ (-y)) (kinetic (b r))
        (Meter.moved (g.gridPhase (g.grid.firstFace y) (b r)) (τ (-y)) a Q (kinetic (b r)))
        N ξ σ C₁ α₁) ∧ h.RotatingArc (arcDirection b r l (σ • L)) L y N σ f₀ C₁ K₀ A₀

theorem safe_kinetic_size (hN : 0 < N) (h : N ≤ M) (hx : Trajectory.Body.Safe β J M x) :
    ‖kinetic x‖ ≤ 1/root N^50 := by
  have hp : 0 < root N := by unfold Tangent.Origin.root; positivity
  have he : Real.sqrt N = root N^50 := by
    have hu : (root N^50)^2 = N := by rw [← pow_mul]; exact Tangent.Origin.hundred hN
    exact (congrArg Real.sqrt hu.symm).trans (Real.sqrt_sq (by positivity))
  rw [← he]
  exact hx.small.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN) (Real.sqrt_le_sqrt h))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem OrbitSite.toSafe (h : g.OrbitSite b r l y N σ J R C L) :
    g.SafeOrbitSite b r l y N σ J R C L := by
  have hp : 0 < N := by linarith only [g.pos,h.upper]
  exact ⟨h.lower,h.upper,h.start,h.stop,⟨h.interior.trusted,rfl,h.interior.bound⟩,
    h.safe,h.free,h.regular,h.positive,
    h.unit,h.mass,h.slope,h.small,safe_kinetic_size hp h.lower h.safe,h.terminal,h.scale_le_one⟩

#print axioms safe_kinetic_size
end Gauge

namespace Batch
variable [StandardBorelSpace Ω] [Nonempty Ω] {γ : ℝ} {a : Plan γ}

def SafeAdaptiveWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method a.setup)
    (B R ξ : ℝ) : Prop :=
  ∀ᶠ J in atTop, ∀ C ≥ (0:ℝ), ∀ β₀ > (0:ℝ),
    ∃ C₁ α₁ f K₀ : ℝ, 0 < f ∧ f ≤ γ/32 ∧ 2 ≤ C₁ ∧ 0 < α₁ ∧ α₁ ≤ β₀ ∧ 1 ≤ K₀ ∧
      ∀ᶠ N in atTop, ∀ {M : ℝ}, N ≤ M → M ≤ 2*N → ∀ g : Gauge W φ m B M, ∀ {y : ℝ},
      -M/100 ≤ y → y ≤ -(2*γ)*M → g.SafeOrbitSupply y N J R C ξ C₁ (α₁/N^(ξ/100000)) f K₀ 106

end Batch
end Critical.Shield.Method.Vary
