import Critical.TransitArcFirstOperator
import Critical.TransitArcSpreadLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcSecantInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

theorem first_secant_limit (z : ℕ → Ω)
    (he : ∀ᶠ u in 𝓝 r, Inside N (b u) ∧ Meter.Frame (s.gridPhase 0 (b u)) (kinetic (b u)) ∧
      Meter.Secure (s.gridPhase 0 (b u)) (s.grid.t 0) a Hs)
    (hc : DifferentiableAt ℝ (fun u => (b u).1) r)
    (hd : HasDerivAt (fun u => s.clamp (b u) z) (s.clampMark b r z) r)
    (hr : HasDerivAt (fun u => Meter.reaction (s.gridPhase 0 (b u))
      (s.grid.t 0) a z) (pulse₀ z) r) (L : Coordinates.Kinetic) (σ : ℝ) :
    Tendsto (fun u => (localEntry (s.firstSecant a L b σ r u) unitVector unitVector z).re)
      (𝓝[≠] r) (𝓝 (s.firstMark a L b σ r z)) := by
  let d := s.gridPhase 0 (b r)
  have ho : HasDerivAt (fun u => Meter.ordinary (s.gridPhase 0 (b u)) (s.grid.t 0) a 0 z)
      (Meter.tangentEntry d (s.grid.t 0) a pulse₀ a 0 z) r := by
    rw [Meter.tangentEntry,Meter.moved_self]
    exact ((Meter.entry_deriv unitVector hr).const_mul ((Meter.refSum (s.grid.t 0) a 0)^2)).sub_const _
  have hh : HasDerivAt (fun u => s.firstSquare a (b u) z)
      (Meter.tangentEntry d (s.grid.t 0) a pulse₀ a 0 z - s.clampMark b r z +
        deriv (fun u => (b u).1) r) r := by
    refine ((ho.sub hd).add (hc.hasDerivAt.sub_const 1)).congr_of_eventuallyEq ?_
    filter_upwards [he] with u hu
    rw [s.first_expansion hu.1 hu.2.1 hu.2.2 z]
    ring
  rw [firstMark,hh.deriv]
  simp_rw [s.first_secant_entry he.self_of_nhds.2.1 he.self_of_nhds.2.2]
  exact ((hasDerivAt_iff_tendsto_slope.mp hh).const_mul σ⁻¹).sub_const _

theorem first_secant_spread {U : ℝ} {θ : ℕ → ℝ} (ht : Tendsto θ atTop (𝓝[≠] r))
    (hf : s.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1)
    (he : ∀ᶠ u in 𝓝 r, Meter.Frame (s.gridPhase 0 (b u)) (kinetic (b u)) ∧
      Meter.Secure (s.gridPhase 0 (b u)) (s.grid.t 0) a Hs)
    (hz : ∀ᵐ z ∂law₀, HasDerivAt (fun u => Meter.reaction (s.gridPhase 0 (b u))
      (s.grid.t 0) a z) (pulse₀ z) r)
    (ht' : ∀ n, firstSpread law₀
      (fun z => (localEntry (s.firstSecant a L b σ r (θ n)) unitVector unitVector z).re) C U) :
    firstSpread law₀ (s.firstMark a L b σ r) C U := by
  have hh : ∀ᶠ u in 𝓝 r, Inside N (b u) :=
    (show ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 from Icc_mem_nhds hr.1 hr.2).mono hf.domain
  refine firstSpread.limit ht' ?_
  filter_upwards [hf.clamp,hz] with z h₁ h₂
  exact (s.first_secant_limit z (hh.and he) hf.mass h₁ h₂ L σ).comp ht

end Gauge
end Critical.Shield.Method.Vary
