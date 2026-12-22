import Critical.TransitArcShiftedLocal
import Critical.TransitArcDropSites

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace GridDrop
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}

  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

open Meter.Drop

variable {ρ : ℝ} {cells : Cover ρ} {ι : Cutoff} {n : ℕ} {τ : ℝ}
  {grid : Mesh q.setup N τ}

variable {d : Budget ρ} {X : Fin cells.n → (ℕ → Ω) → ℝ}



structure Lifted (d : Budget ρ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (ι : Cutoff) (grid : Mesh q.setup N τ)
    (n : ℕ) (cells : Cover ρ) (X : Fin cells.n → (ℕ → Ω) → ℝ) where
  layer : n < grid.k
  pad : 8*m.padding φ ι grid n ≤ d.H*ρ
  F : Fin cells.n → Tape n → ℝ
  code : ∀ i z, X i z = F i (m.restoredTape W φ ι grid n z)
  meas : ∀ i, Measurable (F i)
  bound : ∀ i u, |F i u| ≤ d.K
  localize : ∀ i R, d.H*ρ/8 ≤ R → ∀ u v : Tape n,
    (∀ l, ∀ x ∈ testing R (cells.center i), (u l x).re = (v l x).re) →
    |F i u - F i v| ≤ d.E * Real.exp (-d.κ*(R/ρ))

theorem Lifted.remote (h : Lifted d W φ m ι grid n cells X)
    (hk : 0 < d.K) (he : 0 < d.E)
    (hm : ∀ i, (∫ z, (X i z)^4 ∂law₀) ≤ d.U) :
    Remote d cells law₀ X :=
  (show Sites d W φ m ι grid n cells X from
    ⟨h.layer,h.pad,h.F,h.code,h.meas,h.bound,hm,h.localize⟩).remote hk he

theorem Lifted.square (h : Lifted d W φ m ι grid n cells X)
    {V : ℝ} (hv : 0 ≤ V) (hm : ∀ i, (∫ z, (X i z)^2 ∂law₀) ≤ V)
    {Y : (ℕ → Ω) → ℝ} (hy : ∀ z, Y z = ρ^2 * ∑ i, X i z) :
    variance Y law₀ ≤ regionalCost V (d.E * Real.exp (-(d.κ/16)*d.H)) d.K d.H (d.κ/16) := by
  refine sliced_variance m W φ ι h.layer d.lower d.upper hv d.size d.small d.decay d.sep
    h.pad h.F h.meas h.bound ?_ h.localize (a:=0) ?_
  · intro i
    simpa only [h.code] using hm i
  intro z
  simp only [add_zero,hy,h.code]

end GridDrop
end Critical.Shield.Method.Vary
