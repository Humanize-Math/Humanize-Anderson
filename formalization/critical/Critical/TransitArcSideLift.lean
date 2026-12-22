import Critical.TransitArcShiftedLift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



structure SideLift (d : Budget ρ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (ι : Cutoff) (grid : Mesh q.setup N τ)
    (n : ℕ) (cells : Cover ρ) (X : Fin cells.n → (ℕ → Ω) → ℝ) where
  layer : n < grid.k
  pad : 8*m.padding φ ι grid n ≤ d.H*ρ
  F : Fin cells.n → Tape n → ℝ
  code : ∀ i z, X i z = F i (m.restoredTape W φ ι grid n z)
  meas : ∀ i, Measurable (F i)
  bound : ∀ i u, |F i u| ≤ d.K/2
  localize : ∀ i R, d.H*ρ/8 ≤ R → ∀ u v : Tape n,
    (∀ l, ∀ x ∈ testing R (cells.center i), (u l x).re = (v l x).re) →
    |F i u - F i v| ≤ d.E/2 * Real.exp (-d.κ*(R/ρ))


variable {Y : Fin cells.n → (ℕ → Ω) → ℝ}
namespace SideLift
variable (h : SideLift d W φ m ι grid n cells X)

def single : Lifted d W φ m ι grid n cells X where
  layer := h.layer
  pad := h.pad
  F := h.F
  code := h.code
  meas := h.meas
  bound i z := (h.bound i z).trans (half_le_self d.size)
  localize i R hr z z' hz := (h.localize i R hr z z' hz).trans
    (mul_le_mul_of_nonneg_right (half_le_self d.small) (Real.exp_pos _).le)

def diff (g : SideLift d W φ m ι grid n cells Y) :
    Lifted d W φ m ι grid n cells (X-Y) where
  layer := h.layer
  pad := h.pad
  F i z := h.F i z - g.F i z
  code i z := congrArg₂ (· - ·) (h.code i z) (g.code i z)
  meas i := (h.meas i).sub (g.meas i)
  bound i z := (abs_sub _ _).trans ((add_le_add (h.bound i z) (g.bound i z)).trans_eq (add_halves _))
  localize i R hr z z' hz := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (h.localize i R hr z z' hz)
      (g.localize i R hr z z' hz)).trans_eq (by ring))

end SideLift
end GridDrop
end Critical.Shield.Method.Vary
