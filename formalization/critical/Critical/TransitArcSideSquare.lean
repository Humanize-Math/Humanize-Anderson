import Critical.TransitArcSideLift
import Critical.TransitArcSideTruncate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideSquareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem Lifted.law (h : Lifted d W φ m ι grid n cells X) (i : Fin cells.n) :
    Measurable (X i) ∧ ∀ z, |X i z| ≤ d.K := by
  have he : X i = h.F i ∘ m.restoredTape W φ ι grid n := funext (h.code i)
  rw [he]
  exact ⟨(h.meas i).comp (m.restoredTape_meas W φ ι grid n),fun z => h.bound i _⟩

variable {Y : Fin cells.n → (ℕ → Ω) → ℝ}
namespace SideLift
variable (h : SideLift d W φ m ι grid n cells X) (g : SideLift d W φ m ι grid n cells Y)

include h in
theorem initial {U : ℝ} (hu : 1 ≤ U) (i : Fin cells.n)
    (hx : (∫ z, (X i z)^4 ∂law₀) ≤ U) :
    (∫ z, (X i z)^2 ∂law₀) ≤ U := by
  obtain ⟨hm,hb⟩ := h.single.law i
  exact side_square hm hb hu hx

include h g in
theorem increment {U E D₀ : ℝ} {Live : Fin cells.n → Set (ℕ → Ω)} (i : Fin cells.n)
    (hd : 0 < D₀) (h₀ : ∀ l, MeasurableSet (Live l)) (ha : ∀ l, (law₀).real (Live l) ≤ d.J)
    (hx : (∫ z, (X i z)^4 ∂law₀) ≤ U) (hy : (∫ z, (Y i z)^4 ∂law₀) ≤ U)
    (hc : ∀ z, (∀ l ∈ Alarm.Mass.neighborhood cells i D₀, z ∉ Live l) → |X i z-Y i z| ≤ E)
    (he : 16*U/d.α+d.α*((2*D₀+1)^4*d.J)+E^2 ≤ d.U/d.α) :
    (∫ z, ((X-Y) i z)^2 ∂law₀) ≤ d.second := by
  obtain ⟨hm,hb⟩ := h.single.law i
  obtain ⟨hn,hc'⟩ := g.single.law i
  obtain ⟨hf,hg⟩ := (h.diff g).law i
  refine (side_truncate i d.lower d.upper hd d.rare d.level h₀ ha hf hg
    (side_fourth hm hb hn hc' hx hy) hc).trans (he.trans ?_)
  exact le_add_of_nonneg_right (mul_nonneg d.level.le (mul_nonneg (by positivity) d.rare))

end SideLift
end GridDrop
end Critical.Shield.Method.Vary
