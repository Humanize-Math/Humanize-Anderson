import Critical.TransitArcPrefixFinal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixTilesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Meter.Trace.Growth
variable {E F G : ℕ → ℝ}

structure PrefixTiles (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y : ℝ) (L : Coordinates.Kinetic) (σ : ℝ) (F G : ℕ → ℝ) : Prop where
  tiles : let b := v.physicalTable p z c k i r
          ∀ n < v.grid.firstFace y, Nonempty (Meter.Drop.Charges (v.grid.tiles n) law₀
            (v.samplesAt n p z c k i) (v.samplesAt (n+1) p z c k i)
            r (v.grid.t n) (v.grid.t (n+1)) (anchor p z k i) L (b.P n) (b.P (n+1)) σ
            (F n) (G n) (fun u => v.labels (physicalLine j p z c k i u) n))

theorem PrefixTiles.close (h : v.PrefixTiles p z c k i r y L σ F G)
    (hb : (∑ n ∈ Finset.range (v.grid.firstFace y), balance E F G n) +
      E (v.grid.firstFace y) < K) :
    ∃ F' G' : ℕ → ℝ, v.PrefixCharges p z c k i r y L σ F' G' ∧
      ∑ n ∈ Finset.range (v.prefixTable y p z c k i r).n, balance E F' G' n ≤ K := by
  let b := v.physicalTable p z c k i r
  let l := v.grid.firstFace y
  let a := anchor p z k i
  let X := Meter.ordinary (b.d l) (τ (-y)) a 0
  let Y := Meter.observed (b.d l) (τ (-y)) a L
    (Meter.changeScreen (b.d l) (b.t l) (τ (-y)) a (b.P l)) σ
  obtain ⟨F',G',he,hf,hg,h₁,h₂,hp⟩ :=
    finish_balance (u:=variance X law₀) (v:=variance Y law₀) hb
  refine ⟨F',G',⟨?_,hf,hg,h₁,h₂⟩,hp⟩
  intro b n hn
  rw [(he n hn).1,(he n hn).2]
  exact h.tiles n hn

end Gauge
end Critical.Shield.Method.Vary
