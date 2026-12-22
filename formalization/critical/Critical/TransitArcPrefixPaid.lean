import Critical.TransitArcDropTotal
import Critical.TransitArcPrefixLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixPaidInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000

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


variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

structure DropWindow (q : Plan β) (B N : ℝ) (d : GridDrop.Rates β C Z θ₁) : Prop where
  alarm : AlarmWindow β B N
  total : GridDrop.Total β q.setup.loss.K N
  cost : ∀ (hn : 0 < N) {ρ : ℝ} (hr : 0 < ρ) (ht : ρ ≤ 1),
      (d.atScale hn hr ht).cost ≤ (GridDrop.jump β N)^2

theorem drop_windows (q : Plan β) (B : ℝ) (d : GridDrop.Rates β C Z θ₁) :
    ∀ᶠ N in atTop, DropWindow q B N d := by
  filter_upwards [alarm_windows q.beta B,GridDrop.totals q.beta q.setup.loss.K,
    d.cost] with N h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem PrefixLocal.close (h : v.PrefixLocal p z c k i r y L σ d)
    (ha : DropWindow q B (scale j) d) (g : v.Shot y)
    (e : Ends β D₀ j p z) (hw : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hn : 1 ≤ N) (hm : N ≤ scale j) (hk : 6 ≤ K) (hδ : δ ≤ 1)
    (hE : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ K/N*N^(-δ)/4) :
    ∃ F G : ℕ → ℝ, v.PrefixCharges p z c k i r y L σ F G ∧
      ∑ n ∈ Finset.range (v.prefixTable y p z c k i r).n, balance E F G n ≤ K/N*N^(-δ)/2 := by
  have hc : (v.grid.firstFace y : ℝ) ≤ q.setup.loss.K * scale j :=
    le_trans (by exact_mod_cast g.bound : (v.grid.firstFace y : ℝ) ≤ v.grid.k) v.grid.count
  exact (h.tiles ha.alarm g e hw hT hs hd hi hr ha.cost).close
    (ha.total.bill hc hn hm hk hδ hE)

end Gauge
end Critical.Shield.Method.Vary
