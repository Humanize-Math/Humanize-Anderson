import Critical.TransitArcDropRates
import Critical.TransitArcPrefixAlarm

noncomputable section
namespace Critical.LinearFlow.Meter.Drop
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open Seed Shield.Method.Vary ProbabilityTheory
open scoped FixedMass InnerProductSpace
set_option maxHeartbeats 150000
local notation "Op" => UnitTorusOperator

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} 
  {b f : ℝ → Modes.Sample Ω} {r s t β N σ ρ C Z κ : ℝ} {a L : Coordinates.Kinetic}
  {p : Cover ρ} {P Q : Ω → Op}

structure LocalData (d : GridDrop.Budget ρ) (p : Cover ρ) (μ : Measure Ω)
    (b f : ℝ → Modes.Sample Ω) (r s t : ℝ) (a L : Coordinates.Kinetic)
    (P Q : Ω → Op) (σ F : ℝ) : Prop where
  initial : variance (ordinary (b r) t a 0) μ ≤ F^2
  initialMark : variance (observed (b r) t a L (changeScreen (b r) s t a P) σ) μ ≤ F^2
  base : Remote d p μ (tile p b f r t a)
  moving : ∀ᶠ u in 𝓝[≠] r,
    Remote d p μ (tileSecant p b f r t a L (changeScreen (b r) s t a P) Q σ u)

open GridDrop

theorem LocalData.charges {w : Rates β C Z κ} {hn : 0 < N} {hr : 0 < ρ} {ht : ρ ≤ 1}
    (h : LocalData (w.atScale hn hr ht) p μ b f r s t a L P Q σ (GridDrop.envelope β N))
    (hc : (w.atScale hn hr ht).cost ≤ (GridDrop.jump β N)^2)
    {live : ℝ → Fin p.n → Set Ω}
    (hl : ∀ᶠ u in 𝓝 r, ∀ l, μ.real (live u l) ≤ Real.exp (-β*N)) :
    Nonempty (Charges p μ b f r s t a L P Q σ (GridDrop.envelope β N) (GridDrop.jump β N) live) := by
  refine ⟨⟨w.atScale hn hr ht,rfl,hc,Real.exp_pos _,Real.exp_pos _,h.initial,
    h.initialMark,?_,h.base,h.moving⟩⟩
  change ∀ᶠ u in 𝓝 r, ∀ l, μ.real (live u l) ≤ 2*Real.exp (-β*N)/2
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Critical.LinearFlow.Meter.Drop
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open GridDrop
variable {Z : ℝ}

def dropBudget (w : Rates β C Z κ) (n : ℕ) (hn : n < s.grid.k) :
    GridDrop.Budget (Real.sqrt (s.grid.t (n+1))) :=
  w.atScale s.pos (Real.sqrt_pos.mpr (s.grid.pos _))
    (Real.sqrt_le_one.mpr (s.grid.unit _ hn))

def PrefixLocal (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y : ℝ) (L : Coordinates.Kinetic) (σ : ℝ) (w : Rates β C Z κ) : Prop :=
  let b := v.physicalTable p z c k i r
  ∀ n < v.grid.firstFace y, ∀ hn : n < v.grid.k,
    Meter.Drop.LocalData (v.dropBudget w n hn) (v.grid.tiles n) law₀
      (v.samplesAt n p z c k i) (v.samplesAt (n+1) p z c k i)
      r (v.grid.t n) (v.grid.t (n+1)) (anchor p z k i) L (b.P n) (b.P (n+1)) σ
      (GridDrop.envelope β (scale j))

theorem PrefixLocal.tiles {w : Rates β C Z κ} (h : v.PrefixLocal p z c k i r y L σ w)
    (ha : AlarmWindow β B (scale j)) (g : v.Shot y)
    (e : Ends β D₀ j p z) (hw : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hcost : ∀ (hn : 0 < scale j) {ρ : ℝ} (hr : 0 < ρ) (ht : ρ ≤ 1),
      (w.atScale hn hr ht).cost ≤ (GridDrop.jump β (scale j))^2) :
    v.PrefixTiles p z c k i r y L σ (fun _ => GridDrop.envelope β (scale j))
      (fun _ => GridDrop.jump β (scale j)) := by
  constructor
  intro b n hn
  exact (h n hn (hn.trans_le g.bound)).charges (hcost _ _ _)
    (prefix_alarm ha g e hw hT hs hd hi hr hn)

end Gauge
end Critical.Shield.Method.Vary
