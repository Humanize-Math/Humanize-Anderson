import Critical.FastDropCosts
import Critical.FastDropLive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastDropPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def GridCharges (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r : ℝ) (L : Coordinates.Kinetic) (σ : ℝ) (F G : ℕ → ℝ) : Prop :=
  let b := v.physicalTable p z c k i r
  ∀ n < v.grid.k, Nonempty (Meter.Drop.Charges (v.grid.tiles n) law₀
    (v.samplesAt n p z c k i) (v.samplesAt (n+1) p z c k i)
    r (v.grid.t n) (v.grid.t (n+1)) (anchor p z k i) L (b.P n) (b.P (n+1)) σ
    (F n) (G n) (fun u => v.labels (physicalLine j p z c k i u) n))

def Pulses (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r : ℝ) : Prop :=
  let b := v.physicalTable p z c k i r
  ∀ l ≤ b.n, ∀ᵐ x ∂law₀,
    HasDerivAt (fun u => Meter.reaction ((v.physicalTable p z c k i u).d l)
      (v.grid.t l) (anchor p z k i) x) (b.P l x) r

variable {E F G : ℕ → ℝ}

theorem GridCharges.intervals (h : v.GridCharges p z c k i r L σ F G)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hp : v.Pulses p z c k i r)
    (hσ : σ = Meter.arcWeight N j p z k / N)
    (ht : let b := v.physicalTable p z c k i r
          ∀ n < b.n, Meter.Contractions law₀ (b.d n) (b.t n) (b.t (n+1))
            (anchor p z k i) L (b.P n) σ (b.duration n) (E n)) :
    Meter.Table.Intervals (v.physicalTable p z c k i r) law₀ (anchor p z k i) L
      (Meter.arcWeight N j p z k) N E F G := by
  subst σ
  refine ⟨ht,?_⟩
  intro n hn
  obtain ⟨_,_,_,ha⟩ := v.grid_arc hn e w hT hs hc hd hi hr
  have hv := v.table_valid e w hT hs hc hd hi hr
  have hb : β ≤ 1 := by linarith only [q.short]
  refine ha.insert ((h n hn).some.localized (fun u => v.labels_measurable _ _) ?_)
    (hv.marked n hn.le) (hv.marked (n+1) hn) (hp n hn.le) (hp (n+1) hn)
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu
  intro l y hy
  have hx := segment_mem hi hu
  have hh := v.room_end
    (e.safe w hb hT (lt_add_one T) (_,_) ⟨hx,Ioo_subset_Icc_self (hd _ hx)⟩).toInside
    ((e.matrix_close hx).trans (w.small.trans hs))
  exact hh.site_clear n y l hy

end Gauge
end Critical.Shield.Method.Vary

