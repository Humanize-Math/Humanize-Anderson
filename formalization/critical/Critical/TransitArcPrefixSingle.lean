import Critical.TransitArcLegSingleBundle
import Critical.TransitArcPrefixRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSingleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

structure PrefixSingle (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ J C₁ α₁ : ℝ) where
  E : ℕ → ℝ
  tails : Room.SingleBundle v (v.grid.firstFace y) (physicalLine j p z c k i r) (τ (-y))
              (anchor p z k i) (v.prefixPulse y p z c k i r)
              N ξ (Meter.arcWeight N j p z k/N) C₁ α₁
  terminal : Meter.KernelMeans law₀ (v.prefixSeries y p z c k i) (τ (-y))
               (trajectory p z k i) r (anchor p z k i)
               (Meter.arcWeight N j p z k) (profileError δ N) N
  profiles : let b := v.prefixTable y p z c k i r
              ∀ n < b.n, Meter.Trace.Remainder law₀ (b.d n) (b.t n) (b.t (n+1))
                (b.time n) (b.time (n+1)) (anchor p z k i) (normalizedDirection N j p z k)
                (b.P n) (Meter.arcWeight N j p z k / N) (E n)
  tiles : let f := physicalLine j p z c k i
    v.FreeLevel (f r) → v.Line f r (lineSlope j p z k i r) →
    cellMassSpeed (scale j) N J (Meter.arcWeight N j p z k/N) f r →
    ∀ h : v.Room (-(scale j),f r,0),
    ∀ n < v.grid.firstFace y, n < v.grid.k → shortLength m*scale j < ((n+1:ℕ):ℝ) →
    let b := v.physicalTable p z c k i r
    v.RawPairOn n (b.d n) (anchor p z k i)
      (b.P n) (b.P (n+1)) (Meter.arcWeight N j p z k/N) (h.safe (v.grid.firstFace y))
  paid : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ N^(-δ)/N



def PrefixSingle.toRaw (h : v.PrefixSingle p z c k i r y N δ ξ J C₁ α₁)
    (q₀ : v.Shot y) (hy : y ≤ -β*scale j) (hπ : 2*Real.pi ≤ β*scale j)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (ht : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hw : Meter.OuterWindow (β/2) heatCost C₁ α₁ ξ N) :
    v.PrefixRaw p z c k i r y N δ ξ J C₁ α₁ := by
  have ha := prefix_safe q₀ e w ht hs hd hi hr
  have hu := prefix_time (v:=v) hy p z c k i r
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)] at ha hu
  have h₀ := segment_mem hi (Ioo_subset_Icc_self hr)
  have hv := e.safe w (by linarith only [q.short]) ht (lt_add_one T) (_,_) ⟨h₀,
    Ioo_subset_Icc_self (hd _ h₀)⟩
  have hx : ‖kinetic (physicalLine j p z c k i r)‖ ≤ β/1024 := hv.small.trans hs
  have h₁ := q₀.gap_prefix v hv.toInside hx hx
  exact ⟨h.E,h.tails.close q₀ (hx.trans (by linarith only [q.short])) h₁.origin ha hu
    (shape_frequency hy hπ) hw,h.terminal,h.profiles,h.tiles,h.paid⟩

end Gauge
end Critical.Shield.Method.Vary
