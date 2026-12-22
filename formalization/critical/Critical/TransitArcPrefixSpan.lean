import Critical.TransitArcMeanSingle
import Critical.TransitArcMeanPrefix
import Critical.TransitArcMeanPhysical
import Critical.TransitArcSpanBundle
import Critical.TransitArcPrefixSingle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixSpanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

attribute [local instance] Room.SpanBundle.meas

structure PrefixSpan (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ J C₁ α₁ : ℝ) where
  E : ℕ → ℝ
  tails : Room.SpanBundle v (v.grid.firstFace y) (physicalLine j p z c k i r) (τ (-y))
              (anchor p z k i) (v.prefixPulse y p z c k i r)
              N ξ (Meter.arcWeight N j p z k/N) C₁ α₁
  marked : Room.PhysicalBalance tails.d (τ (-y)) (anchor p z k i)
    (v.prefixPulse y p z c k i r) (normalizedDirection N j p z k)
    (Meter.arcWeight N j p z k/N) (profileError δ N)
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



def PrefixSpan.toSingle (h : v.PrefixSpan p z c k i r y N δ ξ J C₁ α₁)
    (q₀ : v.Shot y) (hstart : -(scale j)+Real.log 32/2 ≤ y) (hy : y < -β*scale j)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (ht : 0 < T) (hJ : T < J) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hl : N ≤ scale j) (hm : scale j ≤ 2*N)
    (hu : Room.SpanColumns W φ m B J R ξ N C₁ α₁)
    (hready : Room.MotionReady W φ m B ξ C₁ α₁ N)
    (hmean : Meter.MeanWindow (β/2) heatCost ξ δ C₁ α₁ N)
    (hcost : Meter.SignalWindow (β/2) heatCost α₁ ξ δ N)
    (hsignal : Meter.mean law₀ (Meter.residualMark (v.prefixSeries y p z c k i)
        (τ (-y)) (trajectory p z k i) (anchor p z k i) r) =
          Meter.mean law₀ (Meter.tangentEntry (v.prefixSeries y p z c k i r)
            (τ (-y)) (anchor p z k i) (v.prefixPulse y p z c k i r) (anchor p z k i)) +
            Meter.metricSymbol ((Meter.arcWeight N j p z k/N) • normalizedDirection N j p z k))
    (hclose : ‖matrix p z (segmentAt k i r)-anchor p z k i‖ ≤ ((scale j)^4)⁻¹)
    (hw : 0 < Meter.arcWeight N j p z k)
    (hread : Meter.KernelReader W (v.prefixPulse y p z c k i r)) :
    v.PrefixSingle p z c k i r y N δ ξ J C₁ α₁ := by
  have h₀ := segment_mem hi (Ioo_subset_Icc_self hr)
  have hv := e.safe w (by linarith only [q.short]) ht hJ (_,_) ⟨h₀,
    Ioo_subset_Icc_self (hd _ h₀).1⟩
  have hx : ‖kinetic (physicalLine j p z c k i r)‖ ≤ β/1024 := hv.small.trans hs
  have ha := prefix_safe q₀ e w ht hs (fun t ht => (hd t ht).1) hi hr
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)] at ha
  have h₁ := q₀.gap_prefix v hv.toInside hx hx
  have hN : 0 < N := by linarith only [hm,scale_pos j]
  let b₀ := h.tails.single hu hl hm hv hx (hd _ h₀).2 q₀ hstart hy hready
    (div_pos hw hN).le h₁.origin ha hread
  have ht₀ := prefix_time (v:=v) hy.le p z c k i r
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)] at ht₀
  have hπ := (hready hl h.tails.home q₀
    (by linarith only [hstart,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)]) hy h.tails.ht).2.1
  have hz : ‖anchor p z k i‖ ≤ 1/32 := (at_node e hi).trans (w.small.trans
    (hs.trans (by linarith only [q.short])))
  refine ⟨h.E,b₀,⟨?_,?_⟩,h.profiles,h.tiles,h.paid⟩
  · intro l m
    exact b₀.mean q₀ (hx.trans (by linarith only [q.short])) h₁.origin ha ht₀ hπ hl hz
      hclose hmean l m
  intro l m
  rw [hsignal]
  exact h.tails.response.compare hready hl q₀
    (by linarith only [hstart,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)]) hy
    (div_pos hw hN).le h₁.origin ha hread (hx.trans (by linarith only [q.short])) hz
    hclose hN hcost h.marked l m

end Gauge
end Critical.Shield.Method.Vary
