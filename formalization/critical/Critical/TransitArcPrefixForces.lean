import Critical.TransitArcOriginRow
import Critical.TransitArcPrefixRowCosts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixForcesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000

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

structure PrefixForces (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ J C₁ α₁ : ℝ) where
  E : ℕ → ℝ
  tails : Room.SpanBundle v (v.grid.firstFace y) (physicalLine j p z c k i r) (τ (-y))
              (anchor p z k i) (v.prefixPulse y p z c k i r)
              N ξ (Meter.arcWeight N j p z k/N) C₁ α₁
  marked : let f := physicalLine j p z c k i
    let l := lineSlope j p z k i r
    let σ := Meter.arcWeight N j p z k/N
    let L := normalizedDirection N j p z k
    v.FreeLevel (f r) → v.Line f r l →
      cellMassSpeed (scale j) N J σ f r →
      tails.home.ArcForces (arcDirection f r l (σ • L)) y N σ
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



def PrefixForcesCosts (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y N δ ξ J C₁ α₁ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.PrefixForces p z c (count N) i r y N δ ξ J C₁ α₁)


theorem PrefixForcesCosts.row (h : v.PrefixForcesCosts R T p z y N δ ξ J C₁ α₁)
    {hβ : β ≤ 1/100000000} (he : OriginAtBase W φ m B J N hβ) (hmove : MovingProbes m)
    (hy : -(scale j)/100 ≤ y) (hy' : y ≤ 0) (hJ : T < J)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hu : FirstWindow B D₀ (scale j)) (hn : 1 ≤ N) (hl : N ≤ scale j)
    (hw : 0 < Meter.arcWeight N j p z (count N))
    (hδ : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N) :
    v.PrefixRowCosts R T p z y N δ ξ J C₁ α₁ := by
  intro c hc hd i hi a hm
  filter_upwards [h c hc hd i hi hm] with r h₁ hr
  obtain ⟨q₀⟩ := h₁ hr
  refine ⟨⟨q₀.E,q₀.tails,?_,q₀.profiles,q₀.tiles,q₀.paid⟩⟩
  intro f l σ L fr hf hmass p₀
  have hp := zero_lt_one.trans_le hn
  have hg := segment_mem hi (Ioo_subset_Icc_self hr)
  have hsafe := e.safe w (by linarith only [q.short]) ht hJ (_,_) ⟨hg,
    Ioo_subset_Icc_self (hd _ hg).1⟩
  have hs := line_slope e w (by linarith only [q.short]) hu.small hi hr hp hl hw
  exact (q₀.marked fr hf hmass).row (hu:=hβ) he hmove (hd _ hg).2 hsafe fr p₀ hy hy'
    (div_pos hw hp) (normalizedDirection_bound hp j p z _) hmass hs (ht.trans hJ).le hδ hk

end Gauge
end Critical.Shield.Method.Vary
