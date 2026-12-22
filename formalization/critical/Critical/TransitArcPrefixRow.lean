import Critical.TransitArcPrefixSpan
import Critical.TransitArcMeanRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure PrefixRow (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ J C₁ α₁ : ℝ) where
  E : ℕ → ℝ
  tails : Room.SpanBundle v (v.grid.firstFace y) (physicalLine j p z c k i r) (τ (-y))
              (anchor p z k i) (v.prefixPulse y p z c k i r)
              N ξ (Meter.arcWeight N j p z k/N) C₁ α₁
  marked : let f := physicalLine j p z c k i
    let l := lineSlope j p z k i r
    let σ := Meter.arcWeight N j p z k/N
    let L := normalizedDirection N j p z k
    ∀ hv : v.FreeLevel (f r), v.Line f r l →
      cellMassSpeed (scale j) N J σ f r → ∀ p₀ : v.Shot y,
      tails.home.RowBalance p₀ hv.around (arcDirection f r l (σ • L)) L σ (profileError δ N)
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



def PrefixRow.toSpan (h : v.PrefixRow p z c k i r y N δ ξ J C₁ α₁)
    (q₀ : v.Shot y) (hy₀ : -(scale j) ≤ y) (hy : y ≤ -β*scale j) (hJ : T < J)
    (hfree : ∀ {x : State} {u : ℝ}, Trajectory.Body.Safe β J (scale j) x →
      MeanPath.Interior (v.sample x) P R u → v.FreeLevel x)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hs : 1/Real.sqrt (scale j) ≤ β/2048) (hu : FirstWindow B D₀ (scale j))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N) (hl : N ≤ scale j)
    (hj : 800 < J) (hw : 0 < Meter.arcWeight N j p z k)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (hm : cellMassSpeed (scale j) N J (Meter.arcWeight N j p z k/N)
      (physicalLine j p z c k i) r) (ha : v.ReplayWindow J d)
    (ht : 0 < T) (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hwin : Room.SourceWindow v) (hδ : δ < 1/200)
    (hp' : ∀ᵐ ω ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (v.prefixSeries y p z c k i u) (τ (-y)) (anchor p z k i) ω)
        (v.prefixPulse y p z c k i r ω) r)
    (hread : Meter.KernelReader W (v.prefixPulse y p z c k i r)) :
    v.PrefixSpan p z c k i r y N δ ξ J C₁ α₁ := by
  have hp := zero_lt_one.trans_le hn
  have hx : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (physicalLine j p z c k i t)‖ ≤ β/1024 :=
    fun t ht => (e.matrix_close (segment_mem hi ht)).trans ((w.small.trans hs).trans
      (by linarith only [q.beta]))
  have hu' := Ioo_subset_Icc_self hr
  have hk := (at_node e hi).trans (w.small.trans hs)
  have hc := line_slope e w (by linarith only [q.short]) hu.small hi hr hp hl hw
  have hl' := normalizedDirection_bound hp j p z k
  have hd' := trajectory_deriv hp hw i r
  have hg := segment_mem hi hu'
  have hsafe := e.safe w (by linarith only [q.short]) ht hJ (_,_) ⟨hg,
    Ioo_subset_Icc_self (hd _ hg).1⟩
  have hv := hfree hsafe (hd _ hg).2
  have ht₀ : τ (-y) ≤ 1 := by
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (hy.trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) (scale_pos j).le)))
  refine ⟨h.E,h.tails,?_,h.profiles,h.tiles,h.paid⟩
  have h₀ := Room.RowBalance.cubic q₀ h.tails.home hv.around (h.marked hv hf hm q₀)
  exact h₀.physical h.tails.d ha hwin hy₀ hy ht₀ hv hf hr hn hl hj hx hk
    (div_pos hw hp) hl' hd' hc hm hp' hread hδ

end Gauge
end Critical.Shield.Method.Vary
