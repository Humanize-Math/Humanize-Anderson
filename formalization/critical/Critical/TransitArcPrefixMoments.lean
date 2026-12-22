import Critical.TransitArcShortLift
import Critical.TransitArcSideBase
import Critical.TransitArcSideWindow
import Critical.TransitArcPrefixProfiles

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMomentBandsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure PrefixMoments (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ : ℝ) where
  E : ℕ → ℝ
  bands : let b := v.prefixTable y p z c k i r
          Meter.AngularBounds law₀ (b.d b.n) (b.t b.n) (anchor p z k i) (b.P b.n)
            N (N^ξ) (N^(2*ξ)*(Meter.arcWeight N j p z k/N))
  terminal : N*Meter.primary law₀ (v.prefixSeries y p z c k i r) (τ (-y)) (anchor p z k i) ≤ 256/β →
             Meter.EndMoments law₀ (v.prefixSeries y p z c k i) (τ (-y))
               (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
               (Meter.arcWeight N j p z k) (profileError δ N) N
  profiles : let b := v.prefixTable y p z c k i r
              ∀ n < b.n, Meter.Trace.Remainder law₀ (b.d n) (b.t n) (b.t (n+1))
                (b.time n) (b.time (n+1)) (anchor p z k i) (normalizedDirection N j p z k)
                (b.P n) (Meter.arcWeight N j p z k / N) (E n)
  tiles : ∀ n < v.grid.firstFace y, n < v.grid.k → shortLength m*scale j < ((n+1:ℕ):ℝ) →
    let b := v.physicalTable p z c k i r
    v.RawMoments n (b.d n) (anchor p z k i)
      (b.P n) (b.P (n+1)) (Meter.arcWeight N j p z k/N)
  paid : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ N^(-δ)/N


theorem PrefixMoments.promote (h : v.PrefixMoments p z c k i r y N δ ξ)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hs : 1/Real.sqrt (scale j) ≤ β/2048) (hu : FirstWindow B D₀ (scale j))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N) (hl : N ≤ scale j)
    (hj : 800 < J) (hw : 0 < Meter.arcWeight N j p z k)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r))
    (hm : cellMassSpeed (scale j) N J (Meter.arcWeight N j p z k/N)
      (physicalLine j p z c k i) r) (ha : v.ReplayWindow J d) (hb : SideWindow q B J (scale j) d)
    (ht : 0 < T) (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hpulse : v.Pulses p z c k i r)
    (hmark : ∀ l ≤ v.grid.k, Meter.Mark ((v.physicalTable p z c k i r).P l)) :
    Nonempty (v.PrefixProfiles p z c k i r y N δ ξ d) := by
  refine ⟨⟨h.E,h.bands,h.terminal,h.profiles,?_,h.paid⟩⟩
  intro hprice n hn' hn''
  have hp := zero_lt_one.trans_le hn
  have hk := (at_node e hi).trans (w.small.trans hs)
  have hc := line_slope e w (by linarith only [q.short]) hu.small hi hr hp hl hw
  have hx : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (physicalLine j p z c k i t)‖ ≤ β/1024 :=
    fun t ht => (e.matrix_close (segment_mem hi ht)).trans ((w.small.trans hs).trans
      (by linarith only [q.beta]))
  have hl' := normalizedDirection_bound hp j p z k
  have hd' := trajectory_deriv hp hw i r
  rcases le_or_gt ((n+1:ℕ):ℝ) (shortLength m*scale j) with he|he
  · exact (ha.lift hn'' hf hr hn hj hx hk (div_pos hw hp) hl' hd' hc hm).shifted
      (ha.short_moments hn'' hb.start he hf hr hn hj hx hk (div_pos hw hp) hl' hd' hc hm) hprice
  have hu' := Ioo_subset_Icc_self hr
  have hh := (h.tiles n hn' hn'' he).sides ha hb.start hn'' (hf.domain _ hu')
    (hx _ hu') hk hl' (div_pos hw hp) (hmark n hn''.le) (hmark _ hn'')
  refine ha.side_line hn'' ?_ hf hr hn hj hx hk (div_pos hw hp) hl' hd' hc hm hprice
    hb.price (hb.cost _ _ _) (hpulse n hn''.le) (hpulse (n+1) hn'') hh
  intro t hmem i'
  have hg := segment_mem hi hmem
  have hsafe := e.safe w (by linarith only [q.short]) ht (lt_add_one T) (_,_) ⟨hg,
    Ioo_subset_Icc_self (hd _ hg).1⟩
  exact v.labels_sparse hb.alarm (hd _ hg).2 hsafe
    (v.room_end (hf.domain _ hmem) (hx _ hmem)) hn'' i'

end Gauge
end Critical.Shield.Method.Vary
