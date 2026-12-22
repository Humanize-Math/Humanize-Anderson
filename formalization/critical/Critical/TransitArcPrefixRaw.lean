import Critical.TransitArcLegTiltBundle
import Critical.TransitArcLegPulse
import Critical.TransitArcShapeWindow
import Critical.TransitArcPinTable
import Critical.TransitArcPinCombined
import Critical.TransitArcKernelResults
import Critical.TransitArcRawPair
import Critical.TransitArcPrefixMoments

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRawBandsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure PrefixRaw (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ J C₁ α₁ : ℝ) where
  E : ℕ → ℝ
  tails : Room.CloseBundle v (v.grid.firstFace y) (physicalLine j p z c k i r) (τ (-y))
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


theorem PrefixRaw.promote (h : v.PrefixRaw p z c k i r y N δ ξ J C₁ α₁)
    (href : Meter.ReferenceWindow (β/2) heatCost β₀ N)
    (hk : α₁ ≤ β₀) (hC₁ : 1 ≤ C₁) (htail : Meter.StripWindow C₁ α₁ ξ κ₁ N)
    (hflat : Meter.FlatWindow κ₁ ξ N) (hwin : Room.SourceWindow v)
    (hread : Meter.KernelReader W (v.prefixPulse y p z c k i r))
    (hc₀ : 32*(historyExponent m+512) ≤ crudePrice m)
    (hξ : 0 < ξ) (he₀ : Real.sqrt (N^ξ)/N ≤ profileError δ N/N/(2*Meter.endSpread β N))
    (hLip : ∃ L : ℝ≥0, LipschitzWith L c)
    (hpw : PinWindow β N (scale j) ξ)
    (hsw : ShapeWindow β N (scale j) ξ)
    (q₀ : v.Shot y) (hy : y ≤ -β*scale j) (hJ : T < J)
    (hfree : ∀ {x : State} {u : ℝ}, Trajectory.Body.Safe β J (scale j) x →
      MeanPath.Interior (v.sample x) P R u → v.FreeLevel x)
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
    Nonempty (v.PrefixMoments p z c k i r y N δ ξ) := by
  have ha' := prefix_shape hsw.allowance q₀ hy hsw.frequency e w ht
    (hs.trans (by linarith only [q.beta])) (fun t ht => (hd t ht).1) hi hr
  have hp' := prefix_pin hpw.allowance q₀ hy hpw.frequency e w ht
    (hs.trans (by linarith only [q.beta])) (fun t ht => (hd t ht).1) hi hr
  have hp := zero_lt_one.trans_le hn
  have hv := prefix_valid q₀ e w ht (hs.trans (by linarith only [q.beta])) hLip
    (fun t ht => (hd t ht).1) hi hr
  have hx : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (physicalLine j p z c k i t)‖ ≤ β/1024 :=
    fun t ht => (e.matrix_close (segment_mem hi ht)).trans ((w.small.trans hs).trans
      (by linarith only [q.beta]))
  have hu' := Ioo_subset_Icc_self hr
  have h₀ := v.room_end (hf.domain _ hu') (hx _ hu')
  have hv₀ : StronglyMeasurable (v.prefixSeries y p z c k i r).V := by
    have he : v.potentialAt (v.grid.firstFace y) (-(scale j),physicalLine j p z c k i r,0) =
        (v.prefixSeries y p z c k i r).V := by
      change _ = (v.gridPhase (v.grid.firstFace y) (physicalLine j p z c k i r)).V
      rw [h₀.gridPhase_eq]
      exact funext (h₀.potential _)
    rw [← he]
    exact v.potential_meas _ _
  have hg' := hp'.safe
  have hu₀ := hp'.small
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)] at hg' hu₀
  have hz : ‖anchor p z k i‖ ≤ 1/32 := (at_node e hi).trans (w.small.trans
    (hs.trans (by linarith only [q.short])))
  obtain ⟨kernels⟩ := h.tails.kernels (L₀:=normalizedDirection N j p z k) hz hwin q₀ hg' hread hflat hu₀
    (shape_frequency hy hpw.frequency) href hk hC₁ hl htail (div_pos hw hp).le
  have hab : let b := v.prefixTable y p z c k i r
             Meter.PinBounds law₀ (b.d b.n) (b.t b.n) (anchor p z k i) (b.P b.n)
               N ξ (Meter.arcWeight N j p z k/N) := by
    simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)]
    exact kernels.pin hv₀
  have hw' := hab.thin hp' hn (div_pos hw hp) (hv.marked _ le_rfl) hξ
  refine ⟨⟨h.E,hw'.bands le_rfl ha',(kernels.end_tests (β:=β) hg' hu₀ hp h.terminal).complete hg' q.beta hp hu₀
    (normalizedDirection_bound hp j p z k) he₀,h.profiles,?_,h.paid⟩⟩
  intro n hn' hn'' he
  have hk := (at_node e hi).trans (w.small.trans hs)
  have hc := line_slope e w (by linarith only [q.short]) hu.small hi hr hp hl hw
  have hl' := normalizedDirection_bound hp j p z k
  have hd' := trajectory_deriv hp hw i r
  have hg := segment_mem hi hu'
  have hsafe := e.safe w (by linarith only [q.short]) ht hJ (_,_) ⟨hg,
    Ioo_subset_Icc_self (hd _ hg).1⟩
  have hv := hfree hsafe (hd _ hg).2
  exact ha.raw_pair (b:=physicalLine j p z c k i) (r:=r) (L:=normalizedDirection N j p z k)
    (Q:=(v.physicalTable p z c k i r).P n) (Q':=(v.physicalTable p z c k i r).P (n+1))
    hn'' hc₀ hb.start.large (h₀.safe_meas q₀.bound) (hv.rare q₀ hy h₀)
    hf hr hn hj hx hk (div_pos hw hp) hl' hd' hc hm (hmark n hn''.le) (hmark _ hn'')
    (hpulse n hn''.le) (hpulse (n+1) hn'') (h.tiles hv hf hm h₀ n hn' hn'' he)

end Gauge
end Critical.Shield.Method.Vary
