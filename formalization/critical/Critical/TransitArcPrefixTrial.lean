import Critical.TransitArcScalarJoint
import Critical.TransitArcScalarJoin
import Critical.TransitArcBackWindows
import Critical.TransitArcPrefixRowCosts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixTrialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

def arcMove (N : ℝ) (j : ℕ) (p z : Record.Box) (k : ℕ) : Fast :=
  GridLine.part k • Secant.normalize N (firstChange j p z) (secondChange p z)

theorem arc_move (hn : 0 < N) (hw : 0 < Meter.arcWeight N j p z k) :
    |(arcMove N j p z k).1| ≤ N*(Meter.arcWeight N j p z k/N) ∧
    (arcMove N j p z k).2 = (N*(Meter.arcWeight N j p z k/N)) • normalizedDirection N j p z k := by
  rw [show N*(Meter.arcWeight N j p z k/N) = Meter.arcWeight N j p z k by field_simp]
  have hp : 0 ≤ GridLine.part k := by unfold GridLine.part; positivity
  constructor
  · change |GridLine.part k * firstChange j p z| ≤
      GridLine.part k * (|firstChange j p z| + N*‖secondChange p z‖)
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hp
  rw [normalizedDirection,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
  rfl

structure PrefixTrial (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N δ ξ J C₁ α₁ f₀ H : ℝ) where
  tails : Room.SpanBundle v (v.grid.firstFace y) (physicalLine j p z c k i r) (τ (-y))
              (kinetic (physicalLine j p z c k i r))
              (Meter.moved (v.prefixSeries y p z c k i r) (τ (-y)) (anchor p z k i)
                (v.prefixPulse y p z c k i r) (kinetic (physicalLine j p z c k i r)))
              N ξ (Meter.arcWeight N j p z k/N) C₁ α₁
  marked : let f := physicalLine j p z c k i
    let l := lineSlope j p z k i r
    let σ := Meter.arcWeight N j p z k/N
    let L := normalizedDirection N j p z k
    v.FreeLevel (f r) → v.Line f r l →
      cellMassSpeed (scale j) N J σ f r →
      tails.home.ArcTrial (arcDirection f r l (σ • L)) L (arcMove N j p z k) y N σ δ H f₀ C₁

def PrefixTrialCosts (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y N δ ξ J C₁ α₁ f₀ H : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.PrefixTrial p z c (count N) i r y N δ ξ J C₁ α₁ f₀ H)


def PrefixPoints (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y K N δ D ξ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      Meter.PointTests law₀ (v.samplesAt (v.grid.firstFace y) p z c (count N) i)
        (τ (-y)) a (arcMove N j p z (count N)) (Meter.arcWeight N j p z (count N)) K N δ D ξ

theorem PrefixTrialCosts.points (h : v.PrefixTrialCosts R T p z y N δ ξ J C₁ α₁ f₀ H)
    {hβ : β ≤ 1/100000000} (he : OriginAtBase W φ m B J N hβ) (hmove : MovingProbes m)
    (hy : -(scale j)/100 ≤ y) (hy' : y ≤ 0) (hJ : T < J)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hu : FirstWindow B D₀ (scale j)) (hn : 1 ≤ N) (hl : N ≤ scale j)
    (hw : 0 < Meter.arcWeight N j p z (count N))
    (hδ : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N)
    (hshort : v.ShortTerminal D₀ R T κ C) (hC : 0 ≤ C) (hC' : C ≤ Real.exp (β/2*scale j))
    (hback : Room.BackLaw W φ m B f₀ C₁ (scale j))
    (hbound : y ≤ -(2*β)*scale j) (hj : J ≤ scale j) (hM : 800 ≤ scale j)
    (hwide : Tangent.Cubic.Feed.Wide N) (het : Tangent.Cubic.Feed.Early β (scale j))
    (hms : Room.MassSwitchLaw W φ m B (scale j)) (h₀ : Room.OrdinaryLaw W φ m B J R N)
    (he₀ : Tangent.Cubic.Feed.Early (β/4) (scale j))
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hfl : Room.ReflectedLaw W φ m B N) (hd₀ : 0 ≤ δ)
    (hlift : Room.EvidenceLift W φ m B J R f₀ C₁ N)
    (hfold : Room.FoldLift W φ m B J R f₀ C₁ N)
    (hang : Room.AngleLaw W φ m B J R N) (hlog : 100 ≤ Real.log N)
    (htp : Room.TurnPrices W φ m B J R f₀ C₁ N)
    (htl : Room.TurnLaw W φ m B f₀ C₁ (scale j)) (hf₀ : 0 < f₀)
    (hH : 2*H^5 ≤ Tangent.Origin.root N^2) (hH' : H ≤ Tangent.Origin.root N^75)
    (hcost : 1/(β/2) ≤ N) (hs : 1/Real.sqrt (scale j) ≤ β/2048)
    (hfree : ∀ {x : State} {u : ℝ}, Trajectory.Body.Safe β J (scale j) x →
      MeanPath.Interior (v.sample x) P R u → v.FreeLevel x)
    (hp₀ : v.Shot y) (hy₁ : -(scale j)+Real.log 32/2 ≤ y)
    (hn' : scale j ≤ 2*N) (hj' : 800 < J)
    (hξ : 0 < ξ) (hπ : 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1)
    (hmass : v.ShortMass D₀ R T κ E) (hE : 0 ≤ E) (hE' : E < J)
    (ha : v.ReplayWindow J d)
    (hsp : Room.SpanColumns W φ m B J R ξ N C₁ α₁) (hready : Room.MotionReady W φ m B ξ C₁ α₁ N)
    (hwin : Room.SourceWindow v)
    (he₁ : Meter.MeanWindow (β/2) heatCost ξ δ C₁ α₁ N)
    (href : Meter.ReferenceWindow (β/2) heatCost β₀ N) (hk' : α₁ ≤ β₀) (hc : 1 ≤ C₁)
    (hpin : PinAllowance β (N^ξ)) (hshape : ShapeAllowance β (N^ξ))
    (hmar : Meter.Margin β D₂ H N δ ξ) (hct : Meter.Control D₂ C₂)
    (hK : Meter.capacity H ≤ K/2) (hK' : C₂*(1+Meter.capacity H) ≤ K/2) :
    v.PrefixPoints R T p z y K N δ D₂ ξ := by
  intro c hc' hd i hi a hm
  have hp := zero_lt_one.trans_le hn
  have hv := fun t ht => (hd t ht).1
  have hs' : 1/Real.sqrt (scale j) ≤ β/1024 := hs.trans (by linarith only [q.beta])
  have hy₂ : y < -β*scale j := by linarith only [hbound,mul_pos q.beta (scale_pos j)]
  have hy₀ : -(scale j) ≤ y := by linarith only [hy,scale_pos j]
  have ht₀ : τ (-y) ≤ 1 := by
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hy')
  have hx : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (physicalLine j p z c (count N) i t)‖ ≤ β/1024 :=
    fun t ht => (e.matrix_close (segment_mem hi ht)).trans (w.small.trans hs')
  have hk₀ := (at_node e hi).trans (w.small.trans hs)
  obtain ⟨_,_,_,hh⟩ := prefix_track hp₀ e w ht hs' hc' hv hi
  filter_upwards [h c hc' hd i hi hm,hshort.priced e w ht hc' hd hi hp hl hC hC',
    v.line_regular e w ht hc' hv hi,prefix_reader hp₀ e w ht hs' hc' hv hi,
    hh.derivative (μ:=law₀)] with r h₁ hc₀ h₂ h₄ h₃ hr
  obtain ⟨q₀⟩ := h₁ hr
  let f := physicalLine j p z c (count N) i
  let σ := Meter.arcWeight N j p z (count N)/N
  let L := normalizedDirection N j p z (count N)
  have hf := h₂ hr
  have hspeed := hmass.speed hE hE' e w ht hc' hd hi hr hp hl hw hf
  have hg := segment_mem hi (Ioo_subset_Icc_self hr)
  have hsafe := e.safe w (by linarith only [q.short]) ht hJ (_,_) ⟨hg,
    Ioo_subset_Icc_self (hd _ hg).1⟩
  have fr := hfree hsafe (hd _ hg).2
  have hs₀ := line_slope e w (by linarith only [q.short]) hu.small hi hr hp hl hw
  have hkin : HasDerivAt (fun t => kinetic (f t)) (σ • L) r := trajectory_deriv hp hw i r
  have hh₀ := hc₀ hr _ (hf.arc_direction hkin)
  obtain ⟨hfst,hsnd⟩ := arc_move hp hw
  obtain ⟨hbal,b₁,v₁,hflight⟩ := (q₀.marked fr hf hspeed).joint (hu:=hβ) hback (hd _ hg).2 hsafe
    fr hp₀ hbound (div_pos hw hp) (normalizedDirection_bound hp j p z _) hspeed hs₀ hj hM he hmove
    hwide het hms hy hy' (ht.trans hJ).le hδ hk h₀ he₀ hR hN hh₀ hfl hd₀ hlift hfold hang hlog htp htl
    hf₀ hH hH' hfst hsnd
  have hres := q₀.tails.point (b:=f) (r:=r) (l:=lineSlope j p z (count N) i r)
    (Q:=v.prefixPulse y p z c (count N) i r) (a:=anchor p z (count N) i) hbal ha hy₀ hy₂ ht₀ fr
    hf hr hn hl hj' hx hk₀ (div_pos hw hp) (normalizedDirection_bound hp j p z _) hkin hs₀ hspeed
    (h₃ hr) (h₄ hr).some hδ hd₀ hcost hsafe (hd _ hg).2 hn' hy₁ hξ hπ (hh.marked hr)
    hsp hready hwin he₁ href hk' hc hpin hshape hmar hct hK hK' hflight
  have hmul : N*(Meter.arcWeight N j p z (count N)/N) = Meter.arcWeight N j p z (count N) := by
    field_simp
  rw [hmul] at hres
  exact hres

end Gauge
end Critical.Shield.Method.Vary
