import Critical.TransitArcPinAllowance
import Critical.SpatialRestartOrbitReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitPointsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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

variable {K₀ A₀ P₀ V₀ : ℝ}

theorem PrefixRotatingCosts.points (h : v.PrefixRotatingCosts R T p z y N ξ J C₁ α₁ f₀ K₀ A₀)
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
    (hV : Meter.LeadingBounds P₀) (hH : Meter.LeadingBounds H) (hVH : 2*P₀ ≤ β*H)
    (hₙ : 6*H ≤ Tangent.Origin.root N^2) (hk₁ : H ≤ V₀) (hk₂ : 102401 ≤ V₀)
    (hpw : 8*V₀^6 ≤ Tangent.Origin.root N)
    (hbase : ScalarAtBase W φ m B J N hβ)
    (hsz : Tangent.Cubic.Feed.Scalar.RotatingSize N H K₀ A₀) (hH' : H ≤ Tangent.Origin.root N^75)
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
  have hb₀ : β ≤ 1 := by linarith only [q.short]
  have q₁ : v.Shot (-β*scale j) :=
    v.strip_shot (by linarith only [mul_le_mul_of_nonneg_right hb₀ (scale_pos j).le]) le_rfl
  have hband := (first_range hp hl hn' (hf.domain _ (Ioo_subset_Icc_self hr))).2
  have hsm : ‖kinetic (f r)‖ ≤ Meter.radius := (e.matrix_close hg).trans hu.range
  have hhx : Meter.scalarClock N (kinetic (f r)) L ((f r).2.1^2)
      (2*(f r).2.1*lineSlope j p z (count N) i r/σ) * (N*σ) =
        (arcMove N j p z (count N)).1 := by
    rw [show N*σ = Meter.arcWeight N j p z (count N) by unfold σ;field_simp]
    exact exact_first_clock e w hb₀ hi hr hp hw hf.smooth hband hsm
  have htrial := (q₀.marked fr hf hspeed).ready (δ:=δ) (w:=arcMove N j p z (count N) )
    hlog hβ (hd _ hg).2 hsafe hlift (div_pos hw hp) hmove hwide he₀ hR hN hh₀
    q₁ hback fr (normalizedDirection_bound hp j p z _) hspeed hs₀ hj hM hbase hsm hband
    hH hV hVH hₙ hy hbound hp₀ het htp htl hf₀ hk₁ hk₂ hpw hδ hhx
  obtain ⟨hbal,b₁,v₁,hflight⟩ := htrial.joint (hu:=hβ) hback (hd _ hg).2 hsafe
    fr hp₀ hbound (div_pos hw hp) (normalizedDirection_bound hp j p z _) hspeed hs₀ hj hM he hmove
    hwide het hms hy hy' (ht.trans hJ).le hδ hk h₀ he₀ hR hN hh₀ hfl hd₀ hlift hfold hang hlog htp htl
    hf₀ hsz hH' hfst hsnd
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
