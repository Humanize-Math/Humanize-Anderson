import Critical.SpatialRestartOrbitInput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem OrbitSupply.costs (h : v.OrbitSupply y N J R C ξ C₁ α₁ f₀ K₀ A₀)
    (hy : -(scale j)/100 ≤ y) (hJ : T < J)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hu : FirstWindow B D₀ (scale j)) (hn : 1 ≤ N) (hl : N ≤ scale j) (hn' : scale j ≤ 2*N)
    (hw : 0 < Meter.arcWeight N j p z (count N))
    (hshort : v.ShortTerminal D₀ R T κ C) (hC : 0 ≤ C)
    (hbound : y ≤ -(2*β)*scale j) (hs : 1/Real.sqrt (scale j) ≤ β/2048)
    (hfree : ∀ {x : State} {u : ℝ}, Trajectory.Body.Safe β J (scale j) x →
      MeanPath.Interior (v.sample x) P R u → v.FreeLevel x)
    (hp₀ : v.Shot y) (hmass : v.ShortMass D₀ R T κ E) (hE : 0 ≤ E) (hE' : E < J)
    (hD : D₀ ≤ Tangent.Origin.root N) :
    v.PrefixRotatingCosts R T p z y N ξ J C₁ α₁ f₀ K₀ A₀ := by
  intro c hc' hd i hi a hm
  have hp := zero_lt_one.trans_le hn
  have hv := fun t ht => (hd t ht).1
  have hs' : 1/Real.sqrt (scale j) ≤ β/1024 := hs.trans (by linarith only [q.beta])
  have hx : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (physicalLine j p z c (count N) i t)‖ ≤ β/1024 :=
    fun t ht => (e.matrix_close (segment_mem hi ht)).trans (w.small.trans hs')
  have hk₀ := (at_node e hi).trans (w.small.trans hs)
  obtain ⟨_,_,_,hh⟩ := prefix_track hp₀ e w ht hs' hc' hv hi
  filter_upwards [hshort.estimate e w ht hc' hd hi hp hl hC,
    v.line_regular e w ht hc' hv hi,prefix_reader hp₀ e w ht hs' hc' hv hi,
    hh.derivative (μ:=law₀)] with r hc₀ h₂ h₄ h₃ hr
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
  have ht₀ := hc₀ hr _ (hf.arc_direction hkin)
  have he : v.OrbitSite f r (lineSlope j p z (count N) i r) y N σ J R C L :=
    ⟨hl,hn',hy,hbound,(hd _ hg).2,hsafe,fr,hf,div_pos hw hp,
      normalizedDirection_bound hp j p z _,hspeed,hs₀,
      (e.matrix_close hg).trans hu.range,OrbitSite.small_of_ends e hp hl hD hg,ht₀,
      arc_weight_small e hu.small (by linarith only [q.short]) hp hn' hi⟩
  obtain ⟨⟨d⟩,hp'⟩ := h (a:=anchor p z (count N) i)
    (Q:=v.prefixPulse y p z c (count N) i r) he fr.around.self_of_nhds hr hx hk₀
    hkin (h₃ hr) (h₄ hr).some (hh.marked hr)
  exact ⟨⟨d,fun _ _ _ => hp'⟩⟩

end Gauge
end Critical.Shield.Method.Vary

