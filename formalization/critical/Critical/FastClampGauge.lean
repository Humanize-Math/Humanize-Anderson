import Critical.FastClampMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastClampGaugeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Meter.Trace.Growth

/-- Only the endpoint boxes and the initial response are needed in
addition to the sampled projections and local activation estimates.
The variance at every intermediate grid point is controlled by these. -/
structure ModeChecks (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r K N δ D ξ : ℝ) where
  D₁ : ℝ
  C : ℝ
  ε : ℝ
  H : ℝ
  E : ℕ → ℝ
  F : ℕ → ℝ
  G : ℕ → ℝ
  control : Meter.Control D₁ C
  input : v.Preamble p z c k i r N D₁ ε H
  sector : Sector law₀ (v.physicalTable p z c k i r) (anchor p z k i)
    (Meter.arcWeight N j p z k) N D ξ ε H
  terminal : let b := v.physicalTable p z c k i r
             Meter.EndTests law₀ (v.samplesAt v.grid.k p z c k i) v.acquisition
               (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
               (b.P b.n) (Meter.arcWeight N j p z k) N D₁ ε H
  profiles : let b := v.physicalTable p z c k i r
              ∀ n < b.n, Meter.Trace.Remainder law₀ (b.d n) (b.t n) (b.t (n+1))
                (b.time n) (b.time (n+1)) (anchor p z k i) (normalizedDirection N j p z k)
                (b.P n) (Meter.arcWeight N j p z k / N) (E n)
  charges : v.GridCharges p z c k i r (normalizedDirection N j p z k)
    (Meter.arcWeight N j p z k / N) F G
  box_size : 2*D₁ ≤ K/2
  slope_size : H ≤ K/2
  paid : ∑ n ∈ Finset.range v.grid.k, balance E F G n ≤ (K/2)/N*(N^(-δ))/2
  error : C*(1+H)*ε ≤ (K/2)*(N^(-δ))



theorem ModeChecks.projection (h : v.ModeChecks p z c k i r K N δ D₀ ξ)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hp : v.Pulses p z c k i r)
    (hA : Meter.Trace.Near A) (hf : ReadyMesh β M₀ (K/2) A N δ)
    (hk : Ample (K/2)) (hl : N ≤ scale j) (hu : scale j ≤ 2*N)
    (hD : 0 ≤ D₀) (hD' : D₀ ≤ (K/2)/4)
    (hw : 0 < Meter.arcWeight N j p z k)
    (hm : ‖matrix p z (segmentAt k i r) - anchor p z k i‖ ≤ ((scale j)^4)⁻¹)
    (hd' : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r)) :
    Nonempty (v.Projection p z c k i r K N δ D₀ ξ) := by
  let S := v.physicalTable p z c k i r
  let a := anchor p z k i
  let L := normalizedDirection N j p z k
  let Z := Meter.arcWeight N j p z k
  have hn := hf.fine.positive
  have hv := v.table_valid e w hT hs hc hd hi hr
  obtain ⟨_,h₀⟩ := v.grid_frames (Nat.zero_le _) e w hT hs hc hd hi hr
  have hq := h.input.close hn hw hr hm hd' h₀ (hv.marked _ (Nat.zero_le _)) (hp _ (Nat.zero_le _))
  have hg : Geometry S a L N (net β M₀/N) := hf.fine.at_mesh e hi hl
  have ha : ‖a‖ ≤ Meter.radius := by
    have hh := Metric.mem_closedBall.mp hq.model.2
    rwa [dist_zero_right] at hh
  have he : ‖a‖ ≤ net β M₀/N := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hg.size
  obtain ⟨h₁,h₂,h₃⟩ := hf.rate hA hk ha he hg.direction
  have hx : 1 ≤ K/2 := by linarith only [hk.long]
  have hw' : S.time S.n - S.time 0 ≤ (K/2)*N := by
    apply v.travel_time.trans
    exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤3)).trans
      ((le_of_eq (show 3*(2*N)=6*N by ring)).trans (mul_le_mul_of_nonneg_right hk.long hn.le))
  have hstart : 2/(K/2) ≤ N*(S.data law₀ a L Z N).b 0 := by
    apply le_trans _ hq.model.1.1
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hx) h.control.positive,one_mul]
    exact h.box_size
  have hstop : N*(S.data law₀ a L Z N).b S.n ≤ (K/2)/4 := by
    have hh : 0 ≤ Meter.firstCost D₀ N ξ a := by unfold Meter.firstCost; positivity
    exact ((le_add_of_nonneg_right hh).trans h.sector.upper).trans hD'
  have hh : Meter.Trace.Growth.Cap S law₀ a L Z N (K/2) (net β M₀/N) A
      (N^(-δ)) h.E h.F h.G :=
    ⟨hA,hv,hg,h.profiles,h.paid,hf.width,hx,hf.large,hf.wire,ha,h₁,h₂,h₃,hw',
      hstart,hstop,hq.size.trans h.slope_size⟩
  have hj := h.charges.intervals e w hT hs hc hd hi hr hp rfl hh.connected
  exact ⟨⟨h.D₁,h.C,h.ε,h.H,h.E,h.F,h.G,h.control,h.input,h.sector,h.terminal,h.profiles,
    h.charges,hh.window hj,h.paid,h.error⟩⟩

end Gauge
end Critical.Shield.Method.Vary
