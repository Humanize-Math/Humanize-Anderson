import Critical.TransitArcClockSector
import Critical.TransitArcClockBands

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcClockAngularInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {S : Meter.Table Ω} {μ : Measure Ω} {Z ε H : ℝ}

def clockHeight (K : ℝ) :=
  max (K/2) (Meter.Trace.Growth.cap Meter.Trace.nearby.choose (K/2))

structure AngularWindow (β D K N ξ : ℝ) : Prop where
  width : 1+1024*clockHeight K ≤ D*N^ξ
  low : Meter.shellConstant*Meter.lowPrice β ≤ D*N^ξ

theorem angular_windows (hD : 0 < D₀) (hξ : 0 < ξ) (β K : ℝ) :
    ∀ᶠ j in atTop, ∀ N : ℝ, scale j ≤ 2*N → AngularWindow β D₀ K N ξ := by
  have hh : Tendsto (fun n : ℝ => D₀*n^ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).const_mul_atTop hD
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((hh.eventually
    (eventually_ge_atTop (1+1024*clockHeight K))).and (hh.eventually
    (eventually_ge_atTop (Meter.shellConstant*Meter.lowPrice β))))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n))] with j hj N hu
  obtain ⟨h₁,h₂⟩ := hn N (by linarith only [hj,hu])
  exact ⟨h₁,h₂⟩

structure AngularTests (μ : Measure Ω) (b : Meter.Table Ω) (a : Coordinates.Kinetic)
    (Z N D ξ β : ℝ) where
  size : 512/β ≤ D
  α : ℝ
  γ : ℝ
  price : Meter.shellConstant*α ≤ D*N^ξ
  fee : Meter.shellConstant*γ ≤ D*N^(2*ξ)*(Z/N)
  band : Meter.AngularBounds μ (b.d b.n) (b.t b.n) a (b.P b.n) N α γ

theorem AngularTests.bands [IsProbabilityMeasure μ] (h : AngularTests μ S a Z N D₀ ξ β)
    (hw : AngularWindow β D₀ K N ξ) (hb : 0 < β) (hn : 0 < N) (he : ε ≤ 1)
    (hu : S.t S.n ≤ 1) (hs : Meter.Safe (S.d S.n) (S.t S.n) a (S.t S.n/(β/2))) :
    Nonempty (TerminalBands μ S a Z N D₀ ξ ε (clockHeight K) β) := by
  refine ⟨⟨h.size,(add_le_add_right he _).trans hw.width,_,_,?_,h.fee,
    h.band.bands hu hs hb hn⟩⟩
  rcases le_total h.α (Meter.lowPrice β) with h₁ | h₂
  · rw [max_eq_right h₁]
    exact hw.low
  rw [max_eq_left h₂]
  exact h.price

theorem prefix_safe (g : v.Shot y) (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) :
    let S := v.prefixTable y p z c k i r
    Meter.Safe (S.d S.n) (S.t S.n) (anchor p z k i) (S.t S.n/(β/2)) := by
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)]
  have hu := segment_mem hi (Ioo_subset_Icc_self hr)
  have hb : β ≤ 1 := by linarith only [q.short]
  have hv := e.safe w hb hT (lt_add_one T) (_,_) ⟨hu,Ioo_subset_Icc_self (hd _ hu)⟩
  exact g.gap_prefix v hv.toInside (hv.small.trans hs) ((at_node e hi).trans (w.small.trans hs))

theorem prefix_time (hy : y ≤ -β*scale j) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r : ℝ) :
    let S := v.prefixTable y p z c k i r
    S.t S.n ≤ 1 := by
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)]
  have he : y ≤ 0 := hy.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) (scale_pos j).le)
  rw [RealAxis.HeatSymbol.time,neg_neg]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr he)

end Gauge
end Critical.Shield.Method.Vary
