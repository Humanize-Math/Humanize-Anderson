import Critical.TransitArcVisitAtCenter
import Critical.TransitArcVisitPurchase
import Critical.TransitArcVisitCells
import Critical.TransitSweepLedger
import Critical.TransitFilteredLedger

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcVisitReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}


variable {a₀ : State} {c : ℝ}



variable [StandardBorelSpace Ω] [Nonempty Ω]

structure VisitReady (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ κ M C c : ℝ) : Prop where
  positive : 0 < J
  large : 1 ≤ V
  early : 8*d.s.β ≤ γ
  small : γ ≤ 1/1000
  size : 24 ≤ M
  price : 4*crudePrice m + 2 ≤ M
  middle : ∀ L, M - 1 ≤ L → Nonempty (Gauge W φ m B L) ∧ Nonempty (Gauge W φ m.half B L)
  surface : ∀ A, M ≤ A → ∀ g : Gauge W φ m B A,
    g.Account (Real.exp (2*A)) ∧ g.SiteAlarms J V ∧ Board.FilteredReady g C c J V
  relay : ∀ A, M ≤ A → Shot.Sparse.FixedRelay W φ m B A
  absorb : ∀ A, M ≤ A → ∀ D, D ≤ 4*(1+C)*Real.exp (-6*A/25) →
      Real.exp (A/8)*D + Real.exp (-A/7) ≤ Real.exp (-A/9)
  center : ∀ A, M ≤ A → ∀ {w : Input} {g : Gauge W φ m B A}, A ≤ -w.1 →
      ∀ {y : ℝ} (_p : g.Shot y) (h : g.Room w),
        h.Exclusion (g.grid.firstFace y) (crudePrice m) →
        (ν₀).real (h.safe (g.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A)
  target : ∀ N, M/4 ≤ N → ∀ {L a b : ℝ} {n : ℕ} {u : Input},
      Visit W φ m B J V N M L n a b u → u.1 ∈ Ioo a b →
      ∀ (z : Station W φ m B γ N n) (hu : z.gauge.Room u),
        (ν₀).real (hu.safe (z.gauge.grid.firstFace (-γ*N)))ᶜ ≤
          Real.exp (-(crudePrice m.half+2)*(n:ℝ))
  estimate : ∀ N, M/4 ≤ N → VisitEstimate W φ m B γ κ N

theorem visit_ready (m : Method s.setup) (C c : ℝ) (hj : 0 < J) (hv : 1 ≤ V)
    (hb : 8*d.s.β ≤ γ) (hu : γ ≤ 1/1000) (hk : 0 < κ) (hk' : 400000*κ ≤ γ)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m B A))
    (htrip : PaddedTriple W φ m B J V)
    (hc : ∀ᶠ N in atTop, Core W φ m.half B J V N)
    (hclip : OffBall.Clipping W φ (crudePrice m + 2) (B/2))
    (hclip' : OffBall.Clipping W φ (crudePrice m.half + 2) (B/2))
    (hs : ∀ᶠ A in atTop, ∀ g : Gauge W φ m B A, g.SiteAlarms J V) :
    ∀ᶠ M in atTop, VisitReady W φ m B J V γ κ M C c := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hg.and htrip.middle)
  obtain ⟨U,hu'⟩ := eventually_atTop.mp ((Gauge.account W φ m B).and (hs.and
    (Board.filtered_ready C c hj (zero_lt_one.trans_le hv) htrip)))
  obtain ⟨D,hd⟩ := eventually_atTop.mp ((Shot.Sparse.fixed_relay W φ m B).and
    ((Shooting.pad_absorb C).and (visit_center_safe W φ m hclip)))
  obtain ⟨E,he⟩ := eventually_atTop.mp
    ((visit_safe m htrip.middle hc hclip' (zero_le_one.trans hv) (γ:=γ)
      (by linarith only [s.beta,hb])).and (visit_estimate W φ m B hu hk hk'))
  filter_upwards [eventually_ge_atTop (T+1),eventually_ge_atTop U,eventually_ge_atTop D,
    eventually_ge_atTop (4*E),eventually_ge_atTop (24:ℝ),
    eventually_ge_atTop (4*crudePrice m+2)] with M hT hU hD hE hM hp
  refine ⟨hj,hv,hb,hu,hM,hp,fun L hL => ht L (by linarith only [hL,hT]),
    fun A hA g => ?_,fun A hA => (hd A (hD.trans hA)).1,
    fun A hA => (hd A (hD.trans hA)).2.1,fun A hA => (hd A (hD.trans hA)).2.2,?_,?_⟩
  · obtain ⟨hb,hs',hr⟩ := hu' A (hU.trans hA)
    exact ⟨hb g,hs' g,hr g⟩
  · intro N hN L a b n u h hi z hz
    exact (he N (by linarith only [hN,hE])).1 h hi z hz
  · intro N hN
    exact (he N (by linarith only [hN,hE])).2


end Batch
end Critical.Shield.Method.Vary
