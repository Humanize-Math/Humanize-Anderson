import Critical.StripPaired
import Critical.StripTrace

/-! Continuation of the three simultaneous barriers. Conditional on the
two local observations, neither the clock, nor the matrix, nor the cap
can be the first failing bound. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {F : ℕ → ℝ × State × State → ℝ} {U : ℕ → ℝ → Prop}
    {w : Gauge W φ m B N} {ξ H : ℝ}

structure StripReady (β H N : ℝ) (r : Rules) : Prop where
  range : β ≤ 1
  rate : r.δ < 1/4
  prices : r.Calibrated N
  interior : ∀ {M J ξ : ℝ} {z : State}, N ≤ M → M ≤ 2*N → |ξ| ≤ H →
    Balanced ξ r.accumulated r.δ N M z → Trajectory.Body.Safe β J M z →
      Trajectory.Body.Strict β M z

theorem prepare (r : Rules) (hr : r.δ < 1/4) (hβ : 0 < β) (hb : β ≤ 1) (H : ℝ) :
    ∀ᶠ N in atTop, StripReady β H N r := by
  filter_upwards [r.calibrate hr,balanced_strict r.positive r.power hβ hb H] with N h h'
  exact ⟨hb,hr,h,h'⟩

structure PairTests (s : Gauge W φ m B L) (w : Gauge W φ m B N)
    (x : State) (J R y u : ℝ) (i : ℕ) (p : StripChain State (-L) (-N)) (r : Rules)
    (U : ℕ → ℝ → Prop) (F : ℕ → ℝ × State × State → ℝ) : Prop
    extends Monitor s x J R y u i p r U F where
  closed : ∀ j < p.n, IsClosed {t ∈ p.arc j | U j t}
  first : ∀ j < p.n, p.Before U j → U j (p.time j)
  within : ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
    ∃ (v : Gauge W φ m B (-t)) (l : ℕ),
      let z := p.piece x j t
      CheckAt v z J R y l ∧
      |v.read z l y - p.seen x F j t| ≤ cost r N ∧
      p.Paired r x U j t ∧
      (Trajectory.Body.Strict β (-t) z → Margin (v.sample z) P y R →
        ∀ᶠ h in 𝓝[p.arc j] t, U j h)
  finish : ∀ j, j+1 = p.n → p.Until U j (-N) →
    ∃ l : ℕ, CheckAt w (p.node x p.n) J R y l ∧
      |w.read (p.node x p.n) l y - p.seen x F j (-N)| ≤ cost r N

theorem PairTests.close (h : PairTests s w x J R y u i p r U F)
    (hc : StripReady β H N r) (hf : r.Follows p)
    (hl : (4/3)*N ≤ L) (hl' : L ≤ 2*N) (he : |ξ| ≤ H)
    (hx : Balanced ξ r.accumulated r.δ L L x) :
    Trace s w x J R y u i p r U F ∧
      ∀ j < p.n, ∀ t ∈ p.arc j, p.Until U j t →
        Balanced ξ r.accumulated r.δ N (-t) (p.piece x j t) := by
  have hb (j) (hj : j < p.n) (t) (ht : t ∈ p.arc j) (hu : p.Until U j t) :
      Balanced ξ r.accumulated r.δ N (-t) (p.piece x j t) := by
    obtain ⟨v,l,hv,_,hp,_⟩ := h.within j hj t ht hu
    exact hp.balance hf hc.prices hc.rate hl hl' h.depart.valid hv.valid hc.range hj ht hu hx
  refine ⟨⟨h.toMonitor,h.closed,h.first,?_,h.finish⟩,hb⟩
  intro j hj t ht hu
  obtain ⟨v,l,hv,hd,_,ho⟩ := h.within j hj t ht hu
  obtain ⟨hm,hM⟩ := StripChain.sizes hj ht
  exact ⟨v,l,hv,hd,ho (hc.interior hm (hM.trans hl') he (hb j hj t ht hu) hv.valid)⟩

end Critical.Shield.Method.Vary
