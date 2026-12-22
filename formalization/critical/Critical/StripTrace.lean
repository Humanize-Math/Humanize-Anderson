import Critical.StripGate
import Critical.StripMonitor

/-! Local conditions along a strip. The cap only needs a neighborhood
extension at a point where its strictly improved bound holds. -/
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
    {w : Gauge W φ m B N}

structure Trace (s : Gauge W φ m B L) (w : Gauge W φ m B N)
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
      (Margin (v.sample z) P y R → ∀ᶠ h in 𝓝[p.arc j] t, U j h)
  finish : ∀ j, j+1 = p.n → p.Until U j (-N) →
    ∃ l : ℕ, CheckAt w (p.node x p.n) J R y l ∧
      |w.read (p.node x p.n) l y - p.seen x F j (-N)| ≤ cost r N

theorem Trace.gate (h : Trace s w x J R y u i p r U F)
    (hg : Gain W φ m B J R A N r) (hc : (p.n:ℝ) ≤ r.K*N^5) (hl : L ≤ 2*N) :
    p.Gate U := by
  refine ⟨h.closed,h.first,?_⟩
  intro j hj t ht hu
  obtain ⟨v,l,hv,he,ho⟩ := h.within j hj t ht hu
  exact ho (h.toMonitor.consequence hg hc hl hj ht hu rfl hv he).1

theorem Gauge.terminal (v : Gauge W φ m B M) (z : State) :
    (v.sample z).r.logPoint (v.sample z).r.k = -β*M :=
  final_radius (v.sample z)

theorem Trace.arrival (h : Trace s w x J R y u i p r U F)
    (hg : Gain W φ m B J R A N r) (hf : r.Follows p) (hl : L ≤ 2*N) (hy : y < -β*N) :
    Trajectory.Body.Safe β J N (p.node x p.n) ∧
      Nonempty (Transfer (w.sample (p.node x p.n)) P R A u y) := by
  have hc := (hf.2.1 x).count
  have he := Nat.sub_add_cancel hf.1
  have hj : p.n-1 < p.n := Nat.sub_lt hf.1 Nat.one_pos
  have ht : -N ∈ p.arc (p.n-1) := by
    have hh := right_mem_Icc.mpr (p.le (p.n-1))
    change p.time (p.n-1+1) ∈ p.arc (p.n-1) at hh
    rwa [he,p.stop] at hh
  have hu := (h.gate hg hc hl).reach hj ht
  obtain ⟨l,hv,hz⟩ := h.finish _ he hu
  refine ⟨hv.valid,(h.toMonitor.consequence hg hc hl hj ht hu (neg_neg _).symm hv hz).2 ?_⟩
  rwa [w.terminal]

end Critical.Shield.Method.Vary
