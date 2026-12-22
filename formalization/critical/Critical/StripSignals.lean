import Critical.StripIncoming

/-! Local comparisons of the physical observables. No global
continuation, control on failed trajectories, or auxiliary choice
of a barrier is assumed. -/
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

variable {F : ℕ → ℝ × State × State → ℝ} {w : Gauge W φ m B N}
local notation "kept" => Kept W φ m B J R (-β*L) p x

structure Signals (s : Gauge W φ m B L) (x : State) (J R u : ℝ) (i : ℕ)
    (p : StripChain State (-L) (-N)) (r : Rules)
    (F : ℕ → ℝ × State × State → ℝ) : Prop
    extends Monitor s x J R (-β*L) u i p r (Kept W φ m B J R (-β*L) p x) F where
  measured : ∀ j < p.n, ∀ t ∈ p.arc j, p.Until (Kept W φ m B J R (-β*L) p x) j t →
    ∀ {M : ℝ}, M = -t → ∀ v : Gauge W φ m B M,
      let z := p.piece x j t
      Trajectory.Body.Safe β J M z → Through (v.sample z) P (-β*L) R →
        ∃ l, Face (v.sample z) (-β*L) l ∧
          |v.read z l (-β*L) - p.seen x F j t| ≤ cost r N
  pair : ∀ j < p.n, ∀ t ∈ p.arc j, p.Until (Kept W φ m B J R (-β*L) p x) j t →
    Trajectory.Body.Safe β J (-t) (p.piece x j t) →
    p.Paired r x (Kept W φ m B J R (-β*L) p x) j t
  incoming : ∀ j < p.n, ∀ t ∈ p.arc j, p.Until (Kept W φ m B J R (-β*L) p x) j t →
    t = p.time j → ∀ (v : Gauge W φ m B (-t)) (l : ℕ),
      CheckAt v (p.piece x j t) J R (-β*L) l →
      ∀ g : Gauge W φ m B (-p.time (j+1)), Incoming g v (p.piece x j t) (-β*L) R

theorem Signals.within (h : Signals s x J R u i p r F) (e : Tube W φ m B J R N)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hj : j < p.n) (ht : t ∈ p.arc j) (hu : p.Until kept j t) :
    ∃ (v : Gauge W φ m B (-t)) (l : ℕ),
      let z := p.piece x j t
      CheckAt v z J R (-β*L) l ∧
      |v.read z l (-β*L) - p.seen x F j t| ≤ cost r N ∧
      p.Paired r x kept j t ∧
      (Trajectory.Body.Strict β (-t) z → Margin (v.sample z) P (-β*L) R →
        ∀ᶠ h in 𝓝[p.arc j] t, kept j h) := by
  obtain ⟨hn,hm⟩ := StripChain.sizes hj ht
  obtain ⟨hprev,hz⟩ := hu.at_time le_rfl ht le_rfl
  obtain ⟨v,hv⟩ := hz.2
  obtain ⟨l₀,h₀⟩ := e.measure hn hz hv hb hm hl
  obtain ⟨l,hl',he⟩ := h.measured _ hj _ ht hu rfl v h₀.valid hv
  have hc : CheckAt v (p.piece x j t) J R (-β*L) l := ⟨h₀.valid,hv,hl'⟩
  refine ⟨v,l,hc,he,h.pair _ hj _ ht hu h₀.valid,?_⟩
  intro hs hr
  have hd := e.arc (x := x) hf (le_refl (-β*L)) hj
  let g := (hd.gauges _ le_rfl).some
  have hh := e.resume hd hn ht g v hc hs hr (fun htime => h.incoming _ hj _ ht hu htime v l hc g)
  exact hh.mono fun _ h' => ⟨hprev,h'⟩

end Critical.Shield.Method.Vary
