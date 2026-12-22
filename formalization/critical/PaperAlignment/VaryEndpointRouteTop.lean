import PaperAlignment.VaryEndpointRouteGate
import Critical.TransitGatePortion

/-! The first dyadic cut of a physical walk with a matrix at entry. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteTopFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}



namespace Walk
open Trajectory.Chart
variable {p : Walk W m B f b k} {a V ρ : ℝ} {rates : Contact.Rates}

def Control.topState (h : p.Control J A H r) (a : ℝ) : State :=
  (p.run.firstStrip h.last).piece (f.body a) (p.run.cutIndex h.length h.last)
    (-Critical.scale f.i.last)

theorem Control.top_node (h : p.Control J A H r) :
    let a := p.run.firstStrip h.last
    ∃ j ≤ a.n, a.time j = -Critical.scale f.i.last ∧ ∀ x : ℝ,
      a.node (f.body x) j = h.topState x := by
  intro a
  let l := p.run.cutIndex h.length h.last
  obtain ⟨hl,ht⟩ := p.run.cut_valid h.length h.last
  obtain ⟨b,hb,_⟩ := (h.follows 0 (by have := h.last; omega)).2.2 _ hl
  have he : a.time l = -Critical.scale f.i.last ∨ a.time (l+1) = -Critical.scale f.i.last := by
    have hu : a.time l ≤ -Critical.scale f.i.last := ht.1
    have hv : -Critical.scale f.i.last ≤ a.time (l+1) := ht.2
    have h₀ : -(b:ℝ)-1 ≤ a.time l ∧ a.time (l+1) ≤ -(b:ℝ) := hb.strip
    have hd : ((2^f.i.last : ℕ):ℝ) = Critical.scale f.i.last := by simp [Critical.scale]
    rcases le_or_gt (2^f.i.last : ℕ) b with h|h
    · have h' : ((2^f.i.last : ℕ):ℝ) ≤ b := by exact_mod_cast h
      right
      linarith only [hd,h',hv,h₀.2]
    · have h' : (b:ℝ)+1 ≤ ((2^f.i.last : ℕ):ℝ) := by exact_mod_cast h
      left
      linarith only [hd,h',hu,h₀.1]
  rcases he with he|he
  · refine ⟨l,hl.le,he,?_⟩
    intro x
    change a.node (f.body x) l = a.piece (f.body x) l (-Critical.scale f.i.last)
    rw [← he,a.left]
  · refine ⟨l+1,hl,he,?_⟩
    intro x
    change a.node (f.body x) (l+1) =
      a.piece (f.body x) l (-Critical.scale f.i.last)
    rw [← he,a.right]

theorem Control.top_gates (h : p.Control J A H r)
    (hn : 0 < f.i.last+1-k) (hz : (p.plan A).Safe a)
    (hnar : Narrow β H (f.i.stopLength 1) r) :
    ∀ j < (p.run.firstStrip h.last).n, ∀ t ∈ (p.run.firstStrip h.last).arc j,
      GateState W φ m B J b.B f.i.length (-t)
        ((p.run.firstStrip h.last).piece (f.body a) j t) :=
  h.route_gates hn (h.stem (Nat.le_of_lt hn) hz.1 (fun i hi => hz.2 i (hi.trans (Nat.le_of_lt hn)))) hnar

theorem Control.top_route (h : p.Control J A H r)
    (hs : GateSight W φ m B J b.B (f.i.stopLength 1) r)
    (hv : GateReserve β ρ (Critical.scale f.i.last) V r)
    (hz : (p.plan A).Safe a) (hnar : Narrow β H (f.i.stopLength 1) r) :
    ∃ n : ℕ, (n:ℝ)*(V*(Critical.scale f.i.last+1)) ≤ Real.exp (-ρ*Critical.scale f.i.last)/32 ∧
      GateRoute W φ m B J b.B (Critical.scale f.i.last) f.i.length V f.i.length (Critical.scale f.i.last)
        (f.body a) (h.topState a) n := by
  have hn : 0 < f.i.last+1-k := by have := h.last;omega
  let c := p.run.firstStrip h.last
  have hf : r.Follows c := h.follows 0 hn
  obtain ⟨j,hj,he,hx⟩ := h.top_node
  obtain ⟨hl,hu⟩ := f.i.dyadic h.length
  have hp := Critical.scale_pos f.i.last
  have hs₁ : 0 < f.i.stopLength 1 := (p.run.gauge 0 hn).pos
  have hs₂ : Critical.scale f.i.last ≤ (4/3)*f.i.stopLength 1 := by
    rw [Cutoff.stopLength];linarith only [hl]
  have hs₃ : f.i.stopLength 1 ≤ Critical.scale f.i.last := by
    rw [Cutoff.stopLength];linarith only [hu]
  have hc := gate_count hf hs₁ (show f.i.stopLength 1 ≤ 2*Critical.scale f.i.last by linarith only [hs₃,hp])
    (f.body a)
  have ht : c.time 0 = -f.i.length := c.start
  have hd := hs.route hf h.beta (f.i.stop_separation h.length (Nat.zero_le _)).2
    (Nat.zero_le j) hj ht he (hv.speed _ (by linarith only [hs₂,hs₁])) le_rfl hs₂
    le_rfl hu.le (Or.inr ⟨2^f.i.last,by simp [Critical.scale]⟩) (h.top_gates hn hz hnar)
  rw [hx a,Nat.sub_zero] at hd
  refine ⟨j,hv.sum _ ?_,hd⟩
  have hj' : (j:ℝ) ≤ c.n := Nat.cast_le.mpr hj
  linarith only [hc,hj',Nat.cast_nonneg (α:=ℝ) j]

theorem Control.top_safe (h : p.Control J A H r)
    (hz : (p.plan A).Safe a) (hnar : Narrow β H (f.i.stopLength 1) r) :
    Trajectory.Body.Safe (β/2) J (Critical.scale f.i.last) (h.topState a) := by
  have hn : 0 < f.i.last+1-k := by have := h.last;omega
  have ht := p.run.cut_valid h.length h.last
  have hh := ((h.top_gates hn hz hnar) _ ht.1 _ ht.2).safe
  rw [neg_neg] at hh
  exact hh

theorem Control.top_held (h : p.Control J A H r)
    (hs : GateSight W φ m B J b.B (f.i.stopLength 1) r)
    (hv : GateReserve β ρ (Critical.scale f.i.last) V r)
    (hz : (p.plan A).Safe a) (hnar : Narrow β H (f.i.stopLength 1) r)
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    {H₀ : ℝ} (hg : GateStage W φ m B J b.B A H₀ (Critical.scale f.i.last) r)
    (ha : ActivePoint φ W q.half.half m.half.half B R rates
      (record f.i.length_pos (f.body a)))
    (hH : rates.height φ (β/2/2) R ≤ b.B/10)
    (w : Gauge W φ m B (Critical.scale f.i.last)) :
    Descent.HeldAt W φ m B J b.B (Critical.scale f.i.last) f.i.length (f.body a)
      (w.mark (h.topState a)) ρ := by
  obtain ⟨n,hc,hd⟩ := h.top_route hs hv hz hnar
  have hn : 0 < f.i.last+1-k := by have := h.last;omega
  let c := p.run.firstStrip h.last
  have hleft := ((h.top_gates hn hz hnar) 0 (h.follows 0 hn).1 _ (left_mem_Icc.mpr (c.le 0))).safe
  rw [Trajectory.StripChain.left,Trajectory.StripChain.start,neg_neg,
    Trajectory.StripChain.initial] at hleft
  have hright := h.top_safe hz hnar
  have hsafe : Trajectory.Body.Safe β J (Critical.scale f.i.last) (h.topState a) :=
    ⟨hright.toInside,hright.bound,hright.clock.trans (by linarith only [q.beta]),hright.small⟩
  obtain ⟨hl,hu'⟩ := f.i.dyadic h.length
  have hv' := (w.sample (h.topState a)).i.variance_pos
  have hc' := (hg.works w).clock _ hsafe
  obtain ⟨z,hi,ht⟩ := hg.window.closed_input hl hu'.le hleft hv' hc' ha hH
  have ht' : GateTarget β (Critical.scale f.i.last) b.B z := ⟨_,hv',hc',ht⟩
  exact hd.upper hg.window hg.links hg.rays hv.budget hρ hβ hc hl hu'.le hleft hright
    (hg.works w) hsafe ht' hi

end Walk
end Critical.Shield.Method.Vary.MatrixStart
