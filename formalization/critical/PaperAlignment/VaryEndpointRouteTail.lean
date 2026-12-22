import PaperAlignment.VaryEndpointRouteTopCube
import Critical.TransitGateSecondUpper

/-! The half-speed launch at the first interior vertex, followed by
the last portion of the first strip and all of the next strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {p : Walk W m B f b k} {a V ρ H₀ : ℝ} (h : p.Control J A H r)
include h

theorem Control.top_quarter (hn : 0 < f.i.last+1-k)
    (ha : (p.plan A).Safe a) (hn₀' : Narrow β H (f.i.stopLength 1) r)
    (hnar : Narrow (β/2) H (f.i.stopLength 1) r) :
    ∀ j < (p.run.firstStrip h.last).n, ∀ u ∈ (p.run.firstStrip h.last).arc j,
      Trajectory.Body.Safe (β/2/2) J (-u) ((p.run.firstStrip h.last).piece (f.body a) j u) := by
  intro j hj u hm
  obtain ⟨hm₀,hM⟩ := Trajectory.StripChain.sizes hj hm
  have hs := h.stem (Nat.le_of_lt hn) ha.1 (fun i hi => ha.2 i (hi.trans (Nat.le_of_lt hn)))
  exact hnar hm₀ (hM.trans (f.i.stop_separation h.length (Nat.zero_le _)).2) h.clock
    (h.route_inside hn hs j hj u hm).1 (h.top_gates hn ha hn₀' j hj u hm).safe

theorem Control.top_forward
    (hs : GateSight W φ m.half B J b.B (f.i.stopLength 1) r)
    (hv : GateReserve (β/2) ρ (Critical.scale f.i.last) V r)
    (hn₀' : Narrow β H (f.i.stopLength 1) r)
    (hnar : Narrow (β/2) H (f.i.stopLength 1) r)
    (ha : (p.plan A).Safe a) :
    ∃ n : ℕ, (n:ℝ)*(V*(Critical.scale f.i.last+1)) ≤ Real.exp (-ρ*Critical.scale f.i.last)/32 ∧
      GateForward W φ m.half B J b.B (Critical.scale f.i.last) f.i.length V f.i.length (Critical.scale f.i.last)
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
  have hd : GateForward W φ m.half B J b.B (Critical.scale f.i.last) f.i.length V f.i.length (Critical.scale f.i.last)
      (c.node (f.body a) 0) (c.node (f.body a) j) (j-0) :=
    fun {_ _ _} => hs.forward hf (by linarith only [h.beta,q.beta]) (f.i.stop_separation h.length (Nat.zero_le _)).2
      (Nat.zero_le j) hj ht he (hv.speed _ (by linarith only [hs₂,hs₁])) le_rfl hs₂
      le_rfl hu.le (Or.inr ⟨2^f.i.last,by simp [Critical.scale]⟩) (h.top_quarter hn ha hn₀' hnar)
  rw [hx a,Nat.sub_zero] at hd
  refine ⟨j,hv.sum _ ?_,hd⟩
  have hj' : (j:ℝ) ≤ c.n := Nat.cast_le.mpr hj
  linarith only [hc,hj',Nat.cast_nonneg (α:=ℝ) j]

theorem Control.top_target {rates : Contact.Rates} {D : ℝ}
    (hs : GateSight W φ m.half B J b.B (f.i.stopLength 1) r)
    (hs' : GateSight W φ m.half B J b.B (Critical.scale f.i.last) r)
    (hn₀' : Narrow β H (f.i.stopLength 1) r)
    (hnar : Narrow (β/2) H (f.i.stopLength 1) r)
    (hw : GateWindow W φ m.half B J b.B (Critical.scale f.i.last))
    (hv : GateReserve (β/2) ρ (Critical.scale f.i.last) V r)
    (ha : (p.plan A).Safe a) (hρ : 0 < ρ)
    (hg : GateStage W φ m B J b.B A H₀ (f.i.stopLength 2) r)
    (hn₁ : 1 < f.i.last+1-k)
    (hactive : ActivePoint φ W q.half.half m.half.half B D rates
      (record f.i.length_pos (f.body a)))
    (hcost : rates.height φ (β/2/2) D ≤ b.B/10) :
    ∃ ξ, GateTarget β (f.i.stopLength 2) b.B ξ ∧
      GateAt W φ m.half B b.B (-β*f.i.stopLength 2) ξ 0 (Critical.scale f.i.last)
        (h.topState a) := by
  obtain ⟨n,hc,hd⟩ := h.top_forward hs hv hn₀' hnar ha
  have hn : 0 < f.i.last+1-k := Nat.zero_lt_of_lt hn₁
  let c := p.run.firstStrip h.last
  have hh := h.top_quarter hn ha hn₀' hnar
  have hleft := hh 0 (h.follows 0 hn).1 _ (left_mem_Icc.mpr (c.le 0))
  rw [Trajectory.StripChain.left,Trajectory.StripChain.start,neg_neg,
    Trajectory.StripChain.initial] at hleft
  have ht := p.run.cut_valid h.length h.last
  have hright := hh _ ht.1 _ ht.2
  rw [neg_neg] at hright
  let g := (hw.have_gauges _ le_rfl).some
  have hsafe : Trajectory.Body.Safe (β/2/2) J (Critical.scale f.i.last) (h.topState a) :=
    hright
  have hp := (g.sample (h.topState a)).i.variance_pos
  have hclock := hw.clock le_rfl hsafe g
  obtain ⟨hl,hu⟩ := f.i.dyadic h.length
  obtain ⟨ζ,hi,hζ⟩ := hw.same_input hl hu hleft hp hclock hactive hcost
  have ht' : GateTarget (β/2) (Critical.scale f.i.last) b.B ζ := ⟨_,hp,hclock,hζ⟩
  have he : (n:ℝ)*(V*(Critical.scale f.i.last+1))+0 ≤ 1 := by
    have hu' := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hρ.le) (Critical.scale_pos f.i.last).le)
    linarith only [hu',hc]
  have ho := hd (hw.rules ht' hu (hs'.rays hw.positive) hv.budget) hi he
  have hlen : Critical.scale f.i.last = 2*f.i.stopLength 2 := by
    rw [Cutoff.stopLength,mul_comm,← Critical.scale_succ,
      Nat.sub_add_cancel (show 1 ≤ f.i.last by have := h.last;omega)]
  exact hg.window.rebase hw hlen (h.top_safe ha hn₀') hsafe g hζ ho he

theorem Control.top_tail
    (hs : GateSight W φ m B J b.B (f.i.stopLength 1) r)
    (hs' : GateSight W φ m B J b.B (f.i.stopLength 2) r)
    (hv : GateReserve β ρ (f.i.stopLength 2) V r)
    (ha : (p.plan A).Safe a) (hn₀' : Narrow β H (f.i.stopLength 1) r)
    (hn₁' : Narrow β H (f.i.stopLength 2) r) :
    ∃ n : ℕ, (n:ℝ)*(V*(f.i.stopLength 2+1)) ≤ Real.exp (-ρ*f.i.stopLength 2)/32 ∧
      GateRoute W φ m B J b.B (f.i.stopLength 2) (Critical.scale f.i.last) V (Critical.scale f.i.last) (f.i.stopLength 2)
        (h.topState a) (p.state 2 a) n := by
  have hn : 1 < f.i.last+1-k := by have := h.last;omega
  have hn₀ : 0 < f.i.last+1-k := Nat.zero_lt_of_lt hn
  let c := p.run.firstStrip h.last
  let d := p.run.chain 1 hn
  have hf : r.Follows c := h.follows 0 hn₀
  have hf' : r.Follows d := h.follows 1 hn
  obtain ⟨j,hj,he,hx⟩ := h.top_node
  have h₀ := f.i.stop_separation h.length (Nat.zero_le _)
  have h₁ := f.i.stop_separation h.length (show 1 ≤ f.i.last by have := h.last;omega)
  have hp : 0 < f.i.stopLength 2 := (p.run.gauge 1 hn).pos
  have hk : 0 < f.i.stopLength 1 := (p.run.gauge 0 hn₀).pos
  have h₃ : f.i.stopLength 1 ≤ Critical.scale f.i.last := by
    rw [Cutoff.stopLength];linarith only [(f.i.dyadic h.length).2]
  have h₄ : Critical.scale f.i.last ≤ 2*f.i.stopLength 2 := by
    rw [Cutoff.stopLength,← show Critical.scale (f.i.last-1)*2 = Critical.scale f.i.last by
      rw [← Critical.scale_succ, Nat.sub_add_cancel (show 1 ≤ f.i.last by have := h.last;omega)]]
    exact le_of_eq (mul_comm _ _)
  have h₅ : f.i.stopLength 2 ≤ f.i.stopLength 1 := by linarith only [h₁.1,hp]
  have hb := h.beta
  have hd := hs.route hf hb h₀.2 hj le_rfl he c.stop
    (hv.speed _ (by linarith only [h₅,hp])) h₅ (by linarith only [h₅,hk])
    le_rfl h₄ (Or.inl h₅) (h.top_gates hn₀ ha hn₀')
  have hd' := hs'.route hf' hb h₁.2 (Nat.zero_le d.n) le_rfl d.start d.stop
    (hv.speed _ (by linarith only [hp])) le_rfl (by linarith only [hp])
    h₃ h₄ (Or.inl le_rfl) (h.route_gates hn (h.stem (Nat.le_of_lt hn) ha.1 (fun i hi => ha.2 i (hi.trans (Nat.le_of_lt hn)))) hn₁')
  rw [hx a] at hd
  rw [Nat.sub_zero] at hd'
  have he' : c.node (f.body a) c.n = d.node (p.state 1 a) 0 := (p.next hn₀ a).symm
  have he'' : d.node (p.state 1 a) d.n = p.state 2 a := (p.next hn a).symm
  rw [he'] at hd
  rw [he''] at hd'
  refine ⟨_,hv.sum _ ?_,hd.join hd'⟩
  have hc := gate_count hf hk h₁.2 (f.body a)
  have hc' := gate_count hf' hp (show f.i.stopLength 2 ≤ 2*f.i.stopLength 2 by
    linarith only [hp]) (p.state 1 a)
  rw [Nat.cast_add]
  linarith only [hc,hc',Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le c.n j)]

theorem Control.top_next {ξ : ℝ}
    (hs : GateSight W φ m B J b.B (f.i.stopLength 1) r)
    (hs' : GateSight W φ m B J b.B (f.i.stopLength 2) r)
    (hv : GateReserve β ρ (f.i.stopLength 2) V r)
    (ha : (p.plan A).Safe a)
    (hn₀' : Narrow β H (f.i.stopLength 1) r)
    (hn₁' : Narrow β H (f.i.stopLength 2) r)
    (hg : GateStage W φ m B J b.B A H₀ (f.i.stopLength 2) r)
    (hρ : 0 < ρ) (hβ : ρ < β/120)
    (hn : 1 < f.i.last+1-k) (w : Gauge W φ m B (f.i.stopLength 2))
    (hξ : GateTarget β (f.i.stopLength 2) b.B ξ)
    (hi : GateAt W φ m.half B b.B (-β*f.i.stopLength 2) ξ 0 (Critical.scale f.i.last)
      (h.topState a)) :
    Descent.HeldAt W φ m B J b.B (f.i.stopLength 2) (Critical.scale f.i.last)
      (h.topState a) (w.mark (p.state 2 a)) ρ := by
  obtain ⟨n,hc,hd⟩ := h.top_tail hs hs' hv ha hn₀' hn₁'
  have hleft := h.top_safe ha hn₀'
  have hs' := h.stem (Nat.le_of_lt hn) ha.1 (fun i hi => ha.2 i (hi.trans (Nat.le_of_lt hn)))
  have hh := h.route_gates hn hs' hn₁'
  have hx := (h.land hn hs').2.1
  let c := p.run.chain 1 hn
  have h₀ : 0 < c.n := (h.follows 1 hn).1
  have hright : Trajectory.Body.Safe (β/2) J (f.i.stopLength 2) (p.state 2 a) := by
    have hu := (hh (c.n-1) (Nat.sub_lt h₀ Nat.one_pos) _
      (right_mem_Icc.mpr (c.le _))).safe
    rw [Trajectory.StripChain.right,Nat.sub_add_cancel h₀,Trajectory.StripChain.stop,
      neg_neg] at hu
    rw [p.next hn]
    exact hu
  have he : Critical.scale f.i.last = 2*f.i.stopLength 2 := by
    rw [Cutoff.stopLength,mul_comm,← Critical.scale_succ,
      Nat.sub_add_cancel (show 1 ≤ f.i.last by have := h.last;omega)]
  have g := hg
  exact hd.upper g.window g.links g.rays hv.budget hρ hβ hc
    (by linarith only [he,g.window.positive]) he.le hleft hright (g.works _) hx hξ hi

end Walk
end Critical.Shield.Method.Vary.MatrixStart
