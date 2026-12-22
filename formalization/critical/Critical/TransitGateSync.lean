import Critical.TransitReach
import Critical.TransitGateReturn
import Critical.AlarmHalfRepeat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateSyncInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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



private theorem twice_margin {i : Cutoff} {h : 0 < (⌊i.length⌋₊:ℝ)}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
    {w : Mesh q.setup M (micro L B i)}
    (hh : Margin (physical W φ m L B M i c x hG h w) P y R) :
    Margin (physical W φ m.half L B (2*M) i c x hG h (Half.twice w)) P y R := by
  intro j hj t ht ht'
  rw [← Half.same_height (m := m) (W := W) (φ := φ) (hG := hG)
    (hn := h) (r₁ := w) (x := x) (c := c) j t]
  exact hh j hj t ht ht'

theorem Gauge.half_margin (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (hy : y ≤ -β*M) (h : Margin (v.sample z) P y R) :
    Margin (g.sample z) P y R := by
  let d := record v.pos z
  let f := g.old z (Half.twice (v.mesh z))
  have hs : Sync (g.sample z) f := g.sync z (Half.twice (v.mesh z))
  have hn : y < (g.sample z).r.logPoint (g.sample z).r.k := by
    rw [g.terminal]
    linarith only [hy,mul_pos q.beta v.pos]
  have hb : y ≤ f.r.logPoint f.r.k := by
    refine le_trans ?_ (g.old_terminal z (Half.twice (v.mesh z))).ge
    linarith only [hy]
  rw [Gauge.margin_through]
  apply Sync.through_inclusive hs hn hb
  rw [← Gauge.margin_through]
  exact twice_margin (W := W) (φ := φ) (m := m) (hG := matrixCube_of_upper d.symm d.cube)
    (h := (v.start z).good.2.1.1) (w := v.mesh z) (c := d.c)
    (x := d.i.y*Real.sqrt d.G.det/d.i.length-1) h

theorem half_start (g : Gauge W φ m.half B M)
    (hb : 2*β ≤ 1) (hl : L ≤ 2*M) : g.grid.logPoint 0 ≤ -β*L := by
  have hh := g.start 0
  have hm := Seed.micro_top hh.hl hh.hb hb g.pos.le (record_length g.pos 0).ge
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),g.grid.start]
  rw [Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (micro_pos hh.hl hh.hb _)),Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,hm.trans ?_⟩
  rw [sq,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl q.beta.le]

structure GateState (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R L M : ℝ) (z : State) : Prop where
  safe : Trajectory.Body.Safe (β/2) J M z
  early : ∀ g : Gauge W φ m.half B M, Margin (g.sample z) P (-β*L) R

def Narrow (β H N : ℝ) (r : Rules) : Prop :=
  ∀ {M J ξ : ℝ} {z : State}, N ≤ M → M ≤ 2*N → |ξ| ≤ H →
    Balanced ξ r.accumulated r.δ N M z → Trajectory.Body.Safe β J M z →
      Trajectory.Body.Safe (β/2) J M z

theorem narrow_eventually (r : Rules) (hβ : 0 < β) (hb : β ≤ 1) (H : ℝ) :
    ∀ᶠ N in atTop, Narrow β H N r := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    (Seed.relative_clock (show 0 < β/1000 by positivity) (clockCost r.accumulated r.δ + H))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4:ℝ)] with N hT h
  intro M J ξ z hm _ hu hg hs
  have he := ht M (hT.trans hm) _ (hs.clock_lower hb (h.trans hm))
  have hr := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [h] : 1 ≤ N)
    (neg_nonpos.mpr r.power.le)
  have hc := hg.tuned.trans (mul_le_of_le_one_right (clockCost_pos r.positive r.power).le hr)
  have hd := abs_sub_le (deviation M z) ξ 0
  rw [sub_zero,sub_zero] at hd
  refine ⟨hs.toInside,hs.bound,?_,hs.small⟩
  rw [show 2*(β/2)/1000 = β/1000 by ring]
  exact he (hd.trans (add_le_add hc hu))

theorem PairTests.gate_at {U : ℕ → ℝ → Prop} {F : ℕ → ℝ × State × State → ℝ}
    {w : Gauge W φ m B N} {ξ H : ℝ}
    (h : PairTests s w x J R (-β*L) u i p r U F)
    (hc : StripReady β H N r) (hf : r.Follows p)
    (hl : (4/3)*N ≤ L) (hl' : L ≤ 2*N) (he : |ξ| ≤ H)
    (hx : Balanced ξ r.accumulated r.δ L L x) (hg : Gain W φ m B J R A N r)
    (hn : Narrow β H N r) (hj : j < p.n) (ht : t ∈ p.arc j) :
    GateState W φ m B J R L (-t) (p.piece x j t) := by
  obtain ⟨ht',hb⟩ := h.close hc hf hl hl' he hx
  have hu := (ht'.gate hg (hf.2.1 x).count hl').reach hj ht
  obtain ⟨v,l,hp,hread,_⟩ := ht'.within j hj t ht hu
  obtain ⟨hm,hM⟩ := StripChain.sizes hj ht
  have hh := h.toMonitor.consequence hg (hf.2.1 x).count hl' hj ht hu rfl hp hread
  refine ⟨hn hm (hM.trans hl') he (hb j hj t ht hu) hp.valid,?_⟩
  exact fun g => v.half_margin g
    (mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr q.beta.le)) hh.1

end Critical.Shield.Method.Vary

