import Critical.TransitGateSync
import Critical.TransitArcStation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance returnArcSyncInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem full_margin {i : Cutoff} {h : 0 < (⌊i.length⌋₊:ℝ)}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
    {w : Mesh q.setup M (micro L B i)}
    (hh : Margin (physical W φ m.half L B (2*M) i c x hG h (Half.twice w)) P y R) :
    Margin (physical W φ m L B M i c x hG h w) P y R := by
  intro j hj t ht ht'
  rw [Half.same_height (m := m) (W := W) (φ := φ) (hG := hG)
    (hn := h) (r₁ := w) (x := x) (c := c) j t]
  exact hh j hj t ht ht'

theorem Gauge.main_margin (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (hy : y < -β*M) (h : Margin (g.sample z) P y R) :
    Margin (v.sample z) P y R := by
  let d := record v.pos z
  let f := g.old z (Half.twice (v.mesh z))
  have hs : Sync (g.sample z) f := g.sync z (Half.twice (v.mesh z))
  have ht : Sync f (g.sample z) := ⟨hs.input.symm,hs.start.symm,hs.symbol.symm,
    fun j he => (hs.phase j (fun k hk => (he k hk).symm)).symm⟩
  have hn : y ≤ (g.sample z).r.logPoint (g.sample z).r.k := by
    rw [g.terminal]
    linarith only [hy,mul_pos q.beta v.pos]
  have hb : y < f.r.logPoint f.r.k := by
    refine lt_of_lt_of_le ?_ (g.old_terminal z (Half.twice (v.mesh z))).ge
    linarith only [hy]
  have he : Margin f P y R :=
    Gauge.margin_through.mpr (Sync.through_inclusive ht hb hn (Gauge.margin_through.mp h))
  exact full_margin (W := W) (φ := φ) (m := m) (hG := matrixCube_of_upper d.symm d.cube)
    (h := (v.start z).good.2.1.1) (w := v.mesh z) (c := d.c)
    (x := d.i.y*Real.sqrt d.G.det/d.i.length-1) he

theorem GateState.check {L M : ℝ} (h : GateState W φ m B J R L M z)
    (hr : 0 ≤ R) (hb : 2*β ≤ 1) (hm : M < L) (hl : L ≤ 2*M)
    (v : Gauge W φ m B M) (g : Gauge W φ m.half B M) :
    ∃ i, CheckAt v z J R (-β*L) i := by
  have hs : Trajectory.Body.Safe β J M z := ⟨h.safe.toInside,h.safe.bound,
    h.safe.clock.trans (by linarith only [q.beta]),h.safe.small⟩
  obtain ⟨i,hi⟩ := v.face hs hb hm.le hl
  have ht := v.main_margin g (mul_lt_mul_of_neg_left hm (neg_neg_of_pos q.beta)) (h.early g)
  refine ⟨i,hs,?_,hi⟩
  intro j hj t hy hu
  exact (ht j hj t hy hu).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hr]) (v.sample z).i.variance_pos.le)

end Critical.Shield.Method.Vary
