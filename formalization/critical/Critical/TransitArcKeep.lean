import Critical.TransitArcEarlier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance keepArcSyncInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem half_through {i : Cutoff} {h : 0 < (⌊i.length⌋₊:ℝ)}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
    {w : Mesh q.setup M (micro L B i)}
    (hh : Through (physical W φ m L B M i c x hG h w) P y R) :
    Through (physical W φ m.half L B (2*M) i c x hG h (Half.twice w)) P y R := by
  intro j hj t ht ht'
  rw [← Half.same_height (m := m) (W := W) (φ := φ) (hG := hG)
    (hn := h) (r₁ := w) (x := x) (c := c) j t]
  exact hh j hj t ht ht'

theorem Gauge.extend_through (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (hy : y ≤ -β*M) (h : Through (v.sample z) P y R) :
    Through (g.sample z) P y R := by
  let d := record v.pos z
  let f := g.old z (Half.twice (v.mesh z))
  have hs : Sync (g.sample z) f := g.sync z (Half.twice (v.mesh z))
  have hn : y < (g.sample z).r.logPoint (g.sample z).r.k := by
    rw [g.terminal]
    linarith only [hy,mul_pos q.beta v.pos]
  have hb : y ≤ f.r.logPoint f.r.k := by
    refine le_trans ?_ (g.old_terminal z (Half.twice (v.mesh z))).ge
    linarith only [hy]
  refine Sync.through_inclusive hs hn hb ?_
  exact half_through (W := W) (φ := φ) (m := m) (hG := matrixCube_of_upper d.symm d.cube)
    (h := (v.start z).good.2.1.1) (w := v.mesh z) (c := d.c)
    (x := d.i.y*Real.sqrt d.G.det/d.i.length-1) h

private theorem match_through {η : ℝ} (h : 0 < η) (u : η ≤ 1) (he : η = β)
    (v : Gauge W φ m B M) (hh : ∀ g : Gauge W φ (earlierMethod m h u) B M,
      Through (g.sample z) P y R) : Through (v.sample z) P y R := by
  subst η
  exact hh v

theorem Gauge.double_through {hu : 2*β ≤ 1} (f : Gauge W φ (doubleMethod m hu) B M)
    (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (hy : y ≤ -(2*β)*M) (h : Through (f.sample z) P y R) :
    Through (g.sample z) P y R := by
  refine v.extend_through g (by linarith only [hy,mul_pos q.beta v.pos]) ?_
  refine match_through (show 0 < (2*β)/2 by linarith only [q.beta])
    (by linarith only [hu]) (by ring) v ?_
  exact fun g' => f.extend_through g' hy h

end Critical.Shield.Method.Vary
