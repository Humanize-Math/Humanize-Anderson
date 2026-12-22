import Critical.TransitArcFaceMargin

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortArcHalfInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem full_face_margin {i : Cutoff} {h : 0 < (⌊i.length⌋₊:ℝ)}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
    {w : Mesh q.setup M (micro L B i)}
    (hh : FaceMargin (physical W φ m.half L B (2*M) i c x hG h (Half.twice w)) P R) :
    FaceMargin (physical W φ m L B M i c x hG h w) P R := by
  intro j hj t ht
  obtain ⟨k,hk,hx,he⟩ := hh j hj t ht
  refine ⟨k,hk,hx,?_⟩
  rw [Half.same_height (m := m) (W := W) (φ := φ) (hG := hG)
    (hn := h) (r₁ := w) (x := x) (c := c) k t]
  exact he

theorem Gauge.terminal_faces (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (h : Margin (g.sample z) P (-β*M) R) : FaceMargin (v.sample z) P R := by
  let d := record v.pos z
  let f := g.old z (Half.twice (v.mesh z))
  have hs : Sync (g.sample z) f := g.sync z (Half.twice (v.mesh z))
  have ht : Sync f (g.sample z) := ⟨hs.input.symm,hs.start.symm,hs.symbol.symm,
    fun j he => (hs.phase j (fun k hk => (he k hk).symm)).symm⟩
  have hn : -β*M ≤ (g.sample z).r.logPoint (g.sample z).r.k := by
    rw [g.terminal]
    linarith only [mul_pos q.beta v.pos]
  have hb : f.r.logPoint f.r.k ≤ -β*M := by
    refine le_trans (g.old_terminal z (Half.twice (v.mesh z))).le ?_
    exact le_of_eq (by ring)
  have he : FaceMargin f P R := faceMargin_of_sync ht hb hn h
  exact full_face_margin (W := W) (φ := φ) (m := m) (hG := matrixCube_of_upper d.symm d.cube)
    (h := (v.start z).good.2.1.1) (w := v.mesh z) (c := d.c)
    (x := d.i.y*Real.sqrt d.G.det/d.i.length-1) he


end Critical.Shield.Method.Vary
