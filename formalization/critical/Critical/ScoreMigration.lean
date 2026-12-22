import Critical.ScoreRoute

/-! A change of table missing all mesh radii preserves the stopped
record and the entire family of window failures. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 155000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {f g : ℝ → Probes} {ρ : Cutoff} {x c n τ : ℝ}
  {a : RealAxis.HeatSymbol} {r : Mesh q.setup N τ}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {hn : 0 < (⌊ρ.length⌋₊:ℝ)}
  {s : Mesh q.setup N (micro L B ρ)}
  {j : ℕ}


namespace Matched
theorem migrate {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m f) L B)}
    (h : Matched v.p.r f g)
    (hv : ObservedRecord W φ q (route m f) L B J rates v.p v.j) :
    ∃ w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B),
      ObservedRecord W φ q (route m g) L B J rates w.p w.j ∧
      w.p.i.length = v.p.i.length ∧ ∀ z, w.site.window z = v.site.window z := by
  obtain ⟨p,hp,j,hj,u,_⟩ := v
  change Matched p.r f g at h
  change ObservedRecord W φ q (route m f) L B J rates p j at hv
  obtain ⟨⟨N,b,r,d,ht,hb,hd,hc,hx,hG,rfl⟩,hs,hh⟩ := hv
  let ξ := b.i.y*Real.sqrt b.G.det/b.i.length-1
  let H := matrixCube_of_upper b.symm b.cube
  let hn := d.good.2.1.1
  let t (a : ℝ → Probes) := physical W φ (route m a) (L+1) B N b.i b.c ξ H hn r
  change Matched r f g at h
  change j < r.k at hj
  have he : AdmissibleRecord W φ q (route m g) L B J (t g) :=
    ⟨N,b,r,d,ht,hb,hd,hc,hx,hG,rfl⟩
  have hs' : priorSafe (t g) P j := by
    intro i hi
    exact Eq.mp (h.trusted (W := W) (m := m) (φ := φ) (hG := H) (hn := hn) (s := r) (c := b.c) (x := ξ) (hi.trans hj)) (hs i hi)
  let w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B) := ⟨_,he.origin,j,hj,u,fun i hi => (hs' i hi).safe⟩
  refine ⟨w,⟨he,hs',?_⟩,rfl,?_⟩
  · intro i hi y hy
    have hu := hh i hi y hy
    rw [h.height (W := W) (m := m) (φ := φ) (hG := H) (hn := hn) (s := r) (c := b.c) (x := ξ) (Nat.le_of_lt (hi.trans_le hj)) y] at hu
    exact hu
  · intro z
    let a (l : ℝ → Probes) := ((t l).site j u).window z
    change a g = a f
    have hp : (t f).pre j = (t g).pre j := h.pre (W := W) (m := m) (φ := φ) (hG := H) (hn := hn) (s := r) (c := b.c) (x := ξ) hj.le
    let F (d : Probes) (v : Sample (Space Ω)) : Window :=
      ⟨matrixHeat b.G H,v.A z,r.t (j+1),r.pos _,(r.tiles j).center u,d,
        m.C*⌊b.i.length⌋₊*Real.sqrt (r.t (j+1)),m.width.B*Real.sqrt (r.t (j+1))⟩
    exact (congrArg₂ F (h j hj) hp).symm

end Matched

def Broken (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J T : ℝ) (rates : Contact.Rates)
    (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) :=
  ObservedRecord W φ q m L B J rates v.p v.j ∧
    Real.exp (-(T*v.p.i.length)) < (supply P).real ((row v).failures (Shield.Frozen.margin m.H))

theorem migrate {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m f) L B)}
    (h : Matched v.p.r f g)
    (hv : Broken W φ (route m f) L B J T rates v) :
    ∃ w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B),
      Broken W φ (route m g) L B J T rates w ∧
      w.p.i.length = v.p.i.length ∧ ∀ z, (w.site.window z).probes = f (Real.sqrt w.time) := by
  obtain ⟨w,hw,he,ha⟩ := h.migrate hv.1
  have hx : (row w).failures (Shield.Frozen.margin m.H) = (row v).failures (Shield.Frozen.margin m.H) := by
    ext z
    unfold Row.failures Spot.silent
    simp only [mem_setOf_eq,Spot.w,Row.spot,row,ha]
  refine ⟨w,⟨hw,?_⟩,he,?_⟩
  · change Real.exp (-(T*w.p.i.length)) < (supply P).real ((row w).failures (Shield.Frozen.margin m.H))
    rw [he,hx]
    exact hv.2
  intro z
  change _ = f (Real.sqrt (w.site.window z).t)
  rw [ha]
  rfl

end Critical.Shield.Alarm.Selection
