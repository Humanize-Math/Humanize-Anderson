import Critical.MeterSensorMargin
import Critical.ScoreInterleave
import Critical.AlarmHalfDomain

/-! All mesh radii are retained, including the final truncated interval.
Reusing a probe table on the sampled set keeps the cap test and the
window at every individual site unchanged. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideTableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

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



namespace Unbalanced
variable {A : ℝ}

def Covered (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ)
    (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) :=
  Half.Domain W φ m L B J A v.p ∧ priorSafe v.p P v.j

def Screens (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B T : ℝ) : Prop :=
  ∀ J A : ℝ, ∀ᶠ N in atTop, ∀ v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B),
    N ≤ v.p.i.length → Covered W φ m L B J A v →
      (supply P).real ((row v).failures (Shield.Frozen.margin m.H)) ≤ Real.exp (-(T*v.p.i.length))

theorem replace_table {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m f) L B)}
    (h : Matched v.p.r f g)
    (hv : Covered W φ (route m f) L B J A v) :
    ∃ w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B),
      Covered W φ (route m g) L B J A w ∧
      w.p.i.length = v.p.i.length ∧ ∀ z, w.site.window z = v.site.window z := by
  obtain ⟨p,hp,j,hj,u,_⟩ := v
  change Matched p.r f g at h
  change Half.Domain W φ (route m f) L B J A p ∧ priorSafe p P j at hv
  obtain ⟨⟨hc₀,M,N,b,r,d,ht,hb,hc,hx,hG,rfl⟩,hs⟩ := hv
  let ξ := b.i.y*Real.sqrt b.G.det/b.i.length-1
  let H := matrixCube_of_upper b.symm b.cube
  let hn := d.good.2.1.1
  let t (a : ℝ → Probes) := physical W φ (route m a) (L+1) B N b.i b.c ξ H hn r
  change Matched r f g at h
  change j < r.k at hj
  have he : Half.Domain W φ (route m g) L B J A (t g) := by
    refine ⟨?_,M,N,b,r,d,ht,hb,hc,hx,hG,rfl⟩
    intro i hi hp y hy
    have hi' : i < r.k := hi
    have hp' : priorSafe (t f) P i := by
      intro k hk
      exact Eq.mpr (h.trusted (W := W) (m := m) (φ := φ) (hG := H) (hn := hn)
        (s := r) (c := b.c) (x := ξ) (hk.trans hi')) (hp k hk)
    have hu := hc₀ i hi hp' y hy
    rw [h.height (W := W) (m := m) (φ := φ) (hG := H) (hn := hn) (s := r)
      (c := b.c) (x := ξ) hi'.le y] at hu
    exact hu
  have hs' : priorSafe (t g) P j := by
    intro i hi
    exact Eq.mp (h.trusted (W := W) (m := m) (φ := φ) (hG := H) (hn := hn) (s := r) (c := b.c) (x := ξ) (hi.trans hj)) (hs i hi)
  let w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B) := ⟨_,he.record.origin,j,hj,u,fun i hi => (hs' i hi).safe⟩
  refine ⟨w,⟨he,hs'⟩,rfl,?_⟩
  · intro z
    let a (l : ℝ → Probes) := ((t l).site j u).window z
    change a g = a f
    have hp : (t f).pre j = (t g).pre j := h.pre (W := W) (m := m) (φ := φ) (hG := H) (hn := hn) (s := r) (c := b.c) (x := ξ) hj.le
    let F (d : Probes) (v : Sample (Space Ω)) : Window :=
      ⟨matrixHeat b.G H,v.A z,r.t (j+1),r.pos _,(r.tiles j).center u,d,
        m.C*⌊b.i.length⌋₊*Real.sqrt (r.t (j+1)),m.width.B*Real.sqrt (r.t (j+1))⟩
    exact (congrArg₂ F (h j hj) hp).symm

def Broken (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J T : ℝ) (A : ℝ)
    (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) :=
  Covered W φ m L B J A v ∧
    Real.exp (-(T*v.p.i.length)) < (supply P).real ((row v).failures (Shield.Frozen.margin m.H))

theorem migrate {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m f) L B)}
    (h : Matched v.p.r f g)
    (hv : Broken W φ (route m f) L B J T A v) :
    ∃ w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B),
      Broken W φ (route m g) L B J T A w ∧
      w.p.i.length = v.p.i.length ∧ ∀ z, (w.site.window z).probes = f (Real.sqrt w.time) := by
  obtain ⟨w,hw,he,ha⟩ := replace_table h hv.1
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

end Unbalanced
end Critical.Shield.Alarm.Selection
