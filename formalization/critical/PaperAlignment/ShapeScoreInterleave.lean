import Critical.ScoreInterleave
import PaperAlignment.ShapeAlarmVisits

/-! A change of table missing all mesh radii preserves the stopped
record and the entire family of window failures. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segMatch : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {κ : ℝ}
namespace Matched
theorem reroute_capped {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m f) L B)}
    (h : Matched v.p.r f g)
    (hv : CappedRecord W q (route m f) L B J κ φ v.p v.j) :
    ∃ w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B),
      CappedRecord W q (route m g) L B J κ φ w.p w.j ∧
      w.p.i.length = v.p.i.length ∧ ∀ z, w.site.window z = v.site.window z := by
  obtain ⟨p,hp,j,hj,u,_⟩ := v
  change Matched p.r f g at h
  change CappedRecord W q (route m f) L B J κ φ p j at hv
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

def CappedBroken (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J T : ℝ) (κ : ℝ)
    (v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) :=
  CappedRecord W q m L B J κ φ v.p v.j ∧
    Real.exp (-(T*v.p.i.length)) < (supply P).real ((row v).failures (Shield.Frozen.margin m.H))

theorem reroute_capped {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m f) L B)}
    (h : Matched v.p.r f g)
    (hv : CappedBroken W φ (route m f) L B J T κ v) :
    ∃ w : Visit (law P : Measure (Space Ω)) (CourseRange W φ (route m g) L B),
      CappedBroken W φ (route m g) L B J T κ w ∧
      w.p.i.length = v.p.i.length ∧ ∀ z, (w.site.window z).probes = f (Real.sqrt w.time) := by
  obtain ⟨w,hw,he,ha⟩ := h.reroute_capped hv.1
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
end

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segSwitch : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}

open TwoLoop.Return.FinitePart (segment)
variable {ψ : UnitTorusMollifier}

def SegmentScreens (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B T : ℝ) : Prop :=
  ∀ J κ : ℝ, ∀ᶠ N in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1),
    ∀ v : Visit (law P : Measure (Space Ω)) (CourseRange W (segment φ ψ t ht) m L B),
    N ≤ v.p.i.length → CappedRecord W q m L B J κ (segment φ ψ t ht) v.p v.j →
      (supply P).real ((row v).failures (Shield.Frozen.margin m.H)) ≤ Real.exp (-(T*v.p.i.length))

def SegmentReturns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J T : ℝ) (κ : ℝ)
    (F : ℝ → Probes) : Prop :=
  ∀ n : ℕ, ∃ t : ℝ, ∃ ht : t ∈ Icc (0:ℝ) 1, ∃ v : Visit (law P : Measure (Space Ω)) (CourseRange W (segment φ ψ t ht) m L B),
    n ≤ v.p.i.length ∧ CappedBroken W (segment φ ψ t ht) m L B J T κ v ∧
      ∀ z, (v.site.window z).probes = F (Real.sqrt v.time)

private theorem seg_shrink
    {v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
    (b : ℝ) (hb : Real.exp (-(β/2)*v.p.i.length) ≤ b) :
    ∃ a : ℝ, 0 < a ∧ ∀ j < v.p.r.k, Real.sqrt (v.p.r.t (j+1)) ∈ Icc a b := by
  refine ⟨Real.sqrt (v.p.r.t 0), Real.sqrt_pos.mpr (v.p.r.pos _),?_⟩
  intro j hj
  refine ⟨Real.sqrt_le_sqrt (v.p.r.increasing (Nat.zero_le _) hj),?_⟩
  have hh := v.allowed.high
  have ht := (v.p.r.last _ hj).trans (Real.exp_le_exp.mpr
    (show -2*β*v.p.N ≤ 2*(-(β/2)*v.p.i.length) by
      linarith only [mul_le_mul_of_nonneg_left hh q.setup.beta.le]))
  rw [two_mul,Real.exp_add] at ht
  exact (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,by rw [sq]; exact ht⟩).trans hb

theorem segment_repeated (hb : 0 ≤ D₀) (d : Direct.List)
    (h : ¬ ∀ᶠ i in atTop, SegmentScreens W φ ψ (method hb d i m) L B T) :
    ∃ (g : ℝ → Probes) (r : ℕ → ℕ), StrictMono r ∧ MovingProbes (route m g) ∧
      (route m g).Profiles ∧ ∀ i, ∃ J rates,
        SegmentReturns W φ ψ (route m g) L B J T rates (bank hb d (r i)).tests := by
  obtain ⟨r,hr,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let f (i : ℕ) := (bank hb d (r i)).tests
  have he (i : ℕ) : ∃ J rates, ∀ A : ℝ, ∃ t : ℝ, ∃ ht : t ∈ Icc (0:ℝ) 1, ∃ v : Visit (law P : Measure (Space Ω))
      (CourseRange W (segment φ ψ t ht) (route m (f i)) L B),
      A ≤ v.p.i.length ∧ CappedBroken W (segment φ ψ t ht) (route m (f i)) L B J T rates v := by
    have hu := hf i
    unfold SegmentScreens at hu
    obtain ⟨J,hu⟩ := not_forall.mp hu
    obtain ⟨rates,hu⟩ := not_forall.mp hu
    refine ⟨J,rates,?_⟩
    intro A
    obtain ⟨N,hn,hN⟩ := frequently_atTop.mp (not_eventually.mp hu) A
    push_neg at hN
    obtain ⟨t,ht,v,hv,ho,hN⟩ := hN
    exact ⟨t,ht,v,hn.trans hv,ho,hN⟩
  choose J rates hv using he
  let tests (g : ℝ → Probes) i (n : ℕ) := ∃ t : ℝ, ∃ ht : t ∈ Icc (0:ℝ) 1, ∃ v : Visit (law P : Measure (Space Ω))
      (CourseRange W (segment φ ψ t ht) (route m g) L B),
      n ≤ v.p.i.length ∧ CappedBroken W (segment φ ψ t ht) (route m g) L B (J i) T (rates i) v ∧
        ∀ z, (v.site.window z).probes = f i (Real.sqrt v.time)
  have hc (i n : ℕ) (b : ℝ) (hp : 0 < b) : ∃ a : ℝ, 0 < a ∧
      ∀ g, EqOn (f i) g (Icc a b) → tests g i n := by
    have hh := Real.tendsto_exp_atBot.comp
      ((tendsto_id : Tendsto (fun n : ℝ => n) atTop atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (half_pos q.setup.beta)))
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hh.eventually (ge_mem_nhds hp))
    obtain ⟨t,ht,v,hv,he⟩ := hv i (max (n:ℝ) R)
    obtain ⟨a,ha,hs⟩ := seg_shrink (v := v) b (hR _ (le_of_max_le_right hv))
    refine ⟨a,ha,?_⟩
    intro g hg
    obtain ⟨w,hw,hℓ,hp⟩ := reroute_capped (v := v) (g := g) (fun j hj => hg (hs j hj)) he
    exact ⟨t,ht,w,(le_of_max_le_left hv).trans_eq hℓ.symm,hw,hp⟩
  obtain ⟨g,hm,hl,hh⟩ := interlace m f tests hc (fun i => (family hb d (r i) m).moving)
    (fun i => common hb d (r i) m)
  exact ⟨g,r,hr,hm,hl,fun i => ⟨J i,rates i,hh i⟩⟩

end Critical.Shield.Alarm.Selection
