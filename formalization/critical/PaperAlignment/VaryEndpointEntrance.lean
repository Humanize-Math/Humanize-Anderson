import PaperAlignment.VaryEndpointFaces

/-! Synchronize the measured initial track with the anisotropic
microscopic mean. The matrix in the measured record is the matrix in
the Green operator at both faces. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointStartFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology



open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

include ht hp hd in
theorem entrance_track (b : MassBox φ) (hb : b.clip = B)
    (he : b.time p.i = micro (L+1) B p.i) :
    m.track W φ q p r h 0 (r.logPoint 0) = p.i.variance * VaryEndpoint.Micro.reading (Seed.copy W 0) b p.i
      (green (Readout.reference p) (b.time p.i)) p.c := by
  have hi := m.track_integrable W φ q p r h ht hp hd (Nat.zero_le _) (r.arc_left 0)
  have hs : radiusTime (r.logPoint 0) = b.time p.i := by
    refine Eq.trans ?_ (r.start.trans he.symm)
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),radiusTime,
      Real.exp_log (Real.sqrt_pos.mpr (r.pos _)),Real.sq_sqrt (r.pos _).le]
  rw [track,arcMean,Complex.re_ofReal_mul,VaryEndpoint.Micro.reading,
    mul_div_cancel₀ _ p.i.variance_pos.ne',hs]
  unfold VaryEndpoint.Micro.mean
  refine congrArg (b.time p.i * ·) ?_
  refine (integral_re (𝕜 := ℂ) hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  change (arcEntry (Readout.reference p) (m.reached W φ q p r h 0).start (r.logPoint 0) z).re = _
  rw [arcEntry,arcPotential,hs,
    m.initial_potential W φ q p r h z,neg_neg,hb]
  rfl


open VaryMass MeanPath Shooting

structure Sweep {φ : UnitTorusMollifier} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {N L : ℝ} (p : Record.Point N L) (b : MassBox φ) where
  F : ℝ → ℝ
  sweep : Cap.Sweep b.B F (points (b.ends p.i))
  variance : ∀ c ∈ points (b.ends p.i), sweep.q c = p.i.variance
  entrance : ∀ c ∈ points (b.ends p.i),
    sweep.a (c,sweep.first) = p.i.variance * VaryEndpoint.Micro.reading (Seed.copy W 0)
      b p.i (green (Readout.reference p) (b.time p.i)) c

def Sweep.Measured {φ : UnitTorusMollifier}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {N L : ℝ} {p : Record.Point N L} {b : MassBox φ} (t : Sweep W p b)
    {q : Plan β} (m : Method q.setup) (B J A : ℝ) : Prop :=
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    ∀ c ∈ points (b.ends p.i), let a := course W φ q m p r h c
    AdmissibleRecord W φ q m L B J a ∧ t.F c = reading a P b.B A ∧
      (|t.F c| ≤ b.B → Interior a P b.B (t.F c))

include r h ht hp hd in
theorem launch (b : MassBox φ) (hb : b.clip = B) (he : b.time p.i = micro (L+1) B p.i)
    (hG : matrixCube p.G (1/Real.sqrt p.i.length))
    (hx : |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000)
    (hu : ∀ c ∈ points (b.ends p.i), |c| ≤ L*Real.exp (2*N))
    {A J : ℝ} (hj : b.M < J) (hA : 4*b.B ≤ A)
    (hh : ∀ (a : Course (Space Ω) m), a.i.length = p.i.length →
      AdmissibleRecord W φ q m L B J a → RadialBound a P b.B A) :
    ∃ t : Sweep W p b, t.Measured m B J A := by
  let S := series W φ q m p r h ht hp hd hu
  let D := points (b.ends p.i)
  have hc : ∀ c ∈ D, AdmissibleRecord W φ q m L B J (S.course c) := by
    intro c hmem
    exact admissible W φ q m p r h ht hp hd hu hx hG hmem (box_width φ b p.i hj hmem)
  have hs : ∀ c ∈ D, ∃ j x, Stop (S.course c) P (A*(S.course c).i.variance) j x :=
    fun c hmem => stop_exists (hc c hmem) _
  choose! j x hstop using hs
  let u : S.Endpoints A (S.mesh.r 0) :=
    ⟨j,x,S.mesh.first.1,fun c hmem => S.mesh.first.2 (S.mesh.mem
      ((hstop c hmem).bound.trans_eq (S.size c hmem))
      (by rw [← S.arc hmem]; exact (hstop c hmem).inside)),hstop⟩
  have ht' : ∀ c ∈ D, RadialBound (S.course c) P b.B A :=
    fun c hmem => hh _ rfl (hc _ hmem)
  refine ⟨⟨u.output b.B,u.sweep hA ht' (fun _ _ => rfl),fun _ _ => rfl,?_⟩,
    r,h,?_⟩
  swap
  · intro c hmem
    have hh : u.output b.B c = reading (S.course c) P b.B A :=
      (hstop c hmem).reading_eq.symm
    refine ⟨hc c hmem,hh,?_⟩
    change |u.output b.B c| ≤ b.B → Interior (S.course c) P b.B (u.output b.B c)
    rw [hh]
    exact retained (hc c hmem) b.pos.1 hA (ht' c hmem)
  intro c hmem
  change S.mesh.read S.height (c,S.mesh.r 0) = _
  have hv : S.mesh.r 0 ∈ S.mesh.arc 0 :=
    Set.left_mem_Icc.mpr (S.mesh.ordered (Nat.zero_le _))
  have hr := S.mesh.read_eq c S.height (Nat.zero_le S.mesh.k) hv
  rw [Nat.cast_zero,add_zero] at hr
  refine hr.trans ?_
  have h₀ := height W φ q m p r h ht hp hd (Nat.zero_le _) c (hu c hmem) (r.arc_left 0)
  exact h₀.trans (entrance_track W φ q m (atMass p c (hu c hmem)) r h ht hp hd b hb he)

end Critical.Shield.Method.Vary.MatrixStart
