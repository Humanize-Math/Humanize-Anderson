import Critical.RadialSeries
import Critical.RadialInterior

/-! Initial shooting sweep on the entire physical mass interval. The
readout is obtained by stopping and clipping the actual scalar mean. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialInitialFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology



namespace Vary
open Alarm.Mass VaryMass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) {D : Set ℝ} (hm : ∀ c ∈ D, |c| ≤ L*Real.exp (2*N))
  {j : ℕ}


open MeanPath Shooting

structure Launch {φ : UnitTorusMollifier} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (b : MassBox φ) where
  F : ℝ → ℝ
  sweep : Cap.Sweep b.B F (points (b.ends i))
  variance : ∀ c ∈ points (b.ends i), sweep.q c = i.variance
  entrance : ∀ c ∈ points (b.ends i),
    sweep.a (c,sweep.first) = i.variance * b.value (Seed.copy W 0) i c

def Launch.Measured {φ : UnitTorusMollifier}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {i : Cutoff} {b : MassBox φ} (t : Launch W i b)
    {q : Plan β} (m : Method q.setup) (L B J A : ℝ) : Prop :=
  ∃ (N : ℝ) (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    p.i = i ∧ p.G = 1 ∧ ∀ c ∈ points (b.ends i),
      let a := course W φ q m p r h c
      AdmissibleRecord W φ q m L B J a ∧ t.F c = reading a P b.B A ∧
        (|t.F c| ≤ b.B → Interior a P b.B (t.F c))

theorem box_width (b : MassBox φ) (i : Cutoff) {J : ℝ} (hj : b.M < J)
    {c : ℝ} (hc : c ∈ points (b.ends i)) :
    |c-1| < J*i.variance/i.ε^2 := by
  have he : |c-1| ≤ b.offset i := by
    change 1-b.offset i ≤ c ∧ c ≤ 1+b.offset i at hc
    rw [abs_le]
    constructor <;> linarith only [hc.1,hc.2]
  exact he.trans_lt (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hj i.variance_pos)
    (sq_pos_of_pos i.positive))

include r h ht hp hd in
theorem launch (b : MassBox φ) (hb : b.clip = B) (he : b.time p.i = micro (L+1) B p.i)
    (hG : p.G = 1) (hx : |p.i.y/p.i.length - 1| ≤ 2*β/1000)
    (hu : ∀ c ∈ points (b.ends p.i), |c| ≤ L*Real.exp (2*N))
    {A J : ℝ} (hj : b.M < J) (hA : 4*b.B ≤ A)
    (hh : ∀ (a : Course (Space Ω) m), a.i.length = p.i.length →
      AdmissibleRecord W φ q m L B J a → RadialBound a P b.B A) :
    ∃ t : Launch W p.i b, t.Measured m L B J A := by
  let S := series W φ q m p r h ht hp hd hu
  let D := points (b.ends p.i)
  have hc : ∀ c ∈ D, AdmissibleRecord W φ q m L B J (S.course c) := by
    intro c hmem
    refine admissible W φ q m p r h ht hp hd hu ?_ ?_ hmem (box_width φ b p.i hj hmem)
    · simpa only [hG,Matrix.det_one,Real.sqrt_one,mul_one] using hx
    · rw [hG]
      intro i j
      rw [sub_self,abs_zero]
      exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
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
    N,p,r,h,rfl,hG,?_⟩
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
  exact h₀.trans (entrance_track W φ q m (atMass p c (hu c hmem)) r h ht hp hd b hb he hG)

end Vary
end Critical.Shield.Method
