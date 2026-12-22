import Critical.JointHighSeparation

/-! Exact telescoping into centered continuous pieces and changes
of the mask. Only the microscopic branch has a separate initial
increment. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Classical

def firstDate (b : Look Ω m) := if b.Late then b.fine else b.a.r.logPoint 0
def segment (b : Look Ω m) (i : ℕ) :=
  if i = b.index then b.firstDate else b.a.r.logPoint i

theorem Valid.firstDate_eq (_hb : b.Valid W φ L B J rates e K)
    (_hn : 2 ≤ b.N) (s : PointCut b.a b.j b.x) (_hs : s.first = b.index) :
    b.firstDate = s.start := by
  cases s with
  | initial hl => exact if_neg (not_le_of_gt hl)
  | mesh i hi hl hu => exact if_pos (show b.Late from
      (b.a.r.logPoint_mono (Nat.zero_le i)).trans hl)

theorem Valid.segment_mem (hb : b.Valid W φ L B J rates e K)
    (hn : 2 ≤ b.N) (i : ℕ) : b.segment i ∈ b.a.r.arc i := by
  unfold segment
  split
  · subst i
    obtain ⟨s,hs⟩ := hb.cut hn
    rw [hb.firstDate_eq hn s hs,← hs]
    exact s.start_mem
  · exact b.a.r.arc_left _

def reading (P : ProbabilityMeasure Ω) (b : Look Ω m) (j : ℕ)
    (f g : EuclideanRealL2) (i : ℕ) (u : ℝ) :=
  centeredKernelStatistic (supply P) (fun z =>
    radiusTime b.x*Flux.pair (b.smooth j f) (b.smooth j g) (courseField b.a i u z))

def driftPart (P : ProbabilityMeasure Ω) (b : Look Ω m) (j : ℕ)
    (f g : EuclideanRealL2) (i : ℕ) (z : Space Ω) :=
  b.reading P j f g i (b.a.r.logPoint (i+1)) z - b.reading P j f g i (b.segment i) z

def jumpPart (P : ProbabilityMeasure Ω) (b : Look Ω m) (j : ℕ)
    (f g : EuclideanRealL2) (i : ℕ) (z : Space Ω) :=
  b.reading P j f g (i+1) (b.a.r.logPoint (i+1)) z -
    b.reading P j f g i (b.a.r.logPoint (i+1)) z

def initialPart (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b : Look Ω m) (j : ℕ) (f g : EuclideanRealL2) (z : Space Ω) :=
  b.reading P j f g b.index b.firstDate z - b.fromCut W φ (b.smooth j f) (b.smooth j g) z

theorem initial_late (b : Look Ω m) (h : b.Late) (j : ℕ) (f g : EuclideanRealL2) (z : Space Ω) :
    b.initialPart W φ j f g z = 0 := by
  rw [initialPart,firstDate,if_pos h,fromCut,if_pos h]
  exact sub_self _

theorem telescope (P : ProbabilityMeasure Ω) (b : Look Ω m)
    (j : ℕ) (f g : EuclideanRealL2) (z : Space Ω) (hj : b.index ≤ b.prev j) :
    b.reading P j f g (b.prev j) (b.date j) z - b.reading P j f g b.index b.firstDate z =
      (∑ i ∈ Finset.Ico b.index (b.prev j+1), b.driftPart P j f g i z) +
      (∑ i ∈ Finset.Ico b.index (b.prev j), b.jumpPart P j f g i z) := by
  let X (i : ℕ) := b.reading P j f g i (b.segment i) z
  have he (k : ℕ) (hk : b.index ≤ k) :
      (∑ i ∈ Finset.Ico b.index k, b.driftPart P j f g i z) +
      (∑ i ∈ Finset.Ico b.index k, b.jumpPart P j f g i z) = X k-X b.index := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have hw : b.segment (k+1) = b.a.r.logPoint (k+1) :=
        if_neg (Nat.ne_of_gt (Nat.lt_succ_of_le h))
      rw [Finset.sum_Ico_succ_top h,Finset.sum_Ico_succ_top h,add_add_add_comm,ih]
      dsimp only [driftPart,jumpPart,X]
      rw [hw]
      ring
  rw [Finset.sum_Ico_succ_top hj,add_right_comm,he _ hj]
  dsimp only [X,date,driftPart]
  rw [show b.segment b.index = b.firstDate from if_pos rfl]
  ring

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem breakdown (j R Q i k : ℕ) :
    ∀ᶠ n in atTop, ∀ z : Space Ω,
    let b := v n
    let f := d.asLp R i
    let g := d.asLp Q k
    a.delta d (j,R,Q,i,k) n z = b.bias P j f g + b.initialPart W φ j f g z +
      ((∑ t ∈ Finset.Ico b.index (b.prev j+1), b.driftPart P j f g t z) +
        (∑ t ∈ Finset.Ico b.index (b.prev j), b.jumpPart P j f g t z)) := by
  filter_upwards [a.difference d j R Q i k,a.earlier_index j] with n hn hi
  intro z b f g
  have he : b.reading P j f g (b.prev j) (b.date j) z = radiusTime b.x *
      Flux.pair (b.smooth j f) (b.smooth j g) (b.atDelay j z) - b.bias P j f g := by
    simp only [reading,centeredKernelStatistic,bias,delayed,input_eq,
      b.delayed_field j (a.earlier_mesh n j),Flux.pair_apply]
  have hw := hn z
  dsimp only at hw
  rw [input_eq,input_eq] at hw
  rw [hw,← telescope _ _ _ _ _ _ hi,he,initialPart]
  ring

end Journey
end PointCut.Look
end Critical.Shield.Method
