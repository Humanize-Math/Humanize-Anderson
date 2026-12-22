import Critical.JointPeelStep

/-! Exact decomposition of a point fluctuation into the initial
correction, the successive arc readings, and the intervening jumps. -/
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
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Alarm.Mass.Force Set

variable {j : ℕ} {x : ℝ} (s : PointCut a j x)

def first : PointCut a j x → ℕ
  | .initial _ => 0
  | .mesh k _ _ _ => k

def start : PointCut a j x → ℝ
  | .initial _ => a.r.logPoint 0
  | .mesh _ _ _ _ => fineTime a x

def left (i : ℕ) := if i = s.first then s.start else a.r.logPoint i

def right (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (i : ℕ) :=
  if i = j then x else a.r.logPoint (i+1)

theorem index_le : s.first ≤ j := by
  cases s with
  | initial _ => exact Nat.zero_le _
  | mesh _ hk _ _ => exact hk.le

theorem start_mem : s.start ∈ a.r.arc s.first := by
  cases s with
  | initial _ => exact a.r.arc_left _
  | mesh _ _ hl hu => exact ⟨hl,hu.le⟩

theorem interval {i : ℕ} (_hi : s.first ≤ i) (hi' : i ≤ j) (hx : x ∈ a.r.arc j) :
    s.left i ∈ a.r.arc i ∧ right a j x i ∈ a.r.arc i ∧
      s.left i ≤ right a j x i ∧ right a j x i ≤ x := by
  have hl : s.left i ∈ a.r.arc i := by
    unfold left
    split
    · subst i; exact s.start_mem
    · exact a.r.arc_left _
  refine ⟨hl,?_⟩
  rcases hi'.eq_or_lt with rfl|hlt
  · rw [right,if_pos rfl]
    refine ⟨hx,?_,le_rfl⟩
    unfold left
    split
    · rename_i he
      cases s with
      | initial _ => rw [start,← show i = 0 from he]; exact hx.1
      | mesh k hk _ _ => exact (hk.ne (show i = k from he).symm).elim
    · exact hx.1
  · rw [right,if_neg hlt.ne]
    exact ⟨a.r.arc_right _,hl.2,(a.r.logPoint_mono hlt).trans hx.1⟩

variable (P) (u v : UnitTorus)

def reading (a : Course (Space Ω) m) (x : ℝ) (i : ℕ) (y : ℝ) :=
  Point.linear (supply P) (courseField a i y) (peeling x) (Real.exp x) u v

def flow (i : ℕ) (ω : Space Ω) :=
  reading P u v a x i (right a j x i) ω - reading P u v a x i (s.left i) ω

def jump (a : Course (Space Ω) m) (x : ℝ) (i : ℕ) (ω : Space Ω) :=
  reading P u v a x (i+1) (a.r.logPoint (i+1)) ω -
    reading P u v a x i (a.r.logPoint (i+1)) ω

def increment (i : ℕ) (ω : Space Ω) :=
  s.flow P u v i ω + if i = j then 0 else jump P u v a x i ω

variable {P}
def initialDiff (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (ω : Space Ω) :=
  reading P u v a x s.first s.start ω - s.projection W φ u v ω

theorem mesh_initial {k : ℕ} {hk : k < j} {hl : a.r.logPoint k ≤ fineTime a x}
    {hu : fineTime a x < a.r.logPoint (k+1)} (ω : Space Ω) :
    (PointCut.mesh (a := a) k hk hl hu).initialDiff u v W φ ω = 0 := sub_self _

private theorem telescope {k n : ℕ} (X Y : ℕ → ℝ) (U V q : ℝ)
    (hi : k ≤ n) (hfront : X k = U) (hne : ∀ i, k ≤ i → i < n → Y i = X (i+1)-X i)
    (hend : Y n = V-X n) :
    V - q = U - q + ∑ i ∈ Finset.Ico k (n+1), Y i := by
  have hh (j : ℕ) (hj : k ≤ j) (hj' : j ≤ n) :
      ∑ i ∈ Finset.Ico k j, Y i = X j - X k := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ i hik ih =>
      rw [Finset.sum_Ico_succ_top hik,ih (Nat.le_of_succ_le hj'),hne i hik hj']
      ring
  rw [Finset.sum_Ico_succ_top hi,hh n hi le_rfl,hend,hfront]
  ring

private theorem combine (r a b : ℝ) : r-a+(b-r) = b-a := by ring

theorem decomposition (ω : Space Ω) :
    s.residual W φ u v ω = s.initialDiff u v W φ ω +
      ∑ i ∈ Finset.Ico s.first (j+1), s.increment P u v i ω := by
  refine telescope (fun i => reading P u v a x i (s.left i) ω)
    (fun i => s.increment P u v i ω) (reading P u v a x s.first s.start ω)
    (reading P u v a x j x ω) (s.projection W φ u v ω) s.index_le ?_ ?_ ?_
  · dsimp only
    rw [left,if_pos rfl]
  · intro i hi hj
    dsimp only
    have h₁ : s.left (i+1) = a.r.logPoint (i+1) :=
      if_neg (Nat.ne_of_gt (Nat.lt_succ_of_le hi))
    rw [increment,if_neg hj.ne,flow,right,if_neg hj.ne,jump,h₁]
    exact combine _ _ _
  · dsimp only
    rw [increment,if_pos rfl,add_zero,flow,right,if_pos rfl]

end PointCut
end Critical.Shield.Method

