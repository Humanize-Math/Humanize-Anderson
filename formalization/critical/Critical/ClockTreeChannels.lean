import Critical.ClockTreeMass

/-! All three centered test families read the same multiplier difference. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


def neck (m k l : Grid 4) : Legs := ![(k,l),(l,m),(m,k)]
def row (k l : Grid 4) : Legs := ![(k,l),(l,k),(0,0)]
def col (k l : Grid 4) : Legs := ![(0,l),(l,0),(k,k)]

theorem neck_conserved (m k l : Grid 4) : conserved (neck m k l) := by
  change k+l+m = l+m+k
  abel

theorem row_conserved (k l : Grid 4) : conserved (row k l) := by
  change k+l+0 = l+k+0
  abel

theorem col_conserved (k l : Grid 4) : conserved (col k l) := by
  change 0+l+k = l+0+k
  abel

def rotate (X : Legs → ℝ) (m k : Grid 4) := sym (fun l => X (neck m k l))

def stripe (X : Legs → ℝ) (k l : Grid 4) :=
  (sym (fun u => X (row k u)) l + sym (fun u => X (col k u)) l)/2

def forward (X : Legs → ℝ) (k l : Grid 4) := rotate X 0 k l-rotate X 0 0 l
def side (X : Legs → ℝ) (k l : Grid 4) := stripe X k l-rotate X 0 0 l
def turn (X : Legs → ℝ) (m k l : Grid 4) :=
  (rotate X m k l + rotate X (-m) k l)/2-rotate X 0 k l

variable {f : Grid 4 → ℝ} (he : ∀ i, f (-i) = f i)
include he

theorem terms_neck (m k l : Grid 4) :
    terms f (neck m k l) = f k + f m + f l + f (l+(k-m)) + f (l-(k-m)) + f (l-(k+m)) := by
  simp only [terms,momentum,show neck m k l 0 = (k,l) from rfl,show neck m k l 1 = (l,m) from rfl,show neck m k l 2 = (m,k) from rfl,
    show k+l-m = l+(k-m) by abel,show k+m-k = m by abel,show l+k-l = k by abel,
    show l+m-k = l-(k-m) by abel,show m+k-l = -(l-(k+m)) by abel,show m+l-m = l by abel,he]
  ring

theorem net (m k l : Grid 4) :
    rotate (terms f) m k l =
      f k + f m + f l + f (l+(k-m))+f (l-(k-m))+(f (l-(k+m))+f (l+(k+m)))/2 := by
  simp only [rotate,sym,terms_neck he,show ∀ x : Grid 4, -l+x = -(l-x) by intro x; abel,
    show ∀ x : Grid 4, -l-x = -(l+x) by intro x; abel,he]
  ring

theorem stripe_terms (k l : Grid 4) :
    stripe (terms f) k l = f k + f 0 + 2*f l + f (l-k)+f (l+k) := by
  have hr (m : Grid 4) : terms f (row k m) = 2*f k+2*f m+2*f (m-k) := by
    simp only [terms,momentum,show row k m 0 = (k,m) from rfl,show row k m 1 = (m,k) from rfl,show row k m 2 = (0,0) from rfl,
      show k+m-k = m by abel,show m+k-m = k by abel,add_zero,sub_zero,zero_add,
      show k-m = -(m-k) by abel,he]
    ring
  have hc (m : Grid 4) : terms f (col k m) = 2*f 0+2*f m+f (m-k)+f (m+k) := by
    simp only [terms,momentum,show col k m 0 = (0,m) from rfl,show col k m 1 = (m,0) from rfl,show col k m 2 = (k,k) from rfl,
      add_zero,zero_add,sub_zero,add_sub_cancel_right,sub_self,show k-m = -(m-k) by abel,
      show k+m = m+k by abel,he]
    ring
  simp only [stripe,sym,hr,hc,show -l+k = -(l-k) by abel,show -l-k = -(l+k) by abel,he]
  ring

theorem forward_shape (k l : Grid 4) :
    forward (terms f) k l = shape f k 0 (3/2) l := by
  simp only [forward,net he,shape,Twist.diff,add_zero,sub_zero]
  ring

theorem side_shape (k l : Grid 4) :
    side (terms f) k l = shape f k 0 1 l := by
  simp only [side,net he,stripe_terms he,shape,Twist.diff,add_zero,sub_zero]
  ring

theorem turn_shape (m k l : Grid 4) :
    turn (terms f) m k l = shape f m k (3/2) l := by
  simp only [turn,net he,shape,Twist.diff,sub_zero,add_zero,sub_neg_eq_add,← sub_eq_add_neg,
    he,show l-(k-m) = (l-k)+m by abel,show l-(k+m) = (l-k)-m by abel,← add_sub_assoc,add_assoc]
  ring

end Triple
end Critical.TwoLoop.Physical.Character

