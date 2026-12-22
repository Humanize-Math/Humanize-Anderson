import Critical.ClockTwistModel
import Mathlib.Algebra.QuadraticDiscriminant

/-! The six cyclic tree momenta and the diagonal pair of splittings. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist










open Physical.Character

def cyclic (G : KineticMatrix) (t : ℝ) (m k l : Grid 4) :=
  let f := heatLeg G t
  f k + f m + f l + f (l+(k-m)) + f (l-(k-m)) + f (l-(k+m))

def across (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  let f := heatLeg G t
  f k + 1 + 2*f l + (3*f (l-k)+f (l+k))/2

def sym (f : Grid 4 → ℝ) (l : Grid 4) := (f l+f (-l))/2

theorem origin (G : KineticMatrix) (t : ℝ) : heatLeg G t 0 = 1 ∧ halfLeg G t 0 = 1 := by
  simp [heatLeg,halfLeg,arg,matrixForm,periodicFrequency,gridPoint,cutoff]

theorem even (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    heatLeg G t (-k) = heatLeg G t k := by rw [heatLeg,heatLeg,arg_neg]

theorem cycle (G : KineticMatrix) (t : ℝ) (m k l : Grid 4) :
    sym (cyclic G t m k) l =
      heatLeg G t k + heatLeg G t m + heatLeg G t l +
        heatLeg G t (l+(k-m))+heatLeg G t (l-(k-m))+
        (heatLeg G t (l-(k+m))+heatLeg G t (l+(k+m)))/2 := by
  simp only [sym,cyclic,show ∀ x : Grid 4, -l+x = -(l-x) by intro x; abel,
    show ∀ x : Grid 4, -l-x = -(l+x) by intro x; abel,even]
  ring

theorem zero_model (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :
    sym (cyclic G t 0 k) l - sym (cyclic G t 0 0) l = model G t k 0 (3/2) l := by
  simp only [cycle,model,diff,sub_zero,add_zero,(origin G t).1]
  ring

theorem mixed_model (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :
    sym (across G t k) l - sym (cyclic G t 0 0) l = model G t k 0 1 l := by
  rw [cycle]
  simp only [sym,across,model,diff,sub_zero,add_zero,(origin G t).1,
    show -l+k = -(l-k) by abel,show -l-k = -(l+k) by abel,even]
  ring

theorem angular_model (G : KineticMatrix) (t : ℝ) (m k l : Grid 4) :
    (sym (cyclic G t m k) l + sym (cyclic G t (-m) k) l)/2 -
      sym (cyclic G t 0 k) l = model G t m k (3/2) l := by
  simp only [cycle,model,diff,sub_zero,add_zero,sub_neg_eq_add,← sub_eq_add_neg,
    (origin G t).1,even,show l-(k-m) = (l-k)+m by abel,
    show l-(k+m) = (l-k)-m by abel,← add_sub_assoc,add_assoc]
  ring

theorem zero_target (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    target G t k 0 (3/2) = triangleShape G t 0 k := by
  have he : arg G t 0 = 0 := by simp [arg,matrixForm,periodicFrequency,gridPoint]
  have hc : cutoff 0 = 1 := by simp [cutoff]
  simp only [target,diff,heatLeg,halfLeg,triangleShape,he,zero_add,add_zero,sub_zero,
    zero_sub,arg_neg,zero_div,hc]
  ring

theorem mixed_target (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    target G t k 0 1 = 4*cutoff (arg G t k)+4*cutoff (arg G t k/2)-8 := by
  have he : arg G t 0 = 0 := by simp [arg,matrixForm,periodicFrequency,gridPoint]
  have hc : cutoff 0 = 1 := by simp [cutoff]
  simp only [target,diff,heatLeg,halfLeg,he,zero_add,zero_sub,arg_neg,zero_div,hc]
  ring

theorem angular_target (G : KineticMatrix) (t : ℝ) (k m : Grid 4) :
    target G t m k (3/2) = (triangleShape G t m k+triangleShape G t (-m) k)/2 -
      triangleShape G t 0 k := by
  have he : arg G t 0 = 0 := by simp [arg,matrixForm,periodicFrequency,gridPoint]
  have hc : cutoff 0 = 1 := by simp [cutoff]
  simp only [target,diff,heatLeg,halfLeg,triangleShape,he,add_zero,sub_zero,
    sub_neg_eq_add,← sub_eq_add_neg,arg_neg,hc]
  ring

end Twist
end Critical.TwoLoop.Quadrature
