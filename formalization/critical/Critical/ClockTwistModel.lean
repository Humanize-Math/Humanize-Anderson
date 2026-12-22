import Critical.ClockTwistPrice
import Mathlib.Algebra.QuadraticDiscriminant

/-! A common formula for the three symmetrized projections of the free third cumulant. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist









def heatLeg (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  cutoff (arg G t k)
def halfLeg (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  cutoff (arg G t k / 2)

def model (G : KineticMatrix) (t : ℝ) (x y : Grid 4) (a : ℝ) (l : Grid 4) :=
  heatLeg G t x - 1 + a/2*(diff (heatLeg G t) (l+y) x + diff (heatLeg G t) (l-y) x)

def target (G : KineticMatrix) (t : ℝ) (x y : Grid 4) (a : ℝ) :=
  4*(heatLeg G t x-1) + 2*a*diff (halfLeg G t) y x

theorem half_even (G : KineticMatrix) (t : ℝ) (x y : Grid 4) :
    diff (halfLeg G t) (-y) x = diff (halfLeg G t) y x := by
  rw [diff,diff,show -y+x = -(y-x) by abel,show -y-x = -(y+x) by abel]
  simp only [halfLeg,arg_neg,add_comm]

theorem leg_diff (r : Rule G t d) (x y : Grid 4) :
    Approx (wt G t) (fun l => gauss G t 1 l * diff (heatLeg G t) (l+y) x)
      (κ/2 * diff (halfLeg G t) y x) (160000*d*arg G t x) := by
  let F (i) := ∑' l, kernel G t i l
  have he : diff (residue G t) y x = wt G t * diff F y x - κ/2 * diff (halfLeg G t) y x := by
    simp only [diff,residue,F,halfLeg]
    ring
  have hh := difference_sum (F:=kernel G t) (fun i => (integrated r i).summable) y x
  have hh' : HasSum (fun l => gauss G t 1 l * diff (heatLeg G t) (l+y) x) (diff F y x) := by
    convert hh using 1
    ext l
    simp only [diff,kernel,heatLeg,add_assoc,add_sub_assoc]
    ring
  refine ⟨hh'.summable,?_⟩
  rw [hh'.tsum_eq,← he]
  exact angular r y x

theorem trees (r : Rule G t d) (x y : Grid 4) {a : ℝ} (ha : |a| ≤ 2) :
    Approx (wt G t) (fun l => gauss G t 1 l * model G t x y a l)
      (κ/4 * target G t x y a) (400000*d*arg G t x) := by
  have hi := ((leg_diff r x y).add (leg_diff r x (-y))).scale (a/2)
  have he := (r.ordinary.scale (heatLeg G t x-1)).add hi
  rw [half_even] at he
  have h₀ : |heatLeg G t x-1| ≤ arg G t x := by
    rw [abs_sub_comm]
    exact (cutoff_error (arg_nonneg r.wide r.time x)).2
  have h₁ : |a/2| ≤ 1 := by rw [abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]; linarith only [ha]
  have h₂ : 0 ≤ d*arg G t x := mul_nonneg r.step.le (arg_nonneg r.wide r.time x)
  refine (Approx.mono ?_ (show |heatLeg G t x-1| *(2000*d)+
      |a/2| *(160000*d*arg G t x+160000*d*arg G t x) ≤ 400000*d*arg G t x by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₀ r.step.le,mul_le_mul_of_nonneg_right h₁ h₂]))
  convert he using 1
  · ext l
    rw [model,sub_eq_add_neg l]
    ring
  · unfold target
    ring

end Twist
end Critical.TwoLoop.Quadrature
