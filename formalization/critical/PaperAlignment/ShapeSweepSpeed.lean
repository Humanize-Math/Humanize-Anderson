import PaperAlignment.ShapeSweepPlace
import Critical.MeterRatios
import Critical.StripBalance

/-! The terminal speed bounds in (g,G) coordinates imply uniform speeds
for the determinant-adjusted clock along all short forward chords. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory TwoLoop TwoLoop.Return
variable {L B s : ℝ} {w : Place} {u : Body}

def forward (w : Place) (u : Body) (s : ℝ) : Place :=
  (w.1+s,w.2+s • u)

def price (B : ℝ) := B + (36*B+2*(B+1))/d₀

theorem min_charge {z : Body} (hL : 0 < L) (hz : z.Inside L) :
    1/L ≤ z.2.1^2 := by
  have hh : 1 ≤ z.2.1 * Real.sqrt L := by linarith only [Real.one_le_pi_div_two,hz.strength.1]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 2
  rwa [one_pow,mul_pow,Real.sq_sqrt hL.le,← div_le_iff₀ hL] at h

theorem clock_formula (z : Body) :
    z.clock = Real.sqrt z.G.det / (d₀ * z.2.1^2) := by
  have hπ := Real.pi_pos
  rw [Body.clock,d₀]
  simp only [div_eq_mul_inv,mul_inv,inv_inv,one_mul]
  ring

theorem matrix_change (hL : 0 < L) (hs : 0 ≤ s)
    (hu : L * ‖u.2.2‖ ≤ B) (i j : Fin 4) :
    |(forward w u s).2.G i j - w.2.G i j| ≤ B/L*s := by
  have hv := (norm_le_pi_norm u.2.2 (Body.index i j)).trans
    ((le_div_iff₀' hL).mpr hu)
  rw [Real.norm_eq_abs] at hv
  change |(1:KineticMatrix) i j + (w.2.2.2 (Body.index i j)+s*u.2.2 (Body.index i j))
    - ((1:KineticMatrix) i j + w.2.2.2 (Body.index i j))| ≤ _
  rw [add_sub_add_left_eq_sub,add_sub_cancel_left,abs_mul,abs_of_nonneg hs,mul_comm]
  exact mul_le_mul_of_nonneg_right hv hs

theorem price_ge (hB : 0 ≤ B) : B ≤ price B := by
  have := d₀_range.1
  unfold price
  exact le_add_of_nonneg_right (by positivity)

theorem chord_clock (hL : 0 < L) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hm : L * ‖u.2.2‖ ≤ B) (hb : B/L*s ≤ 1/64)
    (hg : matrixCube w.2.G (1/32)) (h : w.2.Inside L) (h' : (forward w u s).2.Inside L)
    (hu : L^2*|2*w.2.2.1*u.2.1+s*u.2.1^2| ≤ B+1) :
    |(forward w u s).2.clock - w.2.clock| ≤ price B*s := by
  have hv : |(forward w u s).2.2.1^2 - w.2.2.1^2| ≤ (B+1)/L^2*s := by
    change |(w.2.2.1+s*u.2.1)^2-w.2.2.1^2| ≤ _
    rw [show (w.2.2.1+s*u.2.1)^2-w.2.2.1^2 =
      (2*w.2.2.1*u.2.1+s*u.2.1^2)*s by ring,abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity : 0 < L^2)).mpr hu) hs
  rw [clock_formula,clock_formula]
  refine (TwoLoop.Physical.clock_lipschitz hg hb (matrix_change hL hs hm)
    hL (min_charge hL h') (min_charge hL h) hv).trans ?_
  rw [show (36*(B/L*s)*L+2*((B+1)/L^2*s)*L^2)/d₀ =
    ((36*B+2*(B+1))/d₀)*s by field_simp; ring,price,add_mul]
  exact le_add_of_nonneg_left (mul_nonneg hB hs)

end Sweep
end Critical.Shape
