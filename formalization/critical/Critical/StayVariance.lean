import Critical.StayTrace
import Critical.StaySums

/-!
# First-contact bounds from the two Fourier variance estimates

The second corrector retains the stronger bound g^(31/8) on its
squared norm. The heat remainder uses the extra factor g⁴ from
the number of modes at radius √S/g.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S : ℝ}

structure Estimates (a : Source Q d S) (g K : ℝ) (k : Grid 4) where
  c : ℝ
  C : ℝ
  hc : 0 < c
  hC : 0 ≤ C
  allowance : 4*(C*greenCost c + 1) ≤ K
  hw : Variance Q (fun x => a.W x (torusOperatorMode 1 k))
    (fun j => C*g^2*S^2*Real.exp (-c*S*matrixSymbol a.G j))
  hy : Variance Q (a.y g k)
    (fun j => C*g^(63/16:ℝ)*S^2*Real.exp (-c*S*matrixSymbol a.G j))

namespace Estimates

private theorem weighted {D A c : ℝ} {G : KineticMatrix}
    {f : Grid 4 → ℝ} {t : Finset (Grid 4)} (hD : 0 ≤ D)
    (ha : S^2 * (∑ j ∈ t, Real.exp (-c*S*matrixSymbol G j)*f j) ≤ A) :
    (∑ j ∈ t, f j * (D*S^2*Real.exp (-c*S*matrixSymbol G j))) ≤ D*A := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha hD)
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {a : Source Q d S} {g K : ℝ} {k : Grid 4} (h : Estimates a g K k)
  (hg : 0 < g) (hu : g ≤ 1) (hs : 0 < S)

theorem budget : h.C * greenCost h.c ≤ K/4 := by linarith only [h.allowance]

include h hg hu hs

theorem single (t : Finset (Grid 4)) :
    (∑ j ∈ t, greenSymbol a.G S g j * (h.C*g^2*S^2*Real.exp (-h.c*S*matrixSymbol a.G j))) ≤
      h.C*greenCost h.c*g^2 := by
  have ha := (green_sums h.hc a.cube hs hg hu t).1
  exact (weighted (mul_nonneg h.hC (sq_nonneg _)) ha).trans_eq (by ring)

theorem first : Second (Q : Measure Ω) (a.p₁ g k) (K*g^(7/4:ℝ)) := by
  have hp := mul_nonneg h.hC (greenCost_nonneg h.hc)
  refine a.first_second hg hs k h.hw fun t => ?_
  have ha := (green_sums h.hc a.cube hs hg hu t).2.1
  refine (weighted (mul_nonneg h.hC (sq_nonneg g)) ha).trans ?_
  have he : g^2 * g^(-1/16:ℝ) = g^(31/16:ℝ) := by
    rw [← Real.rpow_natCast g 2,← Real.rpow_add hg]
    norm_num
  calc
    _ = h.C*greenCost h.c*g^(31/16:ℝ) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul (by linarith only [hp,h.budget])
      (Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)) (by positivity)
      (by linarith only [hp,h.budget])

theorem second : Second (Q : Measure Ω) (a.p₂ g k) (K/4*g^(31/8:ℝ)) := by
  refine a.second_second hg hs k h.hy fun t => ?_
  have ha := (green_sums h.hc a.cube hs hg hu t).2.1
  refine (weighted (mul_nonneg h.hC (Real.rpow_nonneg hg.le (63/16:ℝ))) ha).trans ?_
  have he : g^(63/16:ℝ) * g^(-1/16:ℝ) = g^(31/8:ℝ) := by
    rw [← Real.rpow_add hg]
    norm_num
  calc
    _ = h.C*greenCost h.c*g^(31/8:ℝ) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.budget (by positivity)

theorem tail : Second (Q : Measure Ω) (a.tail g k) (K*g^(43/8:ℝ)) := by
  have hC := h.hC
  have hc := h.hc
  have hp := mul_nonneg h.hC (greenCost_nonneg h.hc)
  have hg' : g^(63/16:ℝ) ≤ g^2 := by
    rw [← Real.rpow_natCast g 2]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  refine a.tail_second hg hs k h.hw h.hy fun t => ?_
  have ha := (green_sums h.hc a.cube hs hg hu t).2.2
  calc
    _ ≤ 4*h.C*g^2 * (S^2 * ∑ j ∈ t, (heatSymbol a.G S g j)^2) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hx : 0 < matrixSymbol a.G j := (matrixHeat a.G a.cube).pos j
      have he : Real.exp (-h.c*S*matrixSymbol a.G j) ≤ 1 := by
        rw [Real.exp_le_one_iff,neg_mul,neg_mul]
        exact neg_nonpos.mpr (by positivity)
      have h₁ := mul_le_of_le_one_right (by positivity : 0 ≤ h.C*g^2*S^2) he
      have h₂ := (mul_le_of_le_one_right (by positivity : 0 ≤ h.C*g^(63/16:ℝ)*S^2) he).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' hC) (sq_nonneg _))
      refine (mul_le_mul_of_nonneg_left
        (show 2*(h.C*g^2*S^2*Real.exp (-h.c*S*matrixSymbol a.G j)) +
          2*(h.C*g^(63/16:ℝ)*S^2*Real.exp (-h.c*S*matrixSymbol a.G j)) ≤ 4*h.C*g^2*S^2
          by linarith only [h₁,h₂]) (sq_nonneg (heatSymbol a.G S g j))).trans_eq (by ring)
    _ ≤ 4*h.C*g^2 * (greenCost h.c*g^4) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 4*(h.C*greenCost h.c)*g^6 := by ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast g 6]
      exact mul_le_mul (by linarith only [h.budget])
        (Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)) (by positivity)
        (by linarith only [hp,h.budget])

end Estimates
end Critical.Stay.Source
