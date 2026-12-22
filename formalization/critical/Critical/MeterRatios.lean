import Critical.ClockProfileDet
import Critical.LoopAsymptotic

/-! A quantitative two-point estimate for the actual scalar clock.
The kinetic error costs one power of the length and the variance
error costs two. Only the base matrix needs a cube estimate. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open PAM4D FixedMass Modes Return
set_option maxHeartbeats 230000

variable {G Q : KineticMatrix} {a b t x y z u v K : ℝ}

theorem root_lipschitz (hG : matrixCube G (1/32)) (hu : u ≤ 1/64)
    (hQ : ∀ i j, |Q i j - G i j| ≤ u) :
    Real.sqrt G.det ≤ 2 ∧ |Real.sqrt Q.det - Real.sqrt G.det| ≤ 36*u := by
  have hc := det_control (by norm_num) le_rfl hG
  have h₀ : 0 < Real.sqrt G.det := by linarith only [abs_le.mp hc]
  have h₁ : Real.sqrt G.det ≤ 2 := by linarith only [abs_le.mp hc]
  have h₂ : matrixCube G (1/8) := fun i j => (hG i j).trans (by norm_num)
  have he := (determinant_bound (Z:=Q-G) h₀ h₂ hQ hu).2
  rw [show G+(Q-G) = Q by abel,show Real.sqrt Q.det / Real.sqrt G.det - 1 =
    (Real.sqrt Q.det-Real.sqrt G.det)/Real.sqrt G.det by rw [sub_div,div_self h₀.ne']] at he
  rw [abs_div,abs_div,abs_of_pos h₀,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ h₀] at he
  have hp := (abs_nonneg _).trans (hQ 0 0)
  exact ⟨h₁,by linarith only [he,mul_le_mul_of_nonneg_left h₁ hp]⟩

theorem scalar_lipschitz (hK : 0 < K) (hx : 1/K ≤ x) (hy : 1/K ≤ y)
    (hb : |b| ≤ 2) (ha : |a-b| ≤ z) (hv : |x-y| ≤ v) :
    |a/(d₀*x) - b/(d₀*y)| ≤ (z*K+2*v*K^2)/d₀ := by
  have hd := d₀_range.1
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hi : x⁻¹ ≤ K := (inv_le_comm₀ hx' hK).mpr (by rwa [← one_div])
  have hj : y⁻¹ ≤ K := (inv_le_comm₀ hy' hK).mpr (by rwa [← one_div])
  have he : a/(d₀*x) - b/(d₀*y) = ((a-b)*x⁻¹ + b*(y-x)*(x⁻¹*y⁻¹))/d₀ := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hd]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hd.le
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hx'),
    abs_of_pos (inv_pos.mpr hy'),abs_sub_comm y,sq]
  exact add_le_add (mul_le_mul ha hi (by positivity) ((abs_nonneg _).trans ha))
    (mul_le_mul (mul_le_mul hb hv (abs_nonneg _) zero_le_two)
      (mul_le_mul hi hj (by positivity) hK.le) (by positivity)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hv)))

theorem clock_lipschitz (hG : matrixCube G (1/32)) (hu : u ≤ 1/64)
    (hQ : ∀ i j, |Q i j - G i j| ≤ u)
    (hK : 0 < K) (hx : 1/K ≤ x) (hy : 1/K ≤ y) (hv : |x-y| ≤ v) :
    |Real.sqrt Q.det/(d₀*x) - Real.sqrt G.det/(d₀*y)| ≤
      (36*u*K+2*v*K^2)/d₀ := by
  obtain ⟨hh,h⟩ := root_lipschitz hG hu hQ
  exact scalar_lipschitz hK hx hy ((abs_of_nonneg (Real.sqrt_nonneg _)).le.trans hh) h hv

end Critical.TwoLoop.Physical
