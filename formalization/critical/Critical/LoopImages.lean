import Critical.LoopLattice

/-! The t factor from the time convolution makes the sum over
all translated images uniformly O(L⁻²) down to time zero. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D
local notation "X" => Coordinates 4
variable {L t : ℝ} {x : X} {k : Grid 4}

def euclidean (t : ℝ) (x : X) := Real.exp (-squareSum x/(4*t))/t

def period (L t : ℝ) (x : X) := (4*Real.pi)^2*t*periodHeat4Real L t x

theorem normalized (ht : 0 < t) (x : X) :
    (4*Real.pi)^2*t*euclideanHeat4 t x = euclidean t x := by
  unfold euclideanHeat4 euclidean
  field_simp [Real.pi_ne_zero]
  ring

theorem periodic_sum (hL : 0 < L) (ht : 0 < t) (x : X) :
    HasSum (fun k : Grid 4 => euclidean t (x + gridPoint L k)) (period L t x) := by
  obtain ⟨hs,he⟩ := euclideanHeat4_summable_lattice hL ht x
  have hh := hs.hasSum.mul_left ((4*Real.pi)^2*t)
  rw [he] at hh
  exact hh.congr_fun (fun _ => (normalized ht _).symm)

private theorem small_exp {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1/u := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le hu (by linarith only [Real.add_one_le_exp u])

theorem translated (hL : 0 < L) (hx : ‖x‖ ≤ L/2) (ht : 0 < t)
    (hu : t ≤ L^2) (hk : k ≠ 0) :
    euclidean t (x + gridPoint L k) ≤ (32/L^2)*envelope k := by
  have h₁ := lattice_min hk
  have h₂ := lattice_shift hL hx k
  have h₃ := mul_le_mul_of_nonneg_right hu (zero_le_one.trans h₁)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg L)
  have hb : -squareSum (x + gridPoint L k)/(4*t) ≤ -latticeSq k/32 + -(L^2/(32*t)) := by
    rw [div_le_iff₀ (by positivity),add_mul,neg_mul,
      show L^2/(32*t) * (4*t) = L^2/8 by field_simp;ring]
    linarith only [h₂,h₃,h₄]
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_add] at he
  unfold euclidean envelope
  refine (div_le_div_of_nonneg_right he ht.le).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (small_exp (by positivity)) (Real.exp_pos _).le) ht.le).trans_eq ?_
  field_simp
  ring

end Critical.TwoLoop.Return
