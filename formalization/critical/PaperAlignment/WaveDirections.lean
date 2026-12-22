import PaperAlignment.WaveTheta

/-! Reconstruction from the ten frequencies, including the factor
(2π)² in the torus convention and a uniform bound for perturbations. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

abbrev Four := Matrix (Fin 4) (Fin 4) ℝ

def coord (G : Four) (p : Grid 4) :=
  (2*Real.pi)^2 * ∑ i, ∑ l, (G-1) i l * (p i:ℝ) * (p l:ℝ)

theorem one_axis (G : Four) (i : Fin 4) :
    coord G (axis i) = (2*Real.pi)^2 * (G i i-1) := by
  simp [coord,axis,Matrix.sub_apply,Matrix.one_apply,mul_ite,ite_mul]

theorem two_axes (G : Four) (i l : Fin 4) (h : i ≠ l) :
    coord G (axis i + axis l) =
      (2*Real.pi)^2 * (G i i - 1 + G i l + G l i + (G l l - 1)) := by
  simp [coord,axis,Matrix.sub_apply,Matrix.one_apply,mul_ite,ite_mul,mul_add,add_mul,
    Finset.sum_add_distrib,h,Ne.symm h]
  ring

theorem reconstruct_exact {G : Four} (hs : ∀ i j, G i j = G j i) :
    reconstruct (coord G) = G := by
  ext i l
  simp only [reconstruct,Matrix.of_apply]
  have hp := Real.pi_pos
  split
  next h =>
    subst l
    rw [one_axis]
    field_simp
  next h =>
    rw [two_axes G i l h,one_axis,one_axis,hs l i]
    field_simp
    ring

theorem reconstruct_error {f g : Grid 4 → ℝ} {D : ℝ}
    (h : ∀ i, |f (axis i)-g (axis i)| ≤ D)
    (h' : ∀ i l, i ≠ l → |f (axis i+axis l)-g (axis i+axis l)| ≤ D)
    (i l : Fin 4) : |reconstruct f i l - reconstruct g i l| ≤ D := by
  have hc : 3 ≤ (2*Real.pi)^2 := by nlinarith [Real.two_le_pi]
  have hd := (abs_nonneg _).trans (h i)
  have he : 0 < (2*Real.pi)^2 := by positivity
  simp only [reconstruct,Matrix.of_apply]
  split
  · rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos he,div_le_iff₀ he]
    exact (h i).trans (le_mul_of_one_le_right hd (by linarith))
  next hij =>
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(2*Real.pi)^2),
      div_le_iff₀ (by positivity)]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (h i),abs_le.mp (h l),abs_le.mp (h' i l hij),
      mul_le_mul_of_nonneg_left hc hd]

end Critical.Waves
