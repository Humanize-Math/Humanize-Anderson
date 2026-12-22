import PaperAlignment.TalentiPullback

/-! Linear changes of variables for the weak four-dimensional Sobolev estimate. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix TwoLoop.Quadrature
open scoped Matrix ENNReal
set_option maxHeartbeats 950000


variable {B G : KineticMatrix}


variable {u : X → ℝ} {du : Fin 4 → X → ℝ}


def energy (G : KineticMatrix) (du : Fin 4 → X → ℝ) :=
  ∫ x, matrixForm G (fun i => du i x)

theorem gram_energy (B : KineticMatrix) (hd : ∀ i, MemLp (du i) 2 volume) :
    energy (Bᵀ * B) du = ∑ i, ∫ x, (along du (B i) x)^2 := by
  unfold energy
  simp_rw [gram_form]
  exact integral_finset_sum _ (f := fun i x => (along du (B i) x)^2)
    (fun i _ => (along_mem hd _).integrable_sq)

theorem pulled_energy (h : B.det ≠ 0) (hd : ∀ i, MemLp (du i) 2 volume) :
    gradientEnergy4 (pulled h du) = |B.det|⁻¹ * energy (Bᵀ * B) du := by
  rw [gradientEnergy4,gram_energy B hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    change_integral h (fun x => (along du (B i) x)^2)

theorem restore_constant {d S U E : ℝ} (hd : 0 < d)
    (h : S * Real.sqrt (d⁻¹ * U) ≤ d⁻¹ * E) :
    S * Real.sqrt d * Real.sqrt U ≤ E := by
  have hn := (Real.sqrt_pos.mpr hd).ne'
  have he : d * (Real.sqrt d)⁻¹ = Real.sqrt d :=
    (mul_inv_eq_iff_eq_mul₀ hn).mpr (Real.mul_self_sqrt hd.le).symm
  calc
    _ = S * (d * (Real.sqrt d)⁻¹) * Real.sqrt U := by rw [he]
    _ = d * (S * Real.sqrt (d⁻¹ * U)) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr hd.le),Real.sqrt_inv]
      ring
    _ ≤ d * (d⁻¹ * E) := mul_le_mul_of_nonneg_left h hd.le
    _ = E := by rw [mul_inv_cancel_left₀ hd.ne']

/-- The factor on the four-dimensional weak inequality is
S times the fourth root of det G. No regularity of u beyond weak H¹ is used. -/
theorem sharp_sobolev (hg : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hu : MemLp u 2 volume) (hd : ∀ i, MemLp (du i) 2 volume)
    (hw : hasWeakGradient4 u du) :
    MemLp u 4 volume ∧
      Real.sqrt (32 * Real.pi ^ 2 / 3) * Real.sqrt (Real.sqrt G.det) *
        Real.sqrt (∫ x, (u x)^4) ≤ energy G du := by
  refine ⟨(FixedMass.talenti_sharp_sobolev_four u du hu hd hw).1,?_⟩
  obtain ⟨B,rfl⟩ := gram hg hs
  have hn := gram_nonsingular hg
  have hh := (FixedMass.sobolev_four_of_weak_gradient _ _ (change_mem hn hu)
    (pulled_mem hn hd) (pulled_weak hn hu hd hw)).2
  have he : (∫ x, ((u ∘ change hn) x)^4) = |B.det|⁻¹ * ∫ x, (u x)^4 :=
    change_integral hn (fun x => (u x)^4)
  have he' := pulled_energy hn hd
  unfold gradientEnergy4 at he'
  rw [he,he'] at hh
  rw [Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs]
  exact restore_constant (abs_pos.mpr hn) hh

#print axioms sharp_sobolev

end Critical.Modes.Anisotropic
