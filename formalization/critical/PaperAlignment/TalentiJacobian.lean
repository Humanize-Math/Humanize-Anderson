import PaperAlignment.TalentiDirection

/-! Linear changes of variables for the weak four-dimensional Sobolev estimate. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix TwoLoop.Quadrature
open scoped Matrix ENNReal
set_option maxHeartbeats 950000


variable {B G : KineticMatrix}

theorem gram_nonsingular (hg : matrixCube (Bᵀ * B) (1/8)) : B.det ≠ 0 := by
  have hi : Function.Injective B.mulVec := by
    intro x y he
    have hz : B *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
    have hu := (hg.elliptic (x-y)).1
    rw [gram_form,hz,show squareSum (0:X) = 0 by simp [squareSum]] at hu
    ext i
    have hi : ((x-y) i)^2 ≤ squareSum (x-y) :=
      Finset.single_le_sum (f := fun j => ((x-y) j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ _)
    have h : (x-y) i = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hi,hu]) (sq_nonneg _))
    exact sub_eq_zero.mp h
  exact ((B.isUnit_iff_isUnit_det).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero

theorem kinetic_det_pos (hg : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i) :
    0 < G.det := by
  obtain ⟨B,rfl⟩ := gram hg hs
  rw [Matrix.det_mul,Matrix.det_transpose,← sq]
  exact sq_pos_of_ne_zero (gram_nonsingular hg)

def change (h : B.det ≠ 0) : X ≃L[ℝ] X :=
  let hi : Function.Injective Bᵀ.toLin' :=
    Matrix.mulVec_injective_of_isUnit ((Bᵀ.isUnit_iff_isUnit_det).mpr
      (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact h)))
  (LinearEquiv.ofBijective Bᵀ.toLin' ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

theorem change_basis (h : B.det ≠ 0) (i : Fin 4) :
    change h (Pi.single i 1) = B i := by
  change Bᵀ *ᵥ Pi.single i 1 = B i
  simp [Matrix.mulVec_single]

theorem change_law (h : B.det ≠ 0) :
    Measure.map (change h) volume = ENNReal.ofReal |B.det⁻¹| • volume := by
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (show Bᵀ.det ≠ 0 by rw [Matrix.det_transpose];exact h)
  rw [Matrix.det_transpose] at hm
  exact hm

theorem change_mem (h : B.det ≠ 0) {p : ℝ≥0∞} {u : X → ℝ} (hu : MemLp u p volume) :
    MemLp (u ∘ change h) p volume :=
  MemLp.comp_of_map (by rw [change_law];exact hu.smul_measure ENNReal.ofReal_ne_top)
    (change h).continuous.aemeasurable

theorem change_integral (h : B.det ≠ 0) (u : X → ℝ) :
    (∫ x, u (change h x)) = |B.det|⁻¹ * ∫ x, u x := by
  have he : (∫ x, u x ∂Measure.map (change h) volume) = (∫ x, u (change h x)) :=
    integral_map_equiv (change h).toHomeomorph.toMeasurableEquiv u
  rw [← he,change_law,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv,smul_eq_mul]

end Critical.Modes.Anisotropic
