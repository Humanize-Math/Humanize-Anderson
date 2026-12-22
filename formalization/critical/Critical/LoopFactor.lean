import Critical.LoopDet

/-! Working with the relative perturbation G⁻¹Z keeps the exact
determinant identity. Only entrywise control is needed. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open Modes
variable {G Z V H : KineticMatrix} {q D K E c b₀ τ : ℝ}

theorem factor (hg : 0 < G.det) (Z : KineticMatrix) :
    ∃ V : KineticMatrix, G*V = Z ∧
      Real.sqrt (G+Z).det = Real.sqrt G.det * Real.sqrt (1+V).det := by
  let V := G⁻¹ * Z
  have he : G*V = Z := by
    rw [show V = G⁻¹*Z from rfl,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.ne'),Matrix.one_mul]
  have hh : G+Z = G*(1+V) := by rw [Matrix.mul_add,Matrix.mul_one,he]
  exact ⟨V,he,by rw [hh,Matrix.det_mul,Real.sqrt_mul hg.le]⟩

theorem perturb_entry (hG : matrixCube G η) (hV : ∀ i j, |V i j| ≤ M)
    (i j : Fin 4) : |(G*V) i j - V i j| ≤ 4*η*M := by
  have he : (G*V) i j - V i j = ((G-1)*V) i j := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply]
  rw [he,Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => show |(G-1) i k * V k j| ≤ η*M by
      rw [abs_mul,Matrix.sub_apply]
      exact mul_le_mul (hG i k) (hV k j) (abs_nonneg _) ((abs_nonneg _).trans (hG i k)))).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem relative_size (hu : η ≤ 1/8) (hG : matrixCube G η) (he : G*V = Z)
    (hZ : ∀ i j, |Z i j| ≤ M) : ∀ i j, |V i j| ≤ 2*M := by
  let f (z : Fin 4 × Fin 4) := |V z.1 z.2|
  obtain ⟨⟨k,l⟩,_,hh⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have h (i j : Fin 4) : |V i j| ≤ |V k l| := hh (i,j) (Finset.mem_univ _)
  have hp := perturb_entry hG h k l
  rw [he,abs_sub_comm] at hp
  have hx := abs_sub_le (V k l) (Z k l) 0
  rw [sub_zero,sub_zero] at hx
  intro i j
  linarith only [h i j,hp,hx,hZ k l,mul_le_mul_of_nonneg_right hu (abs_nonneg (V k l))]

theorem trace_cost_entry (h : ∀ i j, |V i j-Z i j| ≤ M) :
    |V.trace-Z.trace| ≤ 4*M := by
  simp only [Matrix.trace,Matrix.diag_apply,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => h i i)).trans_eq (by simp))

end Critical.TwoLoop.Return.Difference
