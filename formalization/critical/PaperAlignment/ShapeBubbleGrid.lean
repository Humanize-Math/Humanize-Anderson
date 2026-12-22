import PaperAlignment.ShapeBubblePlane

/-! The exact unit-torus variance series at the physical cutoff. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}

variable {L ℓ : ℝ} {M : KineticMatrix}

def gridNodes (L ℓ : ℝ) (M : KineticMatrix) : Fin 5 → ℝ :=
  fun i => sumZ (sample m n i) L⁻¹ ((L⁻¹*ℓ)^2) M

def gridSpeed (L ℓ : ℝ) (M : KineticMatrix) (t : ℝ) :=
  slope (gridNodes m n L ℓ M) t

theorem grid_deriv (L ℓ : ℝ) (M : KineticMatrix) (t : ℝ) :
    HasDerivAt (polynomial (gridNodes m n L ℓ M)) (gridSpeed m n L ℓ M t) t :=
  polynomial_deriv _ _

theorem lattice_mix (ht : t ∈ Icc (0:ℝ) 1) (ε τ : ℝ) (M : KineticMatrix) (k : Grid 4) :
    lattice (segment m n t ht) ε τ M k =
      ∑ i, weight t i * lattice (sample m n i) ε τ M k := by
  have he (f : UnitTorusMollifier) : lattice f ε τ M k =
      4 * density f (ε • periodicFrequency 1 k) * cutoffGreenSymbol τ (matrixSymbol M k)^2 := by
    unfold lattice covariance density
    ring
  simp only [he,at_density m n ht,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem grid_hasSum
    (hs : ∀ i, HasSum (lattice (sample m n i) L⁻¹ ((L⁻¹*ℓ)^2) M)
      (gridNodes m n L ℓ M i)) (ht : t ∈ Icc (0:ℝ) 1) :
    HasSum (lattice (segment m n t ht) L⁻¹ ((L⁻¹*ℓ)^2) M)
      (polynomial (gridNodes m n L ℓ M) t) := by
  refine (hasSum_sum (s := Finset.univ) fun i _ =>
    (hs i).mul_left (weight t i)).congr_fun fun k => ?_
  exact lattice_mix m n ht _ _ _ k

theorem origin_factor : d origin = d₀ := by
  have he : tensor origin = 1 := tensor_eq (fun i j => by simp [origin,Matrix.one_apply,eq_comm])
  rw [d,he,Matrix.det_one,Real.sqrt_one,div_one]

theorem origin_B : B m origin = d₀ * (profilePart m / 2) := by
  rw [B,constant_origin,factor,d₀]
  field_simp
  ring

theorem norm_entries {η : ℝ} (h : matrixCube (Matrix.of Q) η) : ‖Q - origin‖ ≤ η := by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [pi_norm_le_iff_of_nonempty]
  intro j
  rw [Real.norm_eq_abs]
  exact h i j

theorem near_origin (m : UnitTorusMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ : ℝ in atTop, ∀ Q : Entries, matrixCube (Matrix.of Q) (1/ℓ^3) →
      |B m Q - B m origin| ≤ C/ℓ^3 := by
  have hd : DifferentiableAt ℝ (B m) origin :=
    ((B_smooth m).contDiffAt (interior_open.mem_nhds origin_mem)).differentiableAt (by simp)
  obtain ⟨C,hC,hh⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp hh.bound
  have ht : Tendsto (fun ℓ : ℝ => 1/ℓ^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0))
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with ℓ hℓ Q hQ
  have hn := norm_entries hQ
  have hv := hf (y := Q) (by rw [dist_eq_norm]; exact hn.trans_lt hℓ)
  rw [Real.norm_eq_abs] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left hn hC.le).trans_eq (by ring))

end Critical.TwoLoop.Return.FinitePart.Mixing
end
