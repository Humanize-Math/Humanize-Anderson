import FixedMass.RareRayleighRoughPoly
import FixedMass.RareMorreyHeat

/-! A finite square bound on the envelope suprema controls the local
L² norm of the selected kernel applied to a bounded smoothed input. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem exists_rareRough_lattice_cover {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ Q : Finset (Fin 4 → ℤ),
      (∀ i ∈ Q, ‖rareRoughLatticePoint η i‖ ≤ M+η) ∧
      ∀ x ∈ closedBall (0:Coordinates 4) M,
        ∃ i ∈ Q, x ∈ closedBall (rareRoughLatticePoint η i) η := by
  let K := ⌈(M+η)/η⌉
  let Q := (Fintype.piFinset (fun _ : Fin 4 ↦ Finset.Icc (-K) K)).filter
    (fun i ↦ ‖rareRoughLatticePoint η i‖ ≤ M+η)
  refine ⟨Q,fun i hi ↦ (Finset.mem_filter.mp hi).2,?_⟩
  intro x hx
  let i (j : Fin 4) : ℤ := ⌊x j/η⌋
  have hx' : ‖x‖ ≤ M := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hab (j : Fin 4) : |x j-η*(i j:ℝ)| ≤ η := by
    have hu := (le_div_iff₀ hη).mp (Int.floor_le (x j/η))
    have hv := (div_lt_iff₀ hη).mp (Int.lt_floor_add_one (x j/η))
    have hw : 0 ≤ x j-η*(i j:ℝ) := by dsimp only [i]; linarith only [hu]
    rw [abs_of_nonneg hw]
    dsimp only [i]
    linarith only [hv]
  have hDist : x ∈ closedBall (rareRoughLatticePoint η i) η := by
    rw [mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hη.le]
    exact hab
  have hNorm : ‖rareRoughLatticePoint η i‖ ≤ M+η := by
    have h := dist_triangle (rareRoughLatticePoint η i) x (0:Coordinates 4)
    rw [dist_zero_right,dist_zero_right,dist_comm (rareRoughLatticePoint η i) x] at h
    exact h.trans ((add_le_add (mem_closedBall.mp hDist) hx').trans_eq (add_comm _ _))
  have hi (j : Fin 4) : |(i j:ℝ)| ≤ (M+η)/η := by
    apply (le_div_iff₀ hη).mpr
    have h := (pi_norm_le_iff_of_nonneg (add_nonneg hM hη.le)).mp hNorm j
    change |η*(i j:ℝ)| ≤ M+η at h
    simpa only [abs_mul,abs_of_pos hη,mul_comm η] using h
  have hiK (j : Fin 4) : |i j| ≤ K := by
    have h := (hi j).trans (Int.le_ceil ((M+η)/η))
    exact_mod_cast h
  refine ⟨i,Finset.mem_filter.mpr ⟨?_,hNorm⟩,hDist⟩
  rw [Fintype.mem_piFinset]
  intro j
  exact Finset.mem_Icc.mpr (abs_le.mp (hiK j))

theorem rareRough_integral_sq_le_sum_cells
    {η M A : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (Q : Finset (Fin 4 → ℤ)) (F : Coordinates 4 → Coordinates 4 → ℝ)
    (v : EuclideanRealL2)
    (hCover : ∀ x ∈ closedBall (0:Coordinates 4) M,
      ∃ i ∈ Q, x ∈ closedBall (rareRoughLatticePoint η i) η)
    (hPoint : ∀ i ∈ Q, ∀ᵐ x ∂(volume : Measure (Coordinates 4)),
      x ∈ closedBall (rareRoughLatticePoint η i) η →
        ‖v x‖ ≤ A*rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i)) :
    (∫ x in closedBall (0:Coordinates 4) M, (v x)^2) ≤
      (2*η)^4*A^2*(∑ i ∈ Q, (rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i))^2) := by
  let E := closedBall (0:Coordinates 4) M
  let Eᵢ (i : Fin 4 → ℤ) := closedBall (rareRoughLatticePoint η i) η
  let g (x : Coordinates 4) := (v x)^2
  have hg : Integrable g := rareEuclideanL2_integrable_sq v
  have hE (i : Fin 4 → ℤ) : MeasurableSet (Eᵢ i) := isClosed_closedBall.measurableSet
  have hF (i : Fin 4 → ℤ) : Integrable ((Eᵢ i).indicator g) := hg.indicator (hE i)
  have hCoverI : (∫ x in E,g x) ≤ ∑ i ∈ Q, ∫ x in Eᵢ i,g x := by
    have hSum := integral_finset_sum Q (fun i _ ↦ hF i)
    simp_rw [integral_indicator (hE _)] at hSum
    rw [← integral_indicator isClosed_closedBall.measurableSet,← hSum]
    apply integral_mono (hg.indicator isClosed_closedBall.measurableSet) (integrable_finset_sum Q (fun i _ ↦ hF i))
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨i,hi,hx'⟩ := hCover x hx
      rw [indicator_of_mem hx,← indicator_of_mem hx' g]
      exact Finset.single_le_sum (f := fun j ↦ (Eᵢ j).indicator g x)
        (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hi
    · rw [indicator_of_not_mem hx]
      exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hVol (i : Fin 4 → ℤ) : volume.real (Eᵢ i) = (2*η)^4 := by
    rw [Measure.real,Real.volume_pi_closedBall _ hη.le]
    simp only [Fintype.card_fin,← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*η)]
    exact ENNReal.toReal_ofReal (by positivity)
  have hCell (i : Fin 4 → ℤ) (hi : i ∈ Q) :
      (∫ x in Eᵢ i,g x) ≤ (2*η)^4*(A*rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i))^2 := by
    let B := A*rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i)
    haveI : IsFiniteMeasure ((volume : Measure (Coordinates 4)).restrict (Eᵢ i)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hh : ∀ᵐ x ∂((volume : Measure (Coordinates 4)).restrict (Eᵢ i)), g x ≤ B^2 :=
      (ae_restrict_iff' (hE i)).mpr ((hPoint i hi).mono fun x hx hx' ↦ by
        have h := pow_le_pow_left₀ (norm_nonneg _) (hx hx') 2
        simpa only [Real.norm_eq_abs,sq_abs,g,B] using h)
    refine (integral_mono_ae hg.restrict (integrable_const (B^2)) hh).trans_eq ?_
    rw [setIntegral_const,hVol,smul_eq_mul]
  calc
    _ ≤ ∑ i ∈ Q, ∫ x in Eᵢ i,g x := hCoverI
    _ ≤ ∑ i ∈ Q, (2*η)^4*(A*rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i))^2 :=
      Finset.sum_le_sum hCell
    _ = _ := by simp_rw [mul_pow,← mul_assoc,Finset.mul_sum]

end FixedMass
