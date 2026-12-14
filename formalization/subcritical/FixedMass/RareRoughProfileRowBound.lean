import FixedMass.RareRoughProfileCellBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The kernel envelope's weight is integrable with a four-dimensional
scaling factor, which yields the pointwise bound on a lattice cell. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

def rareRoughRowWeight (η : ℝ) (x y : Coordinates 4) : ℝ :=
  (1+dist x y/η)^(-16:ℝ)

theorem exists_rareRoughRowWeight_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 < η → ∀ x : Coordinates 4,
      Integrable (rareRoughRowWeight η x) ∧ (∫ y, rareRoughRowWeight η x y) = C*η^4 := by
  let f (z : Coordinates 4) := (1+‖z‖)^(-16:ℝ)
  let C := ∫ z,f z
  have hf (z : Coordinates 4) : 0 ≤ f z := Real.rpow_nonneg (by positivity) _
  have hfI : Integrable f := integrable_one_add_norm (μ := (volume : Measure (Coordinates 4)))
    (r := 16) (by norm_num [Module.finrank_pi_fintype])
  refine ⟨C,integral_nonneg hf,?_⟩
  intro η hη x
  let e (z : Coordinates 4) := η⁻¹ • z
  have he : Measurable e := continuous_const.smul continuous_id |>.measurable
  have hfn : Continuous f := by
    refine (continuous_const.add continuous_norm).rpow_const fun z ↦ Or.inl ?_
    exact ne_of_gt (by positivity : 0 < 1+‖z‖)
  have heI : Integrable (f ∘ e) := by
    apply (integrable_map_measure hfn.measurable.aestronglyMeasurable he.aemeasurable).mp
    rw [show Measure.map e volume = ENNReal.ofReal |((η⁻¹)^Module.finrank ℝ (Coordinates 4))⁻¹| • volume
      from Measure.map_addHaar_smul volume (inv_ne_zero hη.ne')]
    exact hfI.smul_measure ENNReal.ofReal_ne_top
  have hShift : rareRoughRowWeight η x = fun y ↦ (f ∘ e) (x-y) := by
    funext y
    change (1+dist x y/η)^(-16:ℝ) = (1+‖η⁻¹ • (x-y)‖)^(-16:ℝ)
    rw [dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le),div_eq_mul_inv,mul_comm η⁻¹]
  refine ⟨hShift ▸ heI.comp_sub_left x,?_⟩
  rw [hShift,integral_sub_left_eq_self]
  change (∫ z, f (η⁻¹ • z)) = C*η^4
  rw [Measure.integral_comp_inv_smul volume f η]
  norm_num [Module.finrank_pi_fintype,abs_of_nonneg (pow_nonneg hη.le 4),C,mul_comm]

set_option maxHeartbeats 2300000 in
theorem exists_rareRoughProfile_cell_product_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {η : ℝ}, 0 < η → ∀ (T : Coordinates 4 → Coordinates 4 → ℂ) (v : Coordinates 4 → ℂ),
      (∀ x, Measurable fun y ↦ T x y * v y) →
      ∀ {K A : ℝ}, 0 ≤ K → 0 ≤ A →
      (∀ y, ‖v y‖ ≤ A) →
      let F (x y : Coordinates 4) := η^6*(1+dist x y/η)^16*‖T x y‖
      (∀ x y, F x y ≤ K) →
      ∀ i : Fin 4 → ℤ, ∀ x ∈ closedBall (rareRoughLatticePoint η i) η,
        ‖∫ y,T x y*v y‖ ≤ (C*A/η^2)*rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i) := by
  obtain ⟨C,hC,hW⟩ := exists_rareRoughRowWeight_integral
  refine ⟨C,hC,?_⟩
  intro η hη T v hMeas K A hK hA hV F hKernel i x hx
  let b := rareRoughCellLimitSupremum η F (rareRoughLatticePoint η i)
  have hb (y : Coordinates 4) : F x y ≤ b :=
    le_csSup (⟨K,by rintro _ ⟨u,rfl⟩; exact hKernel u.1.1 u.2⟩ :
      BddAbove (range (fun y : closedBall (rareRoughLatticePoint η i) η × Coordinates 4 ↦ F y.1.1 y.2)))
      ⟨⟨⟨x,hx⟩,y⟩,rfl⟩
  have hb₀ : 0 ≤ b := (by dsimp only [F]; positivity : 0 ≤ F x 0).trans (hb 0)
  let D := A*b/(η^6)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hPoint (y : Coordinates 4) : ‖T x y*v y‖ ≤ D*rareRoughRowWeight η x y := by
    let l := 1+dist x y/η
    have hl : 0 < l := by dsimp only [l]; positivity
    have hTy : ‖T x y‖ ≤ b/(η^6*l^16) := by
      apply (le_div_iff₀ (mul_pos (pow_pos hη _) (pow_pos hl _))).mpr
      exact (mul_comm _ _).le.trans (hb y)
    rw [norm_mul]
    refine (mul_le_mul hTy (hV y) (norm_nonneg _) (by positivity)).trans_eq ?_
    change b/(η^6*l^16)*A = D*l^(-16:ℝ)
    rw [show (-16:ℝ) = -(16:ℕ) by norm_num,Real.rpow_neg hl.le,Real.rpow_natCast]
    dsimp only [D]
    ring
  obtain ⟨hWI,hInt⟩ := hW hη x
  have hI : Integrable (fun y ↦ T x y*v y) :=
    (hWI.const_mul D).mono' (hMeas x).aestronglyMeasurable (.of_forall hPoint)
  calc
    ‖∫ y,T x y*v y‖ ≤ ∫ y,‖T x y*v y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y,D*rareRoughRowWeight η x y := integral_mono hI.norm (hWI.const_mul D) hPoint
    _ = _ := by
      rw [integral_const_mul,hInt]
      dsimp only [D]
      field_simp [hη.ne']
      <;> ring

end FixedMass
