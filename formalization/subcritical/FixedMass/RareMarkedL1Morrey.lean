import FixedMass.RareMorreyHeat
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The global finite cell cover of each limiting screening potential
and the local L² estimate give the summable L¹ bound in (Bmor). -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

private theorem rare_integral_norm_closedBall_of_morrey
    (u : EuclideanRealL2) {ω M : ℝ} (hM : 0 ≤ M)
    (hMor : ∀ (z : Coordinates 4) {r : ℝ}, 0 < r →
      (∫ x in closedBall z r,(u x)^2) ≤ M*r^(2*ω))
    (z : Coordinates 4) {r : ℝ} (hr : 0 < r) :
    (∫ x in closedBall z r,‖u x‖) ≤
      Real.sqrt (((volume : Measure (Coordinates 4)) (closedBall 0 1)).toReal)*Real.sqrt M*r^2*r^ω := by
  let μ := (volume : Measure (Coordinates 4)).restrict (closedBall z r)
  let D := ((volume : Measure (Coordinates 4)) (closedBall (0 : Coordinates 4) 1)).toReal
  letI : IsFiniteMeasure μ :=
    ⟨by rw [show μ = volume.restrict (closedBall z r) from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
        exact measure_closedBall_lt_top⟩
  have hu : MemLp (⇑u) 2 μ := (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hOne : MemLp (fun _ : Coordinates 4 => (1 : ℝ)) 2 μ := memLp_const _
  have h₂ : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hOne' : MemLp (fun _ : Coordinates 4 => (1 : ℝ)) (ENNReal.ofReal 2) μ := h₂.symm ▸ hOne
  have hu' : MemLp (⇑u) (ENNReal.ofReal 2) μ := h₂.symm ▸ hu
  have hHolder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two hOne' hu'
  have hMass : (∫ _ : Coordinates 4,(1 : ℝ) ∂μ) = r^4*D := by
    rw [integral_const,smul_eq_mul,mul_one,Measure.real_def]
    rw [show μ = volume.restrict (closedBall z r) from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Measure.addHaar_closedBall' _ z hr.le]
    have hdim : Module.finrank ℝ (Coordinates 4) = 4 := by
      change Module.finrank ℝ (Fin 4 → ℝ) = 4
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    rw [hdim,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hNormU (x : Coordinates 4) : ‖u x‖ ^ (2 : ℝ) = (u x)^2 := by
    rw [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  simp only [norm_one,one_mul,Real.one_rpow,hNormU] at hHolder
  have hHolder' : (∫ x,‖u x‖ ∂μ) ≤ Real.sqrt (r^4*D)*Real.sqrt (∫ x,(u x)^2 ∂μ) := by
    simpa only [Real.sqrt_eq_rpow,hMass] using hHolder
  have hAmp : Real.sqrt (r^4*D) = r^2*Real.sqrt D := by
    rw [Real.sqrt_mul (pow_nonneg hr.le _),show r^4 = (r^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg r)]
  have hScale : Real.sqrt (M*r^(2*ω)) = Real.sqrt M*r^ω := by
    rw [Real.sqrt_mul hM,Real.sqrt_eq_rpow (r^(2*ω)),← Real.rpow_mul hr.le]
    congr 2
    ring
  rw [hAmp] at hHolder'
  exact (hHolder'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hMor z hr))
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))).trans_eq (by rw [hScale]; dsimp only [D]; ring)

theorem rare_marked_L1_and_summability_of_morrey_covers
    (u : EuclideanRealL2) (B : ℕ → Coordinates 4 → ℝ)
    {N : ℕ} (centre : ℕ → Fin N → Coordinates 4)
    {a b A ω M : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 < b) (hA : 0 < A)
    (hω : 0 < ω) (hM : 0 ≤ M)
    (hMor : ∀ (z : Coordinates 4) {r : ℝ}, 0 < r →
      (∫ x in closedBall z r,(u x)^2) ≤ M*r^(2*ω))
    (hB : ∀ i, AEStronglyMeasurable (B i) volume)
    (hSize : ∀ i x, ‖B i x‖ ≤ 2*((b*a^i)^2)⁻¹)
    (hCover : ∀ i x, B i x ≠ 0 → ∃ j, x ∈ closedBall (centre i j) (A*(b*a^i))) :
    (∀ i, Integrable (fun x => B i x*u x)) ∧ Summable (fun i => ∫ x,‖B i x*u x‖) := by
  let η (i : ℕ) := b*a^i
  let D := ((volume : Measure (Coordinates 4)) (closedBall (0 : Coordinates 4) 1)).toReal
  let C := 2*(N : ℝ)*Real.sqrt D*Real.sqrt M*A^2*A^ω
  have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.rpow_nonneg hA.le _)
  let Q (i : ℕ) (j : Fin N) := closedBall (centre i j) (A*η i)
  let v (i : ℕ) (j : Fin N) := (Q i j).indicator (fun x => ‖u x‖)
  have hη (i : ℕ) : 0 < η i := mul_pos hb (pow_pos ha₀ _)
  have hv (i : ℕ) (j : Fin N) : Integrable (v i j) := by
    apply (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    exact (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (centre i j) (A*η i))).norm
  have hv₀ (i : ℕ) (j : Fin N) (x : Coordinates 4) : 0 ≤ v i j x :=
    (indicator_nonneg (s := Q i j) (fun y _ => norm_nonneg (u y))) x
  have hDom (i : ℕ) (x : Coordinates 4) : ‖B i x*u x‖ ≤ 2*((η i)^2)⁻¹*(∑ j, v i j x) := by
    by_cases h : B i x = 0
    · rw [h,zero_mul,norm_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hv₀ i j x)
    · obtain ⟨j,hj⟩ := hCover i x h
      have hLoc : ‖u x‖ ≤ ∑ j, v i j x := by
        have h := Finset.single_le_sum (fun k _ => hv₀ i k x) (Finset.mem_univ j)
        have hEq : v i j x = ‖u x‖ := indicator_of_mem (show x ∈ Q i j from hj) _
        rwa [hEq] at h
      rw [norm_mul]
      exact mul_le_mul (hSize i x) hLoc (norm_nonneg _) (by positivity)
  have hI (i : ℕ) : Integrable (fun x => B i x*u x) :=
    ((integrable_finset_sum _ (fun j _ => hv i j)).const_mul (2*((η i)^2)⁻¹)).mono'
      ((hB i).mul (Lp.memLp u).aestronglyMeasurable) (.of_forall (hDom i))
  refine ⟨hI,?_⟩
  have hNorm (i : ℕ) : (∫ x,‖B i x*u x‖) ≤ (C*b^ω)*(a^ω)^i := by
    refine (integral_mono_ae (hI i).norm ((integrable_finset_sum _ (fun j _ => hv i j)).const_mul
      (2*((η i)^2)⁻¹)) (.of_forall (hDom i))).trans ?_
    rw [integral_const_mul,integral_finset_sum _ (fun j _ => hv i j)]
    have hCell (j : Fin N) : (∫ x,v i j x) ≤ Real.sqrt D*Real.sqrt M*(A*η i)^2*(A*η i)^ω := by
      change (∫ x,(closedBall (centre i j) (A*η i)).indicator (fun y => ‖u y‖) x) ≤ _
      rw [integral_indicator isClosed_closedBall.measurableSet]
      exact rare_integral_norm_closedBall_of_morrey u hM hMor (centre i j) (mul_pos hA (hη i))
    have hSum : (∑ j : Fin N, ∫ x,v i j x) ≤
        ∑ _ : Fin N,Real.sqrt D*Real.sqrt M*(A*η i)^2*(A*η i)^ω :=
      Finset.sum_le_sum (fun j _ => hCell j)
    refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Real.mul_rpow hA.le (hη i).le,show (η i)^ω = b^ω*(a^ω)^i by
      rw [show η i = b*a^i from rfl,Real.mul_rpow hb.le (pow_nonneg ha₀.le _),Real.rpow_pow_comm ha₀.le],
      mul_pow]
    dsimp only [C]
    field_simp [pow_ne_zero 2 (hη i).ne']
    <;> ring
  exact ((summable_geometric_of_lt_one (Real.rpow_nonneg ha₀.le _) (Real.rpow_lt_one ha₀.le ha₁ hω)).mul_left
    (C*b^ω)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hNorm

end FixedMass
