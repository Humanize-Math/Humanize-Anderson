import FixedMass.RareMarkedCellTruncation
import FixedMass.RareGaussianEnvelopeMGF

/-! Weighted centered marked cells concentrate after discarding the
bounded part, even with arbitrary dependence across colours. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def rareMarkedCellVariance (M : ℝ) : ℝ≥0 :=
  (16*(M/Real.sqrt (Real.log 2/32))^2*(1+4*Real.exp 1)).toNNReal

theorem rareMarkedCellRemainder_gaussian_scaled_tail {Z : Ω → ℝ} (hZ : Measurable Z)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hMom : ∀ p : ℕ, 0 < p → eLpNorm Z p P ≤ ENNReal.ofReal (a+M*Real.sqrt p))
    (u : ℝ) (hu : 1 ≤ u) : P {ω | (M/Real.sqrt (Real.log 2/32))*u < |rareMarkedCellRemainder a (Z ω)|} ≤
      ENNReal.ofReal (2*Real.exp (-(u^2))) := by
  let c := Real.log 2/32
  have hc : 0 < c := div_pos (Real.log_pos one_lt_two) (by norm_num)
  let M' := M/Real.sqrt c
  have hM' : 0 < M' := div_pos hM (Real.sqrt_pos.mpr hc)
  have h := rareMarkedCellRemainder_gaussian_tail P hZ ha hM hMom (y := M'*u)
    (mul_nonneg hM'.le (zero_le_one.trans hu))
  have hScale : (M'*u/M)^2 = u^2/c := by
    dsimp only [M']
    rw [show (M/Real.sqrt c)*u/M = u/Real.sqrt c by field_simp [hM.ne']; ring]
    rw [div_pow,Real.sq_sqrt hc.le]
  rw [show Real.log 2/32 = c from rfl, hScale,
    show -c*(u^2/c) = -(u^2) by field_simp [hc.ne']; ring] at h
  exact h

theorem hasSubgaussianMGF_centered_rareMarkedCellRemainder {Z : Ω → ℝ} (hZ : Measurable Z)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hMom : ∀ p : ℕ, 0 < p → eLpNorm Z p P ≤ ENNReal.ofReal (a+M*Real.sqrt p)) :
    HasSubgaussianMGF (fun ω => rareMarkedCellRemainder a (Z ω)-
      (∫ x,rareMarkedCellRemainder a (Z x) ∂P)) (rareMarkedCellVariance M) P := by
  let c := Real.log 2/32
  have hc : 0 < c := div_pos (Real.log_pos one_lt_two) (by norm_num)
  let M' := M/Real.sqrt c
  have hM' : 0 < M' := div_pos hM (Real.sqrt_pos.mpr hc)
  have h := hasSubgaussianMGF_centered_of_gaussian_envelope_tail
    ((continuous_rareMarkedCellRemainder a).measurable.comp hZ) hM' (by norm_num)
    (rareMarkedCellRemainder_gaussian_scaled_tail hZ ha hM hMom)
  norm_num [rareMarkedCellVariance,M',c,Function.comp_def] at h ⊢
  exact h

theorem rare_marked_coloured_cell_sum_tail {J : Type*} [Fintype J] {I : J → Type*}
    [∀ j, Fintype (I j)] (Z : ∀ j, I j → Ω → ℝ)
    (hZ : ∀ j i, Measurable (Z j i)) (hInd : ∀ j, iIndepFun (Z j) P)
    {a M : ℝ} (ha : 0 ≤ a) (hM : 0 < M)
    (hMom : ∀ j i (p : ℕ), 0 < p → eLpNorm (Z j i) p P ≤ ENNReal.ofReal (a+M*Real.sqrt p))
    (w : ∀ j, I j → ℝ) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) :
    P.real {ω | 8*a*(∑ j, ∑ i, |w j i|)+(∑ j, b j) <
      |∑ j, ∑ i, w j i*(Z j i ω-(∫ x,Z j i x ∂P))|} ≤
      ∑ j, 2*Real.exp (-((b j)^2)/(2*∑ i, (w j i)^2*(rareMarkedCellVariance M : ℝ))) := by
  let L (j : J) (i : I j) (ω : Ω) := rareFormTruncate (4*a) (Z j i ω)
  let H (j : J) (i : I j) (ω : Ω) := rareMarkedCellRemainder a (Z j i ω)
  let L₀ (j : J) (i : I j) (ω : Ω) := L j i ω-(∫ x,L j i x ∂P)
  let H₀ (j : J) (i : I j) (ω : Ω) := H j i ω-(∫ x,H j i x ∂P)
  have hL (j : J) (i : I j) : Measurable (L j i) := (continuous_rareFormTruncate _).measurable.comp (hZ j i)
  have hP (j : J) (i : I j) (x : Ω) : ‖L j i x‖ ≤ 4*a := by
    rw [Real.norm_eq_abs,show L j i x = rareFormTruncate (4*a) (Z j i x) from rfl,
      abs_rareFormTruncate _ _ (by positivity)]
    exact min_le_right _ _
  have hLI (j : J) (i : I j) : Integrable (L j i) P := by
    apply (integrable_const (μ := P) (4*a)).mono' (hL j i).aestronglyMeasurable
    exact .of_forall (hP j i)
  have hZI (j : J) (i : I j) : Integrable (Z j i) P := by
    apply memLp_one_iff_integrable.mp
    refine ⟨(hZ j i).aestronglyMeasurable,?_⟩
    simpa only [Nat.cast_one] using (hMom j i 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have hHI (j : J) (i : I j) : Integrable (H j i) P := (hZI j i).sub (hLI j i)
  have hLBound (j : J) (i : I j) (ω : Ω) : |L₀ j i ω| ≤ 8*a := by
    have hM : |∫ x,L j i x ∂P| ≤ 4*a := (norm_integral_le_integral_norm _).trans
      ((integral_mono (hLI j i).norm (integrable_const (μ := P) (4*a)) (hP j i)).trans_eq (by simp))
    exact (abs_sub _ _).trans ((add_le_add (hP j i ω) hM).trans_eq (by ring))
  have hEq (j : J) (i : I j) (ω : Ω) : Z j i ω-(∫ x,Z j i x ∂P) = L₀ j i ω+H₀ j i ω := by
    have hZEq : Z j i = fun x => L j i x+H j i x := by
      funext x
      dsimp only [L,H,rareMarkedCellRemainder]
      ring
    have hZInt : (∫ x,Z j i x ∂P) = (∫ x,L j i x ∂P)+(∫ x,H j i x ∂P) := by
      rw [hZEq,integral_add (hLI j i) (hHI j i)]
    rw [hZInt]
    have hValue := congrFun hZEq ω
    dsimp only [L₀,H₀]
    linarith only [hValue]
  have hHead (ω : Ω) : |∑ j, ∑ i, w j i*L₀ j i ω| ≤ 8*a*(∑ j, ∑ i, |w j i|) := by
    calc
      _ ≤ ∑ j, ∑ i, |w j i*L₀ j i ω| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ j, ∑ i, (8*a)*|w j i| := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        rw [abs_mul,mul_comm (8*a)]
        exact mul_le_mul_of_nonneg_left (hLBound j i ω) (abs_nonneg _)
      _ = _ := by simp only [Finset.mul_sum]
  have hSub : {ω | 8*a*(∑ j, ∑ i, |w j i|)+(∑ j, b j) <
      |∑ j, ∑ i, w j i*(Z j i ω-(∫ x,Z j i x ∂P))|} ⊆
      {ω | (∑ j,b j) < |∑ j, ∑ i, w j i*H₀ j i ω|} := by
    intro ω hω
    have hS : (∑ j, ∑ i, w j i*(Z j i ω-(∫ x,Z j i x ∂P))) =
        (∑ j, ∑ i, w j i*L₀ j i ω)+(∑ j, ∑ i, w j i*H₀ j i ω) := by
      simp only [hEq,mul_add,Finset.sum_add_distrib]
    change 8*a*(∑ j, ∑ i, |w j i|)+(∑ j, b j) <
      |∑ j, ∑ i, w j i*(Z j i ω-(∫ x,Z j i x ∂P))| at hω
    rw [hS] at hω
    have h := (abs_add_le (∑ j, ∑ i, w j i*L₀ j i ω) (∑ j, ∑ i, w j i*H₀ j i ω)).trans
      (add_le_add_right (hHead ω) _)
    change (∑ j,b j) < |∑ j, ∑ i, w j i*H₀ j i ω|
    linarith only [hω,h]
  have hHInd (j : J) : iIndepFun (H₀ j) P := (hInd j).comp
    (fun i z => rareMarkedCellRemainder a z-(∫ x,H j i x ∂P))
    (fun i => (continuous_rareMarkedCellRemainder a).measurable.sub_const _)
  have hHG (j : J) (i : I j) : HasSubgaussianMGF (H₀ j i) (rareMarkedCellVariance M) P :=
    hasSubgaussianMGF_centered_rareMarkedCellRemainder (hZ j i) ha hM (hMom j i)
  exact (measureReal_mono hSub).trans
    (colored_independent_cells_tail H₀ hHInd (fun _ _ => rareMarkedCellVariance M) hHG w b hb)

end FixedMass
