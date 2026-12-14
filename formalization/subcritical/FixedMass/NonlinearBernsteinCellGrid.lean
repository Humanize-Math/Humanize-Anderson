import FixedMass.NonlinearBernsteinLocalApprox
import FixedMass.CoreStripCellAssembly

/-! The grid concentration step for centered actual cells and their
mean-preserving, independent-colour conditional averages. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem measure_centeredKernelGrid_abs_gt_le
    {Ω I C : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q T D a τ e : ℝ}
    (hq : 0 < q) (hT : 0 ≤ T) (hD : 0 < D) (hDT : D ≤ T)
    (ha : 0 < a) (hτ : 0 < τ) (he : 0 ≤ e)
    (colour : I → C) (w : I → ℝ) (hw : ∀ i, 0 < w i) (hWeight : ∀ i, w i ≤ a)
    (F G : I → Ω → ℝ) (hG : ∀ i, Measurable (G i))
    (hInd : ∀ c : C, iIndepFun (fun i : {i // colour i = c} ↦ G i.1) μ)
    (hMean : ∀ i, (∫ p, G i p ∂μ) = ∫ p, F i p/(q^2*w i) ∂μ)
    (hLocal : ∀ i, ∀ᵐ p ∂μ, |F i p/(q^2*w i)-G i p| ≤ e)
    (hInt : ∀ (i : I) (n : ℕ), Integrable (fun p ↦ |G i p|^n) μ)
    (hMom : ∀ (i : I) (n : ℕ), (∫ p, |G i p|^n ∂μ) ≤ (T+D*(n:ℝ))^n) :
    let Z (p : Ω) := ∑ i, centeredKernelStatistic μ (F i) p
    let V := q^4*(∑ i, (w i)^2)
    let E := e*q^2*(∑ i, w i)
    let cabs := 16*Real.exp 5
    let A := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*T*Real.sqrt (V*τ) + 8*cabs*D*(a*q^2)*τ
    μ.real {p | (Fintype.card C : ℝ)*A+E < |Z p|} ≤ 4*(Fintype.card C : ℝ)*Real.exp (-τ) := by
  intro Z V E cabs A
  classical
  let J (c : C) := {i // colour i = c}
  let s (i : I) := q^2*w i
  have hs (i : I) : 0 < s i := mul_pos (sq_pos_of_pos hq) (hw i)
  let f : (Sigma J) ≃ I :=
    { toFun := fun u ↦ u.2.1
      invFun := fun i ↦ ⟨colour i,⟨i,rfl⟩⟩
      left_inv := by rintro ⟨c,i,hi⟩; cases hi; rfl
      right_inv := fun _ ↦ rfl }
  have hVar (c : C) : q^4*(∑ i : J c, (w i.1)^2) ≤ V := by
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    calc
      _ = ∑ i ∈ (Finset.univ : Finset (J c)).image Subtype.val, (w i)^2 := by
        rw [Finset.sum_image Subtype.val_injective.injOn]
      _ ≤ ∑ i : I, (w i)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hApprox : ∀ᵐ p ∂μ,
      |Z p-∑ c : C, ∑ i : J c, q^2*w i.1*(G i.1 p-∫ v, G i.1 v ∂μ)| ≤ E := by
    filter_upwards [ae_all_iff.2 hLocal] with p hp
    let H (i : I) := s i*(G i p-∫ v, G i v ∂μ)
    have hFin : (∑ c : C, ∑ i : J c, H i.1) = ∑ i : I, H i := by
      have h := Equiv.sum_comp f H
      rw [Fintype.sum_sigma] at h
      exact h
    change |Z p-(∑ c : C, ∑ i : J c, H i.1)| ≤ E
    rw [hFin]
    have hZ (i : I) : centeredKernelStatistic μ (F i) p-H i = s i*(F i p/s i-G i p) := by
      unfold H centeredKernelStatistic
      rw [hMean i,integral_div]
      change _ - s i * (_ - (∫ v, F i v ∂μ)/s i) = _
      field_simp [(hs i).ne'] <;> ring
    dsimp only [Z]
    rw [← Finset.sum_sub_distrib]
    simp_rw [hZ]
    calc
      _ ≤ ∑ i, |s i*(F i p/s i-G i p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, s i*e := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_pos (hs i)]
        exact mul_le_mul_of_nonneg_left (hp i) (hs i).le
      _ = E := by
        simp_rw [s,show ∀ x : ℝ, q^2*x*e = (e*q^2)*x by intro x; ring,← Finset.mul_sum]
        rfl
  have hV : 0 ≤ V := mul_nonneg (pow_nonneg hq.le _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simpa only [A,E,cabs] using measure_nonlinearLocalApprox_abs_gt_le Z
    (fun c (i : J c) ↦ G i.1) (fun _ i ↦ hG i.1) hInd hT hD hDT hV ha hq hτ
    (fun _ i ↦ hInt i.1) (fun _ i ↦ hMom i.1) (fun _ i ↦ w i.1)
    (fun _ i ↦ (abs_of_pos (hw i.1)) ▸ hWeight i.1) hVar hApprox

end FixedMass
