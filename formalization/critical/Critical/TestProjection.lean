import Critical.Cylinder
import Critical.HeatExterior
import Critical.Column
import Critical.RealPart

/-! Quantitative projection at the two ends of a path. Factoring
through H⁻⁵ gives an exponential tail with rate 22 in the strip length. -/
noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

def testModes (N : ℝ) : Finset Mode :=
  (Column.modes (2*N)) ×ˢ (Column.modes (2*N))

namespace testModes
variable (N : ℝ)
open Cylindrical

theorem card (hN : 1 ≤ N) : ((testModes N).card : ℝ) ≤ Real.exp (16*N) := by
  rw [testModes,Finset.card_product,Nat.cast_mul]
  have h := Column.card (s := 2*N) (by linarith)
  refine (mul_self_le_mul_self (by positivity) h).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem neg (k : Mode) : -k ∈ testModes N ↔ k ∈ testModes N := by
  simp only [testModes,Finset.mem_product,Column.mem_modes,Prod.fst_neg,Prod.snd_neg,
    frequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq]

theorem commute (x : Fourier) :
    project (testModes N) (realPart x) = realPart (project (testModes N) x) := by
  ext k
  rw [project_apply,realPart_apply,realPart_apply,project_apply,project_apply]
  by_cases hk : k ∈ testModes N <;> simp [neg N k,hk]

theorem decay {k : Mode} (hk : k ∉ testModes N) :
    factor 11 k ≤ Real.exp (-22*N) := by
  have he : Real.exp (2*(2*N)) ≤ energy k := by
    have hu : 0 ≤ frequency k.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv : 0 ≤ frequency k.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra! h
    unfold energy at h
    exact hk (Finset.mem_product.mpr ⟨Column.mem_modes.mpr (by linarith),
      Column.mem_modes.mpr (by linarith)⟩)
  rw [factor,Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,?_⟩
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) he (by norm_num : -(11:ℝ) ≤ 0)).trans_eq ?_
  rw [← Real.exp_mul,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

def constant : ℝ := torusOperatorKernelH5_norm_le.choose

theorem tail (R : Op) : dist (realPart (kernel16 R))
    (project (testModes N) (realPart (kernel16 R))) ≤
      Real.exp (-22*N) * (constant*‖R‖) := by
  rw [commute]
  refine (realPart_lipschitz.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  let X := torusOperatorKernelH5 (L := 1) le_rfl R
  have hn : ‖X‖ ≤ constant * ‖R‖ := by
    simpa [X,constant] using torusOperatorKernelH5_norm_le.choose_spec.2 1 le_rfl R
  refine le_trans (b := ‖Real.exp (-22*N) • X‖) ?_ ?_
  · have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
    apply lp.norm_le_of_tsum_le hp (norm_nonneg _)
    rw [lp.norm_rpow_eq_tsum hp]
    refine ((lp.memℓp _).summable hp).tsum_le_tsum ?_ ((lp.memℓp _).summable hp)
    intro k
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    rw [lp.coeFn_sub,Pi.sub_apply,project_apply,lp.coeFn_smul,Pi.smul_apply,norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hk : k ∈ testModes N
    · rw [if_pos hk,sub_self,norm_zero]
      positivity
    · rw [if_neg hk,sub_zero,kernel16,lower_apply,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (factor_pos _ _).le]
      exact mul_le_mul_of_nonneg_right (decay N hk) (norm_nonneg _)
  · rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

/-- The factor 2 accounts for using both real coordinates of a complex
Fourier coefficient. No choice of a real symmetric basis is needed. -/
theorem projection (hN : 1 ≤ N) :
    ∃ (E : Submodule ℝ Fourier) (_ : FiniteDimensional ℝ E) (P : Fourier →L[ℝ] E),
      (Module.finrank ℝ E : ℝ) ≤ 2*Real.exp (16*N) ∧
      (∀ x y, dist (P x) (P y) ≤ dist x y) ∧
      (∀ x, (P x : Fourier) = project (testModes N) x) := by
  let S := testModes N
  let E : Submodule ℝ Fourier := LinearMap.range (project S).toLinearMap
  let L : E →ₗ[ℝ] (S → ℂ) :=
    { toFun := fun x k => (x:Fourier) k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ h
    apply Subtype.ext
    apply project_eq
    intro k hk
    have he : project S x k = project S y k := congrFun h ⟨k,hk⟩
    rwa [project_apply,project_apply,if_pos hk,if_pos hk] at he
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_injective L hi
  refine ⟨E,inferInstance,(project S).codRestrict E (fun x => ⟨x,rfl⟩),?_,
    project_dist S,fun _ => rfl⟩
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi_fintype,Complex.finrank_real_complex,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_coe] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  exact mul_le_mul_of_nonneg_left (card N hN) (by norm_num)

end testModes
end Critical.RealAxis
