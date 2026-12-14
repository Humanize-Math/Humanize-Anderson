import FixedMass.PhysicalCoupledActivationTree

/-! A fixed finite decision history has a bounded Lipschitz probability
along the real Gaussian coordinate. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalLikelihoodRegularity_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def ProbabilityLipschitz (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧ ∃ K : ℝ≥0, LipschitzWith K f

private theorem ProbabilityLipschitz.complement {f : ℝ → ℝ} (hf : ProbabilityLipschitz f) :
    ProbabilityLipschitz (fun t ↦ 1-f t) := by
  obtain ⟨h, K, hK⟩ := hf
  refine ⟨fun t ↦ ⟨sub_nonneg.mpr (h t).2,sub_le_self _ (h t).1⟩,K,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,show 1-f x-(1-f y) = -(f x-f y) by ring,norm_neg]
  simpa only [dist_eq_norm] using hK.dist_le_mul x y

private theorem ProbabilityLipschitz.mul {f g : ℝ → ℝ}
    (hf : ProbabilityLipschitz f) (hg : ProbabilityLipschitz g) :
    ProbabilityLipschitz (fun t ↦ f t*g t) := by
  obtain ⟨hF,K,hK⟩ := hf
  obtain ⟨hG,M,hM⟩ := hg
  refine ⟨fun t ↦ ⟨mul_nonneg (hF t).1 (hG t).1,
    (mul_le_of_le_one_right (hF t).1 (hG t).2).trans (hF t).2⟩,K+M,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,show f x*g x-f y*g y = (f x-f y)*g x+f y*(g x-g y) by ring]
  have h₁ := hK.dist_le_mul x y
  have h₂ := hM.dist_le_mul x y
  rw [dist_eq_norm] at h₁ h₂
  have hFx : ‖f y‖ ≤ 1 := by rw [Real.norm_of_nonneg (hF y).1]; exact (hF y).2
  have hGx : ‖g x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hG x).1]; exact (hG x).2
  calc
    _ ≤ ‖f x-f y‖*‖g x‖+‖f y‖*‖g x-g y‖ := by
      simpa only [norm_mul] using norm_add_le ((f x-f y)*g x) (f y*(g x-g y))
    _ ≤ ((K : ℝ)*dist x y)*1+1*((M : ℝ)*dist x y) :=
      add_le_add (mul_le_mul h₁ hGx (norm_nonneg _) (by positivity))
        (mul_le_mul hFx h₂ (norm_nonneg _) (by norm_num))
    _ = _ := by push_cast; ring

private theorem ProbabilityLipschitz.finset_prod {I : Type*} (s : Finset I) (f : I → ℝ → ℝ)
    (h : ∀ i ∈ s, ProbabilityLipschitz (f i)) : ProbabilityLipschitz (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ by simp,0,LipschitzWith.of_dist_le_mul fun x y ↦ by simp⟩
  | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).mul
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem exists_lipschitzWith_activationProfile :
    ∃ B : ℝ≥0, LipschitzWith B activationProfile := by
  let B : ℝ≥0 := ⟨8+32*Real.exp 2,by positivity⟩
  refine ⟨B,lipschitzWith_of_nnnorm_deriv_le
    ((activationProfile_contDiff (n := 1)).differentiable (by norm_num)) ?_⟩
  intro t
  change ‖deriv activationProfile t‖ ≤ (B : ℝ)
  rw [Real.norm_eq_abs]
  have h := activationScore_bound (A := 1) (L := 1) (by norm_num) (by norm_num) (by norm_num) t
  have hP : activationProfile t*(1-activationProfile t) ≤ 1 :=
    (mul_le_of_le_one_right (activationProfile_nonneg _) (sub_le_self _ (activationProfile_nonneg _))).trans
      (activationProfile_le_one _)
  have hExp := Real.exp_le_one_iff.mpr (by norm_num : -(1*(1 : ℝ)) ≤ 0)
  have hA := add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 8*(1*1)^2))
    (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ 32*Real.exp 2))
  exact h.trans (by simpa [B] using hA)

private theorem probabilityLipschitz_physicalActivation (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) (K : ℝ≥0)
    (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (x : UnitTorus) :
    ProbabilityLipschitz (fun t ↦ activationProbability q.delta (screeningEnergy m hm q U t x)) := by
  obtain ⟨B,hB⟩ := exists_lipschitzWith_activationProfile
  refine ⟨fun t ↦ ⟨activationProfile_nonneg _,activationProfile_le_one _⟩,
    B*physicalActivationScoreConstant q K,?_⟩
  exact hB.comp (lipschitzWith_physicalActivationScoreRayleigh m hm q U hδ hU x)

theorem exists_lipschitzWith_physicalActivation (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) (K : ℝ≥0)
    (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (x : UnitTorus) :
    ∃ B : ℝ≥0, LipschitzWith B
      (fun t ↦ activationProbability q.delta (screeningEnergy m hm q U t x)) :=
  (probabilityLipschitz_physicalActivation m hm q U K hδ hU x).2

private theorem ScreeningLocationStage.activationWeight_probabilityLipschitz
    (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (hδ : 0 < s.radius.delta) (hU : LipschitzWith K U.operator) (b : Fin s.count → Bool) :
    ProbabilityLipschitz (fun t ↦ s.activationWeight m hm U t b) := by
  unfold ScreeningLocationStage.activationWeight
  apply ProbabilityLipschitz.finset_prod
  intro i _
  have h := probabilityLipschitz_physicalActivation m hm s.radius U K hδ hU (s.centre i)
  cases hi : b i
  · simpa only [hi,Bool.false_eq_true,if_false] using h.complement
  · simpa only [hi,if_true] using h

namespace PhysicalCoupledLocationStage

private theorem historyWeight_probabilityLipschitz (m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (hU : LipschitzWith K U.operator) (hV : LipschitzWith K V.operator)
    (hδ : ∀ s ∈ ss, 0 < s.radius.delta) (b : History ss) :
    ProbabilityLipschitz (fun t ↦ historyWeight m hm t t ss U V b) := by
  induction ss generalizing U V with
  | nil => exact ⟨fun _ ↦ ⟨zero_le_one,le_rfl⟩,0,
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp only [historyWeight,dist_self,NNReal.coe_zero,zero_mul,le_refl]⟩
  | cons s ss ih =>
      let bₗ : Fin s.left.count → Bool := Fin.addCases b.1.1.1 b.1.2
      let bᵣ : Fin s.right.count → Bool := Fin.addCases b.1.1.2 b.1.2
      let U' := U.advanceFixedPattern m hm s.left bₗ
      let V' := V.advanceFixedPattern m hm s.right bᵣ
      have hU' := U.advanceFixedPattern_operator_lipschitzWith m hm s.left bₗ (K := K) hU
      have hV' := V.advanceFixedPattern_operator_lipschitzWith m hm s.right bᵣ (K := K) hV
      have hHead := ((s.leftPrivate.activationWeight_probabilityLipschitz m hm U K (hδ s (by simp)) hU b.1.1.1).mul
        (s.rightPrivate.activationWeight_probabilityLipschitz m hm V K (hδ s (by simp)) hV b.1.1.2)).mul
        (s.common.activationWeight_probabilityLipschitz m hm U K (hδ s (by simp)) hU b.1.2)
      exact hHead.mul (ih U' V' hU' hV' (fun s' hs ↦ hδ s' (List.mem_cons_of_mem _ hs)) b.2)

theorem exists_lipschitzWith_historyWeight_mul_activation (m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (ss : List PhysicalCoupledLocationStage) (U V P : ScreeningPotentialSection ℝ)
    (hU : LipschitzWith K U.operator) (hV : LipschitzWith K V.operator)
    (hP : LipschitzWith K P.operator) (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (q : ScreeningRadius) (hqδ : 0 < q.delta) (x : UnitTorus) (b : History ss) :
    ∃ B : ℝ≥0, LipschitzWith B (fun t ↦ historyWeight m hm t t ss U V b *
      activationProbability q.delta (screeningEnergy m hm q P t x)) :=
  ((historyWeight_probabilityLipschitz m hm K ss U V hU hV hδ b).mul
    (probabilityLipschitz_physicalActivation m hm q P K hqδ hP x)).2

end PhysicalCoupledLocationStage
end FixedMass
