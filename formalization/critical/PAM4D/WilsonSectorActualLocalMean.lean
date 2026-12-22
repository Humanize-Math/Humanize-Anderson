import PAM4D.WilsonLocalMeanDecomposition
import PAM4D.WilsonSectorActualBackwardMean
import PAM4D.WilsonSectorLogProjectedCap

/-! The retained local mean over the physical mass labels. -/

open Finset Function MeasureTheory Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

def wilsonSectorLogLocalMeanCap (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re) (G Q : V → ℂ[X]) (M : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a₀ : ℝ)
    (A : Ω → C(T, ℂ)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ i : V, ∑ n ∈ Finset.univ.filter (fun n : Fin (M+1) ↦ 0 < (n : ℕ)),
    ENNReal.ofReal ‖wilsonLogRadius ε t ^ 2 • ∫ z : Fin 1 → T,
      wilsonEndpointRelativeProfile wilsonMeanEndpointOrder
        (wilsonSectorLogEndpointDensity (P := P) (fun _ : Fin 1 ↦ u i) (fun _ ↦ m i) (fun _ ↦ hu i)
          (fun _ ↦ huRe i) (fun _ ↦ hm i) hε hδ ρ γ a₀
          (fun _ ↦ G i) (fun _ ↦ Q i) (fun _ ↦ M) (fun _ ↦ (n : ℕ)) A t) z‖

private theorem wilsonSectorLogEndpointDensity_allZeroDegree {I : Type} [Fintype I] [Nonempty I]
    (u m : I → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {G Q : I → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
    (M : I → ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a₀ : ℝ) (A : Ω → C(T, ℂ)) (t : ℝ) :
    wilsonSectorLogEndpointDensity (P := P) u m hu huRe hm hε hδ ρ γ a₀ G Q M (fun _ ↦ 0) A t = 0 := by
  funext z
  have hCoeff (i : I) (ω : Ω) :
      (finiteVertex (M i + 1) (uvBoundedPotential (A ω) (G i) (Q i))
        (C (wilsonSectorClosedGreen (L := L) (hu i) (huRe i) (hm i) ε ρ γ a₀ t))).coeff 0 = 0 := by
    rw [finiteVertex_eq_sum, finset_sum_coeff]
    exact sum_eq_zero fun j _ ↦ vertexTerm_vanishesBelow
      (uvBoundedPotential_vanishesBelow (A ω) (hG i) (hQ i)) j 0 (Nat.zero_lt_succ j)
  unfold wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen
  simp only [hCoeff, ContinuousLinearMap.zero_apply, map_zero, ContinuousMap.zero_apply]
  have hProd : (∏ _ : I, (0 : ℂ)) = 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact Finset.prod_eq_zero (Finset.mem_univ i) rfl
  simpa only [zero_mul, hProd, Pi.zero_apply] using
    (uvOrderedCumulant_mul_slots (P := P) (fun _ : I ↦ (0 : ℂ)) (fun _ (_ : Ω) ↦ (1 : ℂ)))

set_option maxHeartbeats 1300000 in
/-- The literal full one-point cumulant is its complementary profile
plus its actual local scalar mean, summed over retained degrees. -/
theorem wilsonSectorActualMean_decompose (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
      {G Q : V → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε ρ γ a₀ t : ℝ} (hε : 0 < ε) (ht : t < wilsonSectorFullEnd ε ρ γ a₀),
      wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a₀ G Q M A 1 t ≤
      wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm G Q M hε hδ ρ γ a₀ A (k := 1) (by decide) t +
        ENNReal.ofReal C * wilsonSectorLogLocalMeanCap (P := P) u m hu huRe hm G Q M hε hδ ρ γ a₀ A t := by
  obtain ⟨C,hC,hDecomp⟩ := wilsonEndpointMeanNorm_decompose p hδ
  refine ⟨C,hC,?_⟩
  intro V _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA u m hu huRe hm G Q hG hQ M ε ρ γ a₀ t hε ht
  let e := wilsonCanonicalEndpointOrder 1 (by decide)
  let r := wilsonLogRadius ε t
  let S := wilsonRetainedSlotDegrees (Fin 1) M
  let Y := wilsonSectorLogProjectedCap (P := P) p u m hu huRe hm G Q M hε hδ ρ γ a₀ A (k := 1) (by decide) t
  let a := wilsonSectorLogLocalMeanCap (P := P) u m hu huRe hm G Q M hε hδ ρ γ a₀ A t
  change (⨆ d : Fin 1 → V, ∑ n ∈ S, wilsonSlotEndpointNorm (P := P) r p
    (wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a₀ G Q M A t) d (fun i ↦ (n i : ℕ))) ≤
      Y + ENNReal.ofReal C * a
  refine iSup_le fun d ↦ ?_
  let F (n : Fin 1 → Fin (M+1)) := wilsonSectorLogEndpointDensity (P := P) (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
    (fun i ↦ huRe (d i)) (fun i ↦ hm (d i)) hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun j ↦ (n j : ℕ)) A t
  let b (n : Fin 1 → Fin (M+1)) := ENNReal.ofReal ‖r ^ 2 • ∫ z, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (F n) z‖
  let N (n : Fin 1 → Fin (M+1)) := aritySpatialScale r 1 *
    wilsonProjectedEndpointNorm e r p (δ * r ^ 2) (F n)
  have hDegree (n : Fin 1 → Fin (M+1)) : aritySpatialScale r 1 * endpointAnchoredNorm r p (F n) ≤
      N n + ENNReal.ofReal C * b n := by
    let b := δ*r^2
    have hb : 0 < b := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
    let s := wilsonSectorHeatTime ε ρ γ a₀ t
    have hEq : F n = wilsonSectorCutoffWhiteEndpointCumulant (P := P) (u ∘ d) (m ∘ d)
        (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (G ∘ d) (Q ∘ d) (fun _ ↦ M) (fun i ↦ (n i:ℕ)) A := by
      funext z
      rw [← wilsonSectorStochasticEndpointPath_eq_white]
      unfold F wilsonSectorLogEndpointDensity wilsonEndpointCumulantOnGreen wilsonSectorStochasticEndpointPath
        wilsonSectorSampleEndpointPath wilsonSmoothedVertexEndpoint uvAngledTestedVertexPath
      simp only [wilsonSectorClosedGreen,if_pos ht,b,r,s]
    have hCont := wilsonSectorCutoffWhiteEndpointCumulant_continuous hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (fun i ↦ hG (d i)) (fun i ↦ hQ (d i))
      (fun _ ↦ M) (fun i ↦ (n i:ℕ)) 0
    have hStat := wilsonSectorCutoffWhiteEndpointCumulant_stationary hL W hφ hcφ hφM hB ξ hξ hVersion A hA
      (u ∘ d) (m ∘ d) (fun i ↦ hu (d i)) (fun i ↦ huRe (d i)) hb s (fun i ↦ hG (d i)) (fun i ↦ hQ (d i))
      (fun _ ↦ M) (fun i ↦ (n i:ℕ)) 0
    exact hDecomp (wilsonLogRadius_pos hε t) e wilsonMeanEndpointOrder (F n) (hEq.symm ▸ hCont) (hEq.symm ▸ hStat)
  have hN : ∑ n ∈ S, N n ≤ Y := le_iSup_of_le d le_rfl
  have hb₀ (n : Fin 1 → Fin (M+1)) (hn : (n 0 : ℕ) = 0) : b n = 0 := by
    have hn' : (fun i : Fin 1 ↦ (n i : ℕ)) = fun _ ↦ 0 := funext fun i ↦ by rwa [Subsingleton.elim i 0]
    unfold b F
    have hZero := wilsonSectorLogEndpointDensity_allZeroDegree (P := P) (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
      (fun i ↦ huRe (d i)) (fun i ↦ hm (d i)) (G := G ∘ d) (Q := Q ∘ d)
      (fun i ↦ hG (d i)) (fun i ↦ hQ (d i)) (fun _ ↦ M) hε hδ ρ γ a₀ A t
    rw [hn', hZero]
    simp [wilsonEndpointRelativeProfile]
  have hS : S = Finset.univ := by
    refine eq_univ_of_forall (fun n ↦ ?_)
    simp only [S, wilsonRetainedSlotDegrees, mem_filter, Finset.mem_univ, true_and, wilsonSlotTotalDegree, Fin.sum_univ_one]
    exact Nat.lt_succ_iff.mp (n 0).isLt
  have hB : ∑ n ∈ S, b n ≤ a := by
    let M₀ := Finset.univ.filter (fun n : Fin 1 → Fin (M+1) ↦ 0 < (n 0 : ℕ))
    have hFilter : (∑ n ∈ M₀, b n) = ∑ n : Fin 1 → Fin (M+1), b n := by
      apply sum_subset (subset_univ M₀)
      intro n _ hn
      exact hb₀ n (by
        apply Nat.eq_zero_of_not_pos
        exact fun h ↦ hn (mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rw [hS, ← hFilter]
    let f : (Fin 1 → Fin (M+1)) ≃ Fin (M+1) := Equiv.funUnique _ _
    have hReindex : (∑ n ∈ univ.filter (fun n : Fin 1 → Fin (M+1) ↦ 0 < (n 0 : ℕ)), b n) =
        ∑ n ∈ univ.filter (fun n : Fin (M+1) ↦ 0 < (n : ℕ)), b (f.symm n) := by
      apply sum_bij' (fun n _ ↦ f n) (fun n _ ↦ f.symm n)
      · intro n hn; exact mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp hn).2⟩
      · intro n hn; exact mem_filter.mpr ⟨Finset.mem_univ _, (mem_filter.mp hn).2⟩
      · intro n _; exact f.symm_apply_apply n
      · intro n _; exact f.apply_symm_apply n
      · intro n _; rw [f.symm_apply_apply]
    rw [hReindex]
    have hd : d = fun _ ↦ d 0 := funext fun i ↦ congrArg d (Subsingleton.elim i 0)
    apply le_iSup_of_le (d 0)
    apply le_of_eq (sum_congr rfl ?_)
    intro n _
    simp only [b, F, Function.comp_def]
    have hn' : (fun j : Fin 1 ↦ (f.symm n j : ℕ)) = fun _ ↦ (n : ℕ) := rfl
    rw [hn']
    conv_lhs => rw [hd]
  simp only [wilsonSlotEndpointNorm, Fintype.card_fin]
  have hSum := sum_le_sum (s := S) (fun n _ ↦ hDegree n)
  rw [sum_add_distrib, ← mul_sum S b (ENNReal.ofReal C)] at hSum
  exact hSum.trans (add_le_add hN (mul_le_mul_left' hB _))

set_option maxHeartbeats 1300000 in
/-- The backward mean bound applies simultaneously to all physical
mass labels, with their own microscopic terminal normalization. -/
theorem wilsonSectorActualLabelledBackwardMean (p : ℕ) {ρ γ δ c a₀ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (ha₀ : 0 < a₀) (hSmall : 2 * δ * (Real.exp (2 * γ/a₀)) ^ 2 ≤ c / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω : ℂ))
      (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ d) P)
      (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huSector : ∀ i, c ≤ (u i).re) (hm : ∀ i, a₀ ≤ (m i*u i).re)
      (M : ℕ) (g : ℝ) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ)
      {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂),
      let t₁ := wilsonSectorFullEnd ε ρ γ a₀
      let K₀ (i : V) := angledConvolutionResolvent4 L (hu i) (hc.trans_le (huSector i)) (m i) (ha₀.trans_le (hm i))
      let Q (i : V) := stochasticNormalizedBarePolynomial A hAM hMom (0 : PAMTorus L) M (K₀ i) g
      let G : V → ℂ[X] := fun _ ↦ monomial 1 (g : ℂ)
      let Y := wilsonSectorLogArityCap (P := P) p u m hu (fun i ↦ hc.trans_le (huSector i))
        (fun i ↦ ha₀.trans_le (hm i)) hε hδ ρ γ a₀ G Q M A
      (∀ i, VanishesBelow 2 (Q i)) →
      (∀ v ∈ Ioo 0 t₁, Y 1 v ≤ ENNReal.ofReal A₁ ∧ Y 2 v ≤ ENNReal.ofReal A₂) →
      ∀ t ∈ Ico 0 t₁,
        wilsonSectorLogLocalMeanCap (P := P) u m hu (fun i ↦ hc.trans_le (huSector i))
          (fun i ↦ ha₀.trans_le (hm i)) G Q M hε hδ ρ γ a₀ A t ≤
          ENNReal.ofReal (C * (A₂ + A₁ ^ 2) / 2) := by
  obtain ⟨C,hC,hBack⟩ := wilsonSectorActualBackwardMean (P := P) p hρ hρ₁ hγ hδ hc hc₁ ha₀ hSmall
  refine ⟨C,hC,?_⟩
  intro V _ _ L _ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom u m hu huSector hm M g ε hε hερ
    A₁ A₂ hA₁ hA₂ t₁ K₀ Q G Y hQ hBoot t ht
  unfold wilsonSectorLogLocalMeanCap
  apply iSup_le
  intro i
  let d (_ : Fin 1) := i
  have hCap (k : ℕ) (v : ℝ) :
      wilsonSectorLogArityCap (P := P) p (u ∘ d) (m ∘ d) (fun j ↦ hu (d j))
        (fun j ↦ hc.trans_le (huSector (d j))) (fun j ↦ ha₀.trans_le (hm (d j)))
        hε hδ ρ γ a₀ (G ∘ d) (Q ∘ d) M A k v ≤ Y k v := by
    unfold Y wilsonSectorLogArityCap wilsonFiniteArityNorm
    exact iSup_le fun f ↦ le_iSup_of_le (d ∘ f) le_rfl
  have h := hBack hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom (hu i) (huSector i) (m i) (hm i)
    M g hε hερ hA₁ hA₂ (hQ i) (fun v hv ↦ ⟨(hCap 1 v).trans (hBoot v hv).1, (hCap 2 v).trans (hBoot v hv).2⟩) t ht
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

end PAM4D
