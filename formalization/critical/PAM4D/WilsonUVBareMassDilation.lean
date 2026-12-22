import PAM4D.WilsonUVEntryDilation
import PAM4D.UVStochasticBareMassTest
import PAM4D.WilsonAnchoredMeanLimit

/-!
# Exact rescaling of the physical one-point entry mass
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L/ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)

set_option maxHeartbeats 850000 in
theorem uvArityRetainedWhiteEntry4_eq_one_relative {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {δ : ℝ} (hδ : 0 < δ) (G Q : ℂ[X]) (M n : ℕ) (A : Ω → C(T,ℂ)) (z : Fin 1 → T) :
    uvArityRetainedWhiteEntry4 (P := P) hu huRe m hδ uvBareEntryRoot uvBareEntryOrder G Q M n A z =
      wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (uvArityWhiteEndpointCumulant (P := P) hu huRe
        (fun _ : Fin 1 ↦ m) hδ (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ n) A) z := by
  let a : Fin 1 → Fin (n+1) := fun _ ↦ ⟨n,Nat.lt_succ_self n⟩
  have ha : a ∈ uvDegreeAllocations (Fin 1) n := by simp [uvDegreeAllocations, a, Fin.sum_univ_one]
  unfold uvArityRetainedWhiteEntry4
  rw [Finset.sum_eq_single_of_mem a ha]
  · unfold wilsonEndpointRelativeProfile uvArityWhiteEndpointCumulant
    apply congrArg (uvOrderedCumulant P)
    funext j ω
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp only [uvArityEndpointAt, uvBareEntryRoot, uvBareEntryOrder, wilsonMeanEndpointOrder]
    rfl
  · intro r hr hrne
    exfalso
    apply hrne
    funext k
    rw [Subsingleton.elim k 0]
    apply Fin.ext
    simpa only [uvDegreeAllocations, mem_filter, mem_univ, true_and, Fin.sum_univ_one] using hr

set_option maxHeartbeats 850000 in
theorem wilsonUVEntryMeanMass_eq_unit [IsProbabilityMeasure P] (hε : 0 < ε) {ρ γ δ : ℝ}
    (hερ : ε ≤ ρ) (hδ : 0 < δ) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) (G Q : ℂ[X]) (M n : ℕ) (A : Ω → C(T,ℂ))
    (hF : Continuous (wilsonLogEndpointDensity (P := P) hu huRe (fun _ : Fin 1 ↦ m) (fun _ ↦ G) (fun _ ↦ Q)
      (fun _ ↦ M) (fun _ ↦ n) (ρ := ρ) (γ := γ) hε hδ A 0)) :
    let F := wilsonLogEndpointDensity (P := P) hu huRe (fun _ : Fin 1 ↦ m) (fun _ ↦ G) (fun _ ↦ Q)
      (fun _ ↦ M) (fun _ ↦ n) (ρ := ρ) (γ := γ) hε hδ A 0
    ε ^ 2 • (∫ z, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder F z) =
      ∫ z : Fin 1 → U, uvArityRetainedWhiteEntry4 (P := P) hu huRe ((ε:ℂ)^2*m) hδ uvBareEntryRoot uvBareEntryOrder
        G (uvDilationBare ε Q) M n (fun ω ↦ uvDilationSample (A ω)) z := by
  intro F
  let e := torusUVDilation L ε
  let f := wilsonEndpointRelativeProfile wilsonMeanEndpointOrder F
  let f' (z : Fin 1 → U) := uvArityRetainedWhiteEntry4 (P := P) hu huRe ((ε:ℂ)^2*m) hδ uvBareEntryRoot uvBareEntryOrder
    G (uvDilationBare ε Q) M n (fun ω ↦ uvDilationSample (A ω)) z
  have hf : Continuous f := wilsonEndpointRelativeProfile_continuous wilsonMeanEndpointOrder hF
  have hScale (z : Fin 1 → U) : f (e ∘ z) = (ε:ℂ)⁻¹^6 * f' z := by
    have hCons : (Fin.cons (α := fun _ : Fin 2 ↦ T) 0 (e ∘ z)) =
        e ∘ Fin.cons (α := fun _ : Fin 2 ↦ U) 0 z := by
      funext i
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · exact (torusUVDilation_zero (L := L) (ε := ε)).symm
      · rfl
    change F (Fin.cons 0 (e ∘ z) ∘ wilsonMeanEndpointOrder.symm) = _
    rw [hCons]
    have h := wilsonLogEndpointDensity_uvDilation (P := P) hε hερ hδ hu huRe
      (fun _ : Fin 1 ↦ m) (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ n) A
      (Fin.cons 0 z ∘ wilsonMeanEndpointOrder.symm) (ρ := ρ) (γ := γ)
    change F (e ∘ Fin.cons 0 z ∘ wilsonMeanEndpointOrder.symm) = _ at h
    simp only [Nat.mul_one] at h
    dsimp only [f']
    rw [uvArityRetainedWhiteEntry4_eq_one_relative]
    exact h
  have hMP := torusUVDilation_array_measurePreserving (L := L) hε (Fin 1)
  have hInt := integral_map (μ := ENNReal.ofReal (ε^4) ^ Fintype.card (Fin 1) • (volume : Measure (Fin 1 → U)))
    hMP.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [hMP.map_eq] at hInt
  change (∫ z, f z) = ∫ z : Fin 1 → U, f (e ∘ z) ∂(ENNReal.ofReal (ε^4) ^ Fintype.card (Fin 1) • volume) at hInt
  change ε ^ 2 • (∫ z, f z) = ∫ z, f' z
  rw [hInt, Fintype.card_fin, pow_one, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hScale, integral_const_mul, Complex.real_smul, Complex.ofReal_pow]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2+4=6 by decide, ← mul_pow, mul_inv_cancel₀ hεC, one_pow, one_mul]

end PAM4D
