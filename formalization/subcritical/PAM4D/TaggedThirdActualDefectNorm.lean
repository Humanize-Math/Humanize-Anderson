import PAM4D.TaggedThirdRawActualBounds
import PAM4D.TaggedThirdAnchorSlice
import PAM4D.TaggedActualThirdDefectDuhamel
import PAM4D.TaggedActualCovarianceComplement
import PAM4D.TaggedThirdSignedPhysicalSource

/-! Weighted estimates of the actual relative third-defect forcing before heat propagation. -/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedThirdActualDefectNormFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

def taggedThirdPhysicalDefect4 (m : Fin 3 → ℂ) (G Q : Fin 3 → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (n : Fin 3 → Fin (M+1)) (v : ℝ) : (Fin 5 → T) → ℂ :=
  let X (t : ℝ) := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A t
  wilsonEndpointRelativeProfile taggedThirdCompleteEndpointOrder4
    (wilsonLogEndpointDensity (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) (fun j => (n j:ℕ))
      (ρ := ρ) (γ := γ) hε hδ A v) - taggedThirdPrincipalPhysical4 (P := P) X M ε δ n v

def taggedThirdPhysicalDefectDriver4 (m : Fin 3 → ℂ) (G Q : Fin 3 → ℂ[X]) (M : ℕ)
    {ε ρ γ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (A : Ω → C(T,ℂ))
    (n : Fin 3 → Fin (M+1)) (v : ℝ) : (Fin 5 → T) → ℂ :=
  let X (t : ℝ) := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A t
  wilsonEndpointRelativeProfile taggedThirdCompleteEndpointOrder4
    (wilsonLogEndpointSource (P := P) (u := 1) (by simp) (by simp) m G Q (fun _ => M) (fun j => (n j:ℕ))
      (ρ := ρ) (γ := γ) hε hδ A v) -
      taggedThirdPrincipalPhysicalTangent4 (P := P) X m G Q M (ρ := ρ) (γ := γ) hε hδ A n v

theorem endpointAnchoredNorm_neg4 {I : Type} [Fintype I] (r : ℝ) (p : ℕ) (f : (I → T) → ℂ) :
    endpointAnchoredNorm r p (-f) = endpointAnchoredNorm r p f := by
  simp only [endpointAnchoredNorm,endpointAnchoredSlice,Pi.neg_apply,enorm_neg]

set_option maxHeartbeats 4500000 in
theorem taggedThirdPhysicalDefectNorm4_of_actual_caps {p : ℕ} (hp : 2 ≤ p) {ρ γ δ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hγ : 0 < γ) (hδ : 0 < δ) (hδh : δ < 1 / 2)
    (hSmall : 2*δ*(Real.exp (2*γ))^2 ≤ 1/2)
    {A₁ A₂ A₃ A₄ : ℝ} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (h₄ : 0 ≤ A₄) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} [Fact (0 < L)] {B : ℝ} (hL : 1 ≤ L)
      (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P) {φ : Coordinates 4 → ℝ}
      (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
      (hφM : Measurable (torusRealMollifier L φ)) (hB : ∀ a, |torusRealMollifier L φ a| ≤ B)
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVersion : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφM hB a))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ a, A ω a = (ξ a ω:ℂ)) (hAM : StronglyMeasurable A)
      (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P)
      (m : Fin 3 → ℂ) (hm : ∀ i, 1 ≤ (m i).re) {Bmass : ℝ} (hmass : ∀ i, ‖m i‖ ≤ Bmass)
      {G Q : Fin 3 → ℂ[X]} (hG : ∀ i, VanishesBelow 1 (G i)) (hQ : ∀ i, VanishesBelow 2 (Q i))
      (M : ℕ) {ε t h : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) (ht₀ : 0 ≤ t) (ht : t < wilsonShortEnd ε ρ) (hh : 0 ≤ h),
      let Y := wilsonLogArityCap (P := P) p (u := 1) (by simp) (by simp) m G Q M
        (ρ := ρ) (γ := γ) hε hδ A
      (∀ s ∈ Icc 0 t, Y 1 s ≤ ENNReal.ofReal (A₁*h) ∧ Y 2 s ≤ ENNReal.ofReal (A₂*h) ∧
        Y 3 s ≤ ENNReal.ofReal (A₃*h^2) ∧ Y 4 s ≤ ENNReal.ofReal (A₄*h^3)) →
      let r := wilsonLogRadius ε
      let F := taggedThirdPhysicalDefect4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      let D := taggedThirdPhysicalDefectDriver4 (P := P) m G Q M (ρ := ρ) (γ := γ) hε hδ A
      let S := wilsonRetainedSlotDegrees (Fin 3) M
      (∑ n ∈ S, aritySpatialScale ε 3 * endpointAnchoredNorm ε p (wilsonRelativeLift (F n 0))) ≤
        ENNReal.ofReal (C*h^2) ∧
      ∀ v ∈ Icc 0 t, (∑ n ∈ S, aritySpatialScale (r v) 3 * endpointAnchoredNorm (r v) p
        (wilsonRelativeLift (D n v))) ≤ ENNReal.ofReal (C*taggedThirdSource h Bmass ε v) := by
  obtain ⟨C₀,hC₀,hRaw⟩ := taggedThirdRawActual4_weighted_bounds (P := P) p hρ hρ₁ hγ hδ hSmall h₁ h₂ h₃
  obtain ⟨C₁,hC₁,hSigned⟩ := taggedThirdSignedEndpointSource4_actual_le (P := P) p hρ hρ₁ hγ hδ hSmall
  obtain ⟨C₂,hC₂,hProj⟩ := taggedActualCovarianceComplement_rate (P := P) hp hρ hρ₁ hγ hδ
    (c := 1) zero_lt_one le_rfl hSmall
  let D₀ := C₁*(A₄+2*A₁*A₃+A₂*C₂*(A₂+A₃+2*A₁*A₂))
  let C := A₃+C₀+D₀
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro L hL₀ B hL W φ hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hm Bmass hmass G Q hG hQ M
    ε t h hε hερ ht₀ ht hh Y hY r F D S
  let e := taggedThirdCompleteEndpointOrder4
  let X (v : ℝ) := wilsonLogSampleVertex (u := 1) (by simp) (by simp) m G Q M (ρ := ρ) (γ := γ) hε hδ A v
  let F₀ := taggedThirdPrincipalPhysical4 (P := P) X M ε δ
  let K (v : ℝ) (i : Fin 3) := taggedMixed22Head4 (L := L) δ (r v) (m i)
  let J (v : ℝ) := taggedThirdSignedEndpointSource4 (P := P) (X v) M δ (r v) (K v)
  let R := taggedThirdPhysicalDefectCorrection4 (P := P) X m G Q M (ρ := ρ) (γ := γ) hε hδ A
  let N (v : ℝ) (f : (Fin 5 → PAMTorus L) → ℂ) :=
    aritySpatialScale (r v) 3 * endpointAnchoredNorm (r v) p (wilsonRelativeLift f)
  have hN (v : ℝ) (f g : (Fin 5 → PAMTorus L) → ℂ) (hf : Measurable f) :
      N v (f+g) ≤ N v f+N v g := by
    unfold N
    rw [← mul_add,show wilsonRelativeLift (f+g) = wilsonRelativeLift f+wilsonRelativeLift g from rfl]
    exact mul_le_mul_left' (endpointAnchoredNorm_add_le (r v) p (wilsonRelativeLift_measurable hf)) _
  have hR₀ : r 0 = ε := by simp [r,wilsonLogRadius]
  have hFull : t < wilsonFullEnd ε ρ γ := ht.trans (by unfold wilsonFullEnd; exact lt_add_of_pos_right _ (by positivity))
  have hZ := hProj hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom (u := 1) (by simp) (by simp)
    m (by simpa only [mul_one] using hm) hG hQ M hε hερ ht₀ hFull hh h₁ h₂ h₃
    (fun s hs => ⟨(hY s hs).1,(hY s hs).2.1,(hY s hs).2.2.1⟩)
  have hRaw' (v : ℝ) (hv : v ∈ Icc 0 t) := hRaw hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hm hmass hG hQ
    M hε (hv.2.trans_lt ht) hh (hY v hv).1 (hY v hv).2.1 (hY v hv).2.2.1
  constructor
  · let U (n : Fin 3 → Fin (M+1)) := wilsonLogEndpointDensity (P := P) (u := 1) (by simp) (by simp) m G Q
      (fun _ => M) (fun j => (n j:ℕ)) (ρ := ρ) (γ := γ) hε hδ A 0
    let f (n : Fin 3 → Fin (M+1)) := wilsonEndpointRelativeProfile e (U n)
    have hUC (n : Fin 3 → Fin (M+1)) : Continuous (U n) :=
      (wilsonLogEndpointDensity_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA
        (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) (fun j => (n j:ℕ)) (ρ := ρ) (γ := γ) hε hδ 0 0).1
    have hFC (n : Fin 3 → Fin (M+1)) : Continuous (f n) := wilsonEndpointRelativeProfile_continuous e (hUC n)
    have hInit : (∑ n ∈ S, N 0 (f n)) ≤ Y 3 0 := by
      refine (Finset.sum_le_sum (g := fun n => aritySpatialScale (r 0) 3 * endpointAnchoredNorm (r 0) p (U n))
        (fun n _ => mul_le_mul_left' (taggedEndpointAnchoredNorm_relativeProfile_le4 e _ p (U n) (hFC n).measurable) _)).trans ?_
      unfold Y wilsonLogArityCap
      exact le_iSup_of_le (id : Fin 3 → Fin 3) le_rfl
    rw [← hR₀]
    change (∑ n ∈ S, N 0 (f n + (-F₀ n 0))) ≤ _
    refine (Finset.sum_le_sum (fun n _ => hN 0 (f n) (-F₀ n 0) (hFC n).measurable)).trans ?_
    rw [Finset.sum_add_distrib]
    have hNeg (n : Fin 3 → Fin (M+1)) : N 0 (-F₀ n 0) = N 0 (F₀ n 0) := by
      unfold N
      rw [show wilsonRelativeLift (-F₀ n 0) = -wilsonRelativeLift (F₀ n 0) from rfl,endpointAnchoredNorm_neg4]
    simp only [hNeg]
    have hI := add_le_add (hInit.trans (hY 0 ⟨le_rfl,ht₀⟩).2.2.1) (hRaw' 0 ⟨le_rfl,ht₀⟩).2.1
    refine hI.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold C; nlinarith only [mul_nonneg hD₀ (sq_nonneg h)])
  · intro v hv
    have hvS := hv.2.trans_lt ht
    have hvF := hv.2.trans_lt hFull
    let f (n : Fin 3 → Fin (M+1)) := wilsonEndpointRelativeProfile e (J v n)
    have hEq (n : Fin 3 → Fin (M+1)) : D n v = f n+R n v := by
      funext z
      exact taggedThirdPhysicalDefectSource4_eq_short hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom m hG hQ M n
        hε hρ hγ hδ hδh hvS z
    have hDir (n : Fin 3 → Fin (M+1)) : Continuous (D n v) := by
      have h := wilsonLogEndpointSource_continuous_stationary_even hL W hφ hcφ hφM hB ξ hξ hVersion A hA hAM hMom
        (u := 1) (by simp) (by simp) m hG hQ (fun _ => M) (fun i => (n i:ℕ)) (fun i => Nat.le_of_lt_succ (n i).isLt)
        hε hγ hδ hvF (0:Fin 3)
      exact (wilsonEndpointRelativeProfile_continuous e h.1).sub
        (taggedThirdPrincipalPhysicalTangent4_continuous X m G Q M (ρ := ρ) (γ := γ) hε hδ A n v)
    have hRC (n : Fin 3 → Fin (M+1)) : Continuous (R n v) := by
      unfold R taggedThirdPhysicalDefectCorrection4
      apply continuous_finset_sum
      intro j _
      let s := taggedHeatClock ε v
      have hs : 0 < s := taggedHeatClock_pos hε v
      let μ := taggedFreeThirdRaw4 (L := L) s j.1 j.2.1
      let ν := taggedFreeThirdRawDerivative4 (L := L) s j.1 j.2.1
      letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure s j.1 j.2.1
      letI : IsFiniteMeasure ν := taggedFreeThirdRawDerivative4_isFiniteMeasure hs j.1 j.2.1
      exact (continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hδ hs) ν)).sub
        (continuous_const.mul (compactRelativeMeasureSmoothing4_continuous_constant (mul_pos hδ hs) μ))
    have hFC (n : Fin 3 → Fin (M+1)) : Continuous (f n) := by
      rw [show f n = D n v-R n v from by rw [hEq,add_sub_cancel_right]]
      exact (hDir n).sub (hRC n)
    have hJ := hSigned hL W hφ hcφ hφM hB ξ hξ hVersion A hA m hm hG hQ M hε hvS
    have hJ' := taggedThirdSignedEndpointSource4_coupling_bound hC₁ h₁ h₂ h₃ h₄ hC₂ hh (hY v hv).1
      (hY v hv).2.1 (hY v hv).2.2.1 (hY v hv).2.2.2 (hZ v hv) hJ
    have hS : (∑ n ∈ S, N v (f n)) ≤ ENNReal.ofReal (D₀*h^2*(h+Real.exp (-2*v))) :=
      (Finset.sum_le_sum (g := fun n => aritySpatialScale (r v) 3 * endpointAnchoredNorm (r v) p (J v n))
        (fun n _ => mul_le_mul_left' (taggedEndpointAnchoredNorm_relativeProfile_le4 e _ p (J v n) (hFC n).measurable) _)).trans hJ'
    simp only [hEq]
    refine (Finset.sum_le_sum (fun n _ => hN v (f n) (R n v) (hFC n).measurable)).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add hS (hRaw' v hv).2.2).trans ?_
    have hBmass : 0 ≤ Bmass := (norm_nonneg _).trans (hmass 0)
    have hBv : 0 ≤ min 2 (Bmass*(r v)^2) := by positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hClock : (r v)^2 = ε^2*Real.exp (2*v) := by
      unfold r wilsonLogRadius
      rw [mul_pow,← Real.exp_nat_mul]
      rfl
    unfold taggedThirdSource
    rw [← hClock]
    unfold C
    nlinarith only [mul_nonneg (show 0 ≤ C₀*h^2 by positivity) (Real.exp_nonneg (-2*v)),
      mul_nonneg (show 0 ≤ D₀*h^2 by positivity) hBv,
      mul_nonneg (show 0 ≤ A₃*h^2 by positivity) (show 0 ≤ h+Real.exp (-2*v)+min 2 (Bmass*(r v)^2) by positivity)]

end PAM4D
