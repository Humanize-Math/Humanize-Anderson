import PAM4D.WilsonSectorArityCap
import PAM4D.WilsonCouplingContinuity

/-!
# Exact closed-sector coupling homogeneity and retained degree tails
-/

open Function MeasureTheory Finset Polynomial Set
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω V : Type} [MeasurableSpace Ω] {P : Measure Ω} [Fintype V]
  {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Op" => C(T,ℂ) →L[ℂ] C(T,ℂ)

theorem endpointAnchoredNorm_const_mul {I : Type} [Fintype I] (r : ℝ) (p : ℕ)
    (c : ℂ) (F : (I → T) → ℂ) (hF : Measurable F) :
    endpointAnchoredNorm r p (fun z ↦ c*F z) = ‖c‖ₑ * endpointAnchoredNorm r p F := by
  have hSlice (i : I) (x : T) : endpointAnchoredSlice r p (fun z ↦ c*F z) i x =
      ‖c‖ₑ * endpointAnchoredSlice r p F i x := by
    let e (z : OtherEndpoint i → T) := fillEndpoint i x z
    have he : Measurable e := (measurable_fillEndpoint i).comp (measurable_const.prodMk measurable_id)
    have hMeas : Measurable (fun z ↦ endpointWeight r p (e z) * ‖F (e z)‖ₑ) :=
      ((endpointWeight_measurable r p i).comp he).mul (hF.comp he).enorm
    unfold endpointAnchoredSlice
    simp only [enorm_mul,mul_left_comm (endpointWeight r p _) ‖c‖ₑ]
    exact lintegral_const_mul _ hMeas
  unfold endpointAnchoredNorm
  simp_rw [hSlice,ENNReal.mul_iSup]

theorem wilsonSectorLogSampleVertex_rescaleCoupling
    (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re) (hm : ∀ i, 0 < (m i*u i).re)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a : ℝ)
    (G Q : V → ℂ[X]) (M : ℕ) (A : Ω → C(T,ℂ)) (v t : ℝ) (i : V) (n : ℕ) (x y : T) (ω : Ω) :
    wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a
      (fun j ↦ rescaleCoupling v (G j)) (fun j ↦ rescaleCoupling v (Q j)) M A t i n x y ω =
      v^n • wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t i n x y ω := by
  let K := wilsonSectorClosedGreen (L := L) (hu i) (huRe i) (hm i) ε ρ γ a t
  dsimp only [wilsonSectorLogSampleVertex]
  rw [uvBoundedPotential_rescaleCoupling,← rescaleCoupling_C (R := Op) v K,← map_finiteVertex]
  simp only [rescaleCoupling_coeff,rescaleCoupling_C]
  let r := wilsonLogRadius ε t
  let hb : 0 < δ*r^2 := mul_pos hδ (sq_pos_of_pos (wilsonLogRadius_pos hε t))
  let J := uvBoundedComplexHeatConvolution L ((δ*r^2:ℝ):ℂ) hb
  change J (((v ^ n : ℝ) : ℂ) • ((finiteVertex (M + 1) (uvBoundedPotential (A ω) (G i) (Q i))
    (C K)).coeff n (uvArityRightHeatProfile4 hb y))) x = _
  rw [map_smul]
  rfl

set_option maxHeartbeats 850000 in
theorem wilsonSectorLogSlotEndpointNorm_rescaleCoupling
    (p M k : ℕ) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (hm : ∀ i, 0 < (m i*u i).re) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ γ a : ℝ)
    (G Q : V → ℂ[X]) (A : Ω → C(T,ℂ)) (v t : ℝ) (d : Fin k → V) (n : Fin k → Fin (M+1))
    (hF : Measurable (wilsonSlotEndpointFamily (P := P)
      (wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t) d (fun i ↦ (n i : ℕ)))) :
    let r := wilsonLogRadius ε t
    wilsonSlotEndpointNorm (P := P) r p
      (wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a
        (fun j ↦ rescaleCoupling v (G j)) (fun j ↦ rescaleCoupling v (Q j)) M A t) d (fun i ↦ (n i:ℕ)) =
      ENNReal.ofReal (|v|^wilsonSlotTotalDegree M n) *
        wilsonSlotEndpointNorm (P := P) r p
          (wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t) d (fun i ↦ (n i:ℕ)) := by
  intro r
  let X := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t
  let Y := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a
    (fun j ↦ rescaleCoupling v (G j)) (fun j ↦ rescaleCoupling v (Q j)) M A t
  let tdeg := wilsonSlotTotalDegree M n
  have hX (i : Fin k) (x y : T) :
      Y (d i) (n i) x y = fun ω ↦ ((v:ℂ)^(n i:ℕ)) * X (d i) (n i) x y ω := by
    funext ω
    simpa only [X,Y,Complex.real_smul,Complex.ofReal_pow] using
      wilsonSectorLogSampleVertex_rescaleCoupling u m hu huRe hm hε hδ ρ γ a G Q M A v t
        (d i) (n i) x y ω
  have hZ : wilsonSlotEndpointFamily (P := P) Y d (fun i ↦ (n i:ℕ)) = fun z ↦
      (v:ℂ)^tdeg * wilsonSlotEndpointFamily (P := P) X d (fun i ↦ (n i:ℕ)) z := by
    funext z
    unfold wilsonSlotEndpointFamily wilsonEndpointFamily
    simp only [hX,uvOrderedCumulant_mul_slots,tdeg,wilsonSlotTotalDegree,Finset.prod_pow_eq_pow_sum]
  unfold wilsonSlotEndpointNorm
  rw [hZ,endpointAnchoredNorm_const_mul _ _ _ _ hF,← ofReal_norm_eq_enorm,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_left_comm _ _ _

private theorem continuousOn_constant_slice {S : Type} [TopologicalSpace S] {U : Set ℝ}
    {F : ℝ → S → ℂ} (hF : ContinuousOn (fun q : ℝ × S ↦ F q.1 q.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) : Continuous (F t) := by
  let e (z : S) : ℝ × S := (t,z)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hm : MapsTo e univ (U ×ˢ univ) := fun _ hz ↦ ⟨ht,hz⟩
  exact continuous_iff_continuousOn_univ.mpr (hF.comp he.continuousOn hm)

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonSectorLogSlotEndpointNorm_highDegrees
    (p M k D : ℕ) (u m : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) (huRe : ∀ i, 0 < (u i).re)
    (hm : ∀ i, 0 < (m i*u i).re) {ε δ ρ γ a t v : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hv : |v| ≤ 1)
    (ht : t ∈ Icc 0 (wilsonSectorFullEnd ε ρ γ a))
    (G Q : V → ℂ[X]) (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω ↦ (1+‖A ω‖)^d) P) (d : Fin k → V) :
    let r := wilsonLogRadius ε t
    (∑ n ∈ (wilsonRetainedSlotDegrees (Fin k) M).filter (fun n ↦ D ≤ wilsonSlotTotalDegree M n),
      wilsonSlotEndpointNorm (P := P) r p
        (wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a
          (fun j ↦ rescaleCoupling v (G j)) (fun j ↦ rescaleCoupling v (Q j)) M A t) d (fun i ↦ (n i:ℕ))) ≤
      ENNReal.ofReal (|v|^D) * wilsonSectorLogArityCap (P := P) p u m hu huRe hm hε hδ ρ γ a G Q M A k t := by
  intro r
  let X := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A t
  let Y := wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a
    (fun j ↦ rescaleCoupling v (G j)) (fun j ↦ rescaleCoupling v (Q j)) M A t
  let S := wilsonRetainedSlotDegrees (Fin k) M
  let H := S.filter (fun n ↦ D ≤ wilsonSlotTotalDegree M n)
  let F (n : Fin k → Fin (M+1)) := wilsonSlotEndpointNorm (P := P) r p X d (fun i ↦ (n i:ℕ))
  have hMeas (n : Fin k → Fin (M+1)) : Measurable (wilsonSlotEndpointFamily (P := P) X d (fun i ↦ (n i:ℕ))) := by
    let F (v : ℝ) := wilsonSlotEndpointFamily (P := P)
      (wilsonSectorLogSampleVertex u m hu huRe hm hε hδ ρ γ a G Q M A v) d (fun i ↦ (n i:ℕ))
    have hC : ContinuousOn (fun q : ℝ × (Fin k × Bool → T) ↦ F q.1 q.2)
        (Icc 0 (wilsonSectorFullEnd ε ρ γ a) ×ˢ univ) :=
      wilsonSectorLogEndpointDensity_continuousOn (u ∘ d) (m ∘ d) (fun i ↦ hu (d i))
      (fun i ↦ huRe (d i)) (fun i ↦ hm (d i)) hε hδ hρ hγ ha (G ∘ d) (Q ∘ d)
      (fun _ ↦ M) (fun i ↦ (n i:ℕ)) (fun i ↦ Nat.lt_succ_iff.mp (n i).isLt) A hAM hMom
    exact (continuousOn_constant_slice (F := F) hC ht).measurable
  have hTerm (n : Fin k → Fin (M+1)) (hn : n ∈ H) :
      wilsonSlotEndpointNorm (P := P) r p Y d (fun i ↦ (n i:ℕ)) ≤ ENNReal.ofReal (|v|^D) * F n := by
    have hEq : wilsonSlotEndpointNorm (P := P) r p Y d (fun i ↦ (n i:ℕ)) =
        ENNReal.ofReal (|v|^wilsonSlotTotalDegree M n) * F n :=
      wilsonSectorLogSlotEndpointNorm_rescaleCoupling p M k u m hu huRe hm hε hδ ρ γ a G Q A v t d n (hMeas n)
    exact hEq.trans_le (mul_le_mul_right'
      (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (abs_nonneg _) hv (mem_filter.mp hn).2)) _)
  change (∑ n ∈ H, wilsonSlotEndpointNorm (P := P) r p Y d (fun i ↦ (n i:ℕ))) ≤ _
  refine (Finset.sum_le_sum hTerm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_left' ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ zero_le _)).trans ?_) _
  exact le_iSup (fun d ↦ ∑ n ∈ S, wilsonSlotEndpointNorm (P := P) r p X d (fun i ↦ (n i:ℕ))) d

end PAM4D
