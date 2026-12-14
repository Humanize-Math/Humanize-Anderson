import FixedMass.PhysicalInitialTensorTruncationMean
import FixedMass.PhysicalInitialQuadraticRate
import FixedMass.PhysicalInitialTruncationRate
import FixedMass.PhysicalNonlinearGaussianFullRemainder

/-! At the Gaussian lower endpoint, the physical mixed tensor has the
two actual microscopic corrections on its original candidate space. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalInitialTensorStartUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem eventually_measure_physicalInitialTensorStart_remainder
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c c₀ strength K J B : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hstrength : 0 < strength) (hK : 0 ≤ K) (hJ : 0 < J) (hB : 0 < B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {I : Type} [Fintype I] {n k₀ N : ℕ} (hk₀ : 1 ≤ k₀) (hN₀ : 0 < N)
      {ε r z C₀ H : ℝ} [Fact (0 < (1 : ℝ)/(c*ε))] [Fact (0 < (1 : ℝ)/r)]
      (hε : 0 < ε) (hr : 0 < r), ε < 1 → logCutoff ε = L →
      ε*(2*(φ.radius+3)) < 1 → B*c^2 ≤ 1/8 → |C₀| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2*|C₀| ≤ K*(coupling strength ε)^2 →
      let ρ := c*ε
      ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      0 < z → z ≤ 1 → c₀*L^(-(20:ℝ)) ≤ ρ/r → roughThreshold strength L k₀ ≤ z →
      ∀ (q : Fin n → ScreeningRadius) (d : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
        (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i),
      let F := physicalMixedHeatTensorFunctional d f k s t
        (fun i ↦ (mul_pos hα (sq_pos_of_pos (mul_pos hc hε))).le.trans (hs i))
        (fun i ↦ (mul_pos hα (sq_pos_of_pos (mul_pos hc hε))).le.trans (ht i))
      let ψ := diagonalTensorTest d (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
        (fun i ↦ unitCoarseResidualHeatTest (t i) (k i))
      let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
      let U := clampedScreeningInitial hB.le strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let U' := physicalScreeningOnSchedulePrefix m hm U q (Nat.zero_le n)
      let Z p := F (ordinaryEffectivePath hm ρ U'.operator 0 p)
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm (mul_pos hc hε) δ (U.operator ω)) →
      0 < H → (∀ x, |ψ x| ≤ (H/r^2)*coarsePolynomialWeight r x) →
      (∀ x y, ‖physicalResidualTensorTest d f k s t (α*ρ^2) (x,y)‖ ≤
        (H/r^2)*coarsePolynomialWeight r x) →
      let u := 1+|Real.log (ρ/r)|+|Real.log z|
      μ.real {p | C*H*(u^4*(z/Real.sqrt L+z^2*(ρ/r)^2)+z^2*(ρ/r)^3) <
        |centeredKernelStatistic μ Z p-G p.1|} ≤ M*Real.exp (-(J*L*z^2)) := by
  obtain ⟨C₁,M,hC₁,hM,hTrunc⟩ := exists_measure_physicalInitialTruncationPairing_abs_gt_le φ W hB hc hstrength hJ
  obtain ⟨C₂,hC₂,hQuad⟩ := eventually_measure_physicalInitialQuadraticPairing_rate (P := P)
    hm hδ hδsmall hα hc hc₀ hstrength hK hJ φ W
  refine ⟨C₁+C₂,M+4,add_nonneg hC₁ hC₂,by positivity,?_⟩
  filter_upwards [hQuad,eventually_ge_atTop (1:ℝ)] with L hQuad hL
  intro I _ n k₀ N hk₀ hN₀ ε r z C₀ H _ _ hε hr he₁ hLog hClear hSize hTerm hSmall ρ
    hρr hρ₁ hπ hTime hNlow hNhi hz hz₁ hLower hz₀ q d f k s t hs ht F ψ G U μ U' Z hGap hH hψ hTest u
  let θ := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
  let T (ω : Ω) := ∫ x, ψ x*physicalInitialTruncationError φ W B strength ε ω x
  let Ψ := physicalResidualTensorTest d f k s t (α*ρ^2)
  let Q : Ω → ℝ := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm (mul_pos hc hε) θ U) Ψ univ
  have hInit := physicalInitialGaussianCandidateLaw_centered_identity hm (mul_pos hc hε) hδ hα hB.le
    φ W strength hε C₀ L q d f k s t hs ht hGap
  have hTM := centered_physicalInitialTensorTruncation_eq φ W hB hε hClear strength L ψ q
  have hZ (p : Ω × (Fin n → UnitTorusCandidate)) :
      centeredKernelStatistic μ Z p-G p.1 = T p.1+centeredKernelStatistic μ (Q ∘ Prod.fst) p := by
    have h := hInit p
    change centeredKernelStatistic μ Z p = G p.1+centeredKernelStatistic μ (T ∘ Prod.fst) p+
      centeredKernelStatistic μ (Q ∘ Prod.fst) p at h
    rw [hTM p] at h
    linarith only [h]
  let A := z/Real.sqrt L+z^2*(ρ/r)^2
  let D := u^4*A+z^2*(ρ/r)^3
  let E := Real.exp (-(J*L*z^2))
  have hTrunc' : μ.real {p : Ω × (Fin n → UnitTorusCandidate) | C₁*H*A < |T p.1|} ≤ M*E := by
    have h := hTrunc hε he₁ hr hH hz hρr hρ₁ hClear ψ hψ q
    rwa [show logCutoff ε = L from hLog] at h
  let q₀ := q ∘ Fin.castLE (Nat.zero_le n)
  let μ₀ := physicalScreeningProductLaw P L q₀
  have hQuad' := hQuad hN₀ hk₀ hB.le hε hr he₁ hLog hClear hSize hTerm hSmall
    hρr hρ₁ hπ hTime hNlow hNhi hz hz₁ hLower hz₀ q₀ Ψ hH hTest
  have hQM : Measurable Q := by
    unfold Q
    exact measurable_physicalKernelSourceCellPairing _ (measurable_physicalQuadraticCorrectionKernel
      hm (mul_pos hc hε) θ U) Ψ univ
  have hView := measurePreserving_screeningPrefixView P L (Nat.zero_le n) q
  let V := screeningPrefixView (Ω := Ω) (Nat.zero_le n)
  let Bad := {p : Ω × (Fin 0 → UnitTorusCandidate) |
    C₂*H*D < |centeredKernelStatistic μ₀ (Q ∘ Prod.fst) p|}
  have hBad : MeasurableSet Bad :=
    measurableSet_lt measurable_const ((hQM.comp measurable_fst).sub_const _).abs
  have hPull : {p : Ω × (Fin n → UnitTorusCandidate) |
      C₂*H*D < |centeredKernelStatistic μ (Q ∘ Prod.fst) p|} = V ⁻¹' Bad := by
    ext p
    simp only [Bad,mem_setOf_eq,mem_preimage]
    rw [← centeredKernelStatistic_comp_measurePreserving hView _ (hQM.comp measurable_fst)]
    rfl
  have hQuadFull : μ.real {p : Ω × (Fin n → UnitTorusCandidate) |
      C₂*H*D < |centeredKernelStatistic μ (Q ∘ Prod.fst) p|} ≤ 4*E := by
    rw [hPull,Measure.real_def,hView.measure_preimage hBad.nullMeasurableSet,← Measure.real_def]
    exact hQuad'
  have hU₁ : 1 ≤ u :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hAD : A ≤ D := (le_mul_of_one_le_left (by dsimp only [A]; positivity) (one_le_pow₀ hU₁)).trans
    (le_add_of_nonneg_right (by dsimp only [ρ]; positivity))
  have hBound : C₁*H*A+C₂*H*D ≤ (C₁+C₂)*H*D := by
    rw [add_mul,add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hAD (by positivity)) _
  have hFail := measureReal_abs_add_gt_le (μ := μ) (T ∘ Prod.fst) (centeredKernelStatistic μ (Q ∘ Prod.fst))
    (C₁*H*A) (C₂*H*D)
  refine (measureReal_mono ?_).trans (hFail.trans ((add_le_add hTrunc' hQuadFull).trans_eq (by ring)))
  intro p hp
  change (C₁+C₂)*H*D < |centeredKernelStatistic μ Z p-G p.1| at hp
  change C₁*H*A+C₂*H*D < |T p.1+centeredKernelStatistic μ (Q ∘ Prod.fst) p|
  rw [← hZ p]
  exact hBound.trans_lt hp

end FixedMass
