import FixedMass.PhysicalMarkedJumpRegionalCells
import FixedMass.PhysicalInitialQuadraticPairing
import FixedMass.PhysicalNonlinearMeshColour
import FixedMass.NonlinearBernsteinCellGrid

/-! The colored concentration bound for the actual last marked jump
tested over the physical torus. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem exists_measure_physicalMarkedLastJumpPairing_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ B₀ B₁ γ : ℝ, 0 ≤ B₀ ∧ 0 < B₁ ∧ 0 < γ ∧ ∀ {N n b : ℕ} (hN₀ : 0 < N)
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r R M L : ℝ} (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r), 1 ≤ L →
      0 ≤ M → 2*(M+ε*φ.radius) ≤ (b:ℝ)/(N:ℝ) →
      ∀ (strength C₀ : ℝ) (q : Fin (n+1) → ScreeningRadius), R+screeningScheduleInputReach q ≤ M →
      let ρ := (q (Fin.last n)).radius
      let hρ := (q (Fin.last n)).radius_pos
      [Fact (0 < (1 : ℝ)/ρ)] →
      ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ ≤ R/(32*Real.pi) → ρ/2 ≤ 1/(N : ℝ) → 1/(N : ℝ) ≤ ρ →
      (q (Fin.last n)).width = B*ρ → (q (Fin.last n)).width ≤ 8 → 0 < (q (Fin.last n)).delta →
      let U := clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)
      (∀ x, physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
        {ω | screeningEnergy m hm (q (Fin.last n)) (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
          ω x < 5*(q (Fin.last n)).delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningPrefixSection m hm U q
      let U₁ := physicalScreeningOnProduct m hm U q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U₀.operator p)) →
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U₁.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {H τ : ℝ},
      0 < H → 0 < τ → (∀ x y, ‖ψ (x,y)‖ ≤ (H/r^4)*coarsePolynomialWeight r x) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Q := physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
      let Z := centeredKernelStatistic μ (physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ univ)
      let qRel := ρ/r
      let w := coarseMeshWeight N r
      let V := qRel^8*(∑ u, (w u)^2)
      let D := B₁*H/L
      let E := H*B₀*qRel^4*(∑ u, w u)*Real.exp (-(γ*(R/ρ)))
      let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*(16*Real.exp 5))*D*Real.sqrt (V*τ) +
        8*(16*Real.exp 5)*D*((3:ℝ)^6*qRel^4)*τ
      let palette := (((2*b+1)^4 : ℕ) : ℝ)
      μ.real {p | palette*a+E < |Z p|} ≤ 4*palette*Real.exp (-τ) := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ :=
    exists_regionalPhysicalMarkedLastJumpCellAverage_error_and_moments (P := P) hm hδ hα
  obtain ⟨B₁,hB₁,hMom⟩ := exists_integral_physicalMarkedLastJumpSourceCell_pow_le hm hδ hα hB hd
  refine ⟨B₀,B₁+1,γ,hB₀,by positivity,hγ,?_⟩
  intro N n b hN₀ φ W Binit ε r R M L hBinit hε hr hL hM hColour strength C₀ q hReach ρ hρ _
    hρr h₁ hπ hTime hRadius hNlo hNhi hWidth hSmall hδ' U hRare μ U₀ U₁ hGap₀ hGap₁ ψ H τ hH hτ hψ
    ht Q Z qRel w V D E a palette
  let I := Fin 4 → Fin N
  let Pal := Fin ((2*b+1)^4)
  let centre := unitCoarseGridCentre N
  let reads (u : I) := Metric.closedBall (centre u) M
  let noiseReads (u : I) := Metric.closedBall (centre u) (M+ε*φ.radius)
  let markReads (u : I) (_ : Fin (n+1)) := reads u
  letI (u : I) : Nonempty (reads u) := ⟨⟨centre u,Metric.mem_closedBall_self hM⟩⟩
  let S := unitCoarseGridSource N
  let raw (u : I) := physicalKernelSourceCellPairing (fun z ↦ (Q z).re) ψ (S u)
  have hS (u : I) : MeasurableSet (S u) := measurableSet_unitCoarseGridSource N u
  have hSub (u : I) : S u ⊆ Metric.closedBall (centre u) (ρ/2) :=
    (unitCoarseGridSource_subset_ball hN₀ u).trans (Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_right hNhi (by norm_num)))
  have hVol (u : I) : (volume : Measure UnitTorus).real (S u) ≤ ρ^4 := by
    have h := unitTorus_measureReal_closedBall_le (centre u) (show 0 ≤ ρ/2 by positivity)
    exact (measureReal_mono (hSub u)).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
  have hw (u : I) : 0 < w u := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  have hWeight (u : I) (x : UnitTorus) (hx : x ∈ S u) (y : UnitTorus) : ‖ψ (x,y)‖ ≤ (H/r^4)*w u :=
    (hψ x y).trans (mul_le_mul_of_nonneg_left
      (coarsePolynomialWeight_le_coarseMeshWeight hN₀ hr (hNhi.trans hρr) u hx) (by positivity))
  let scale (u : I) := qRel^4*w u
  have hScale (u : I) : 0 < scale u := mul_pos (pow_pos (div_pos hρ hr) 4) (hw u)
  let read (u : I) := screeningRegionalInput φ W hε (reads u) (noiseReads u)
    Metric.isClosed_closedBall.measurableSet (markReads u)
  let G (u : I) := regionalPhysicalMarkedLastJumpCellAverage φ W hm hBinit hε hα hρ strength C₀ L q
    (reads u) (noiseReads u) Metric.isClosed_closedBall.measurableSet (markReads u)
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet) ψ (S u) (scale u)
  let X' (u : I) := G u ∘ read u
  obtain ⟨colour,hInd⟩ := exists_iIndepFun_physicalMeshInput_subset_colour hN₀ b hε φ W L q hColour markReads
    (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet) (fun _ _ ↦ Metric.closedBall_subset_closedBall
      (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg)))
  let J (k : Pal) := {u // colour u = k}
  have hG (u : I) : Measurable (G u) :=
    measurable_regionalPhysicalMarkedLastJumpCellAverage φ W hm hBinit hε hα hρ strength C₀ L q
      (reads u) (noiseReads u) Metric.isClosed_closedBall.measurableSet (markReads u)
      (fun _ ↦ Metric.isClosed_closedBall.measurableSet) ψ (S u) (scale u)
  have hRead (u : I) : Measurable (read u) := measurable_screeningRegionalInput φ W hε (reads u) (noiseReads u)
    Metric.isClosed_closedBall.measurableSet (markReads u) (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hX' (u : I) : Measurable (X' u) := (hG u).comp (hRead u)
  have hXInd (k : Pal) : iIndepFun (fun u : J k ↦ X' u.1) μ :=
    (hInd k).comp (fun u : J k ↦ G u.1) (fun u ↦ hG u.1)
  let X (u : I) (p : Ω × (Fin (n+1) → UnitTorusCandidate)) := raw u p/scale u
  have hQ : Measurable Q := measurable_physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
  have hXm (u : I) : Measurable (X u) :=
    (measurable_physicalKernelSourceCellPairing _ (Complex.continuous_re.measurable.comp hQ)
      ψ (S u)).div_const (scale u)
  let e := H*B₀*Real.exp (-(γ*(R/ρ)))
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hD : 0 < D := by dsimp only [D]; positivity
  have hXM (u : I) (k : ℕ) : Integrable (fun p ↦ |X u p|^k) μ ∧
      (∫ p, |X u p|^k ∂μ) ≤ (D+D*(k:ℝ))^k := by
    obtain ⟨hI,hLe⟩ := hMom P hN₀ U q hL hr hWidth hSmall hδ' h₁ hπ hTime hNlo hNhi hRare hGap₀ hGap₁ ψ (S u)
      (hS u) (hVol u) hH.le (hw u) (hWeight u) k
    refine ⟨hI,hLe.trans (pow_le_pow_left₀ (by positivity) ?_ k)⟩
    have h : B₁*H*(k:ℝ)/L ≤ (B₁+1)*H*(k:ℝ)/L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) hH.le)
      (Nat.cast_nonneg k)) hL₀.le
    refine h.trans ((le_of_eq ?_).trans (le_add_of_nonneg_left hD.le))
    dsimp only [D]
    ring
  have hXI (u : I) : Integrable (X u) μ :=
    (integrable_norm_iff (hXm u).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs,pow_one] using (hXM u 1).1)
  have hRawI (u : I) : Integrable (raw u) μ := by
    apply ((hXI u).const_mul (scale u)).congr
    exact ae_of_all _ fun p ↦ mul_div_cancel₀ _ (hScale u).ne'
  have hCont (p : Ω × (Fin (n+1) → UnitTorusCandidate)) : Continuous (fun z ↦ (Q (z,p)).re) :=
    continuous_physicalMarkedLastJumpKernel hm hρ ht U₀ U₁ p
  have hZ (p : Ω × (Fin (n+1) → UnitTorusCandidate)) : (∑ u, centeredKernelStatistic μ (raw u) p) = Z p := by
    obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN₀
    exact sum_centered_physicalKernelSourceCellPairing_eq_full (fun z ↦ (Q z).re) ψ S hS hDis hCover hCont hRawI p
  have hRegion (u : I) : (∫ p, X' u p ∂μ) = ∫ p, X u p ∂μ ∧
      (∀ᵐ p ∂μ, |X u p-X' u p| ≤ e) ∧
      ∀ k : ℕ, Integrable (fun p ↦ |X' u p|^k) μ ∧
        (∫ p, |X' u p|^k ∂μ) ≤ (D+D*(k:ℝ))^k := by
    obtain ⟨hMean,hErr,hPM⟩ := hLocal φ W hBinit hε hρ h₁ hπ hTime hRadius strength C₀ L q (centre u) hReach
      (noiseReads u) Metric.isClosed_closedBall.measurableSet Subset.rfl (markReads u)
      (fun _ ↦ Metric.isClosed_closedBall.measurableSet) (fun _ ↦ Subset.rfl) hGap₀ hGap₁ ψ (S u) (hS u) (hSub u)
      (mul_nonneg (div_nonneg hH.le (pow_nonneg hr.le 4)) (hw u).le) (hScale u) (hWeight u) (hXI u)
    have hC : (H/r^4)*w u*B₀*ρ^4*Real.exp (-(γ*(R/ρ)))/scale u = e := by
      dsimp only [scale,qRel,e]
      field_simp [hr.ne',hρ.ne',(hw u).ne'] <;> ring
    rw [hC] at hErr
    exact ⟨hMean,hErr,fun k ↦ ⟨(hPM k (hXM u k).1).1,((hPM k (hXM u k).1).2).trans (hXM u k).2⟩⟩
  have hE : e*qRel^4*(∑ u, w u) = E := by dsimp only [e,E]; ring
  have hq₄ : (qRel^2)^2 = qRel^4 := by ring
  have hResult := measure_centeredKernelGrid_abs_gt_le (μ := μ) (q := qRel^2) (sq_pos_of_pos (div_pos hρ hr)) hD.le hD le_rfl
    (show 0 < (3:ℝ)^6 by positivity) hτ he colour w hw (fun u ↦ coarseMeshWeight_le N r u) raw X' hX' hXInd
    (fun u ↦ by simpa only [hq₄,X,scale] using (hRegion u).1)
    (fun u ↦ by simpa only [hq₄,X,scale] using (hRegion u).2.1)
    (fun u k ↦ ((hRegion u).2.2 k).1) (fun u k ↦ ((hRegion u).2.2 k).2)
  simp only [Fintype.card_fin,Pal,show (qRel^2)^2 = qRel^4 by ring,
    show (qRel^2)^4 = qRel^8 by ring] at hResult
  change μ.real {p | palette*a+e*qRel^4*(∑ u, w u) < |∑ u, centeredKernelStatistic μ (raw u) p|} ≤
    4*palette*Real.exp (-τ) at hResult
  simpa only [hE,hZ] using hResult

end FixedMass
