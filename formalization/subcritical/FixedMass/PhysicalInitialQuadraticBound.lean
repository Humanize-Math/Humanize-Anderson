import FixedMass.PhysicalInitialQuadraticRegional
import FixedMass.PhysicalInitialQuadraticPairing
import FixedMass.PhysicalNonlinearMeshColour
import FixedMass.NonlinearBernsteinCellGrid

/-! The colored concentration bound for the actual initial quadratic
correction of the fixed-mass effective potential. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_measure_initialQuadraticCellSum_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ B₀ B₁ γ : ℝ, 0 ≤ B₀ ∧ 0 < B₁ ∧ 0 < γ ∧ ∀ {N b : ℕ} (hN₀ : 0 < N)
      {B ε r R L strength C : ℝ} [Fact (0 < (1 : ℝ)/(c*ε))]
      (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r), ε < 1 → 0 < strength →
      ε*(2*(φ.radius+3)) < 1 → B*c^2 ≤ 1/8 → |C| * (c*ε)^2 ≤ 1/8 →
      let ρ := c*ε
      let hρ := mul_pos hc hε
      ρ ≤ r → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ ≤ R/(32*Real.pi) → 1/(N : ℝ) ≤ ρ → 2*(R+ε*φ.radius) ≤ (b:ℝ)/(N:ℝ) →
      ∀ (q : Fin 0 → ScreeningRadius) (ψ : C(UnitTorus × UnitTorus, ℝ)) {H τ : ℝ},
      0 < H → 0 < τ → (∀ x y, ‖ψ (x,y)‖ ≤ (H/r^2)*coarsePolynomialWeight r x) →
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Z := centeredKernelStatistic μ (fun p : Ω × (Fin 0 → UnitTorusCandidate) ↦
        physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ ht U) ψ univ p.1)
      let qRel := ρ/r
      let w := coarseMeshWeight N r
      let V := qRel^4*(∑ u, (w u)^2)
      let D := B₁*H*(coupling strength ε+ρ^2 * |C|)^2
      let E := H*B₀*qRel^2*(∑ u, w u)*Real.exp (-(γ*(R/ρ)))
      let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*(16*Real.exp 5))*D*Real.sqrt (V*τ) +
        8*(16*Real.exp 5)*D*((3:ℝ)^6*qRel^2)*τ
      let M := (((2*b+1)^4 : ℕ) : ℝ)
      μ.real {p | M*a+E < |Z p|} ≤ 4*M*Real.exp (-τ) := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ :=
    exists_regionalPhysicalInitialQuadraticCellAverage_error_and_moments (P := P) hm hδ hδsmall hα hc
  obtain ⟨B₁,hB₁,hMom⟩ := φ.exists_integral_initialQuadraticSourceCell_pow_le hm hδ hδsmall hα hc
  refine ⟨B₀,B₁+1,γ,hB₀,by positivity,hγ,?_⟩
  intro N b hN₀ B ε r R L strength C _ hB hε hr hε₁ hg hClear hSize hTerm ρ hρ hρr h₁ hπ hTime
    hRadius hN hColour q ψ H τ hH hτ hψ μ U ht Z qRel w V D E a M
  let I := Fin 4 → Fin N
  let Pal := Fin ((2*b+1)^4)
  let Q (p : (UnitTorus × UnitTorus) × (Ω × (Fin 0 → UnitTorusCandidate))) :=
    physicalQuadraticCorrectionKernel hm hρ ht U (p.1,p.2.1)
  let centre := unitCoarseGridCentre N
  let reads (u : I) := Metric.closedBall (centre u) R
  let noiseReads (u : I) := Metric.closedBall (centre u) (R+ε*φ.radius)
  have hR₀ : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hρ.le.trans hRadius)
    simpa only [zero_mul] using h
  letI (u : I) : Nonempty (reads u) := ⟨⟨centre u,Metric.mem_closedBall_self hR₀⟩⟩
  let S := unitCoarseGridSource N
  let raw (u : I) := physicalKernelSourceCellPairing Q ψ (S u)
  have hS (u : I) : MeasurableSet (S u) := measurableSet_unitCoarseGridSource N u
  have hSub (u : I) : S u ⊆ Metric.closedBall (centre u) (ρ/2) :=
    (unitCoarseGridSource_subset_ball hN₀ u).trans (Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_right hN (by norm_num)))
  have hVol (u : I) : (volume : Measure UnitTorus).real (S u) ≤ ρ^4 := by
    have h := unitTorus_measureReal_closedBall_le (centre u) (show 0 ≤ ρ/2 by positivity)
    exact (measureReal_mono (hSub u)).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
  have hw (u : I) : 0 < w u := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  have hWeight (u : I) (x : UnitTorus) (hx : x ∈ S u) (y : UnitTorus) : ‖ψ (x,y)‖ ≤ (H/r^2)*w u :=
    (hψ x y).trans (mul_le_mul_of_nonneg_left
      (coarsePolynomialWeight_le_coarseMeshWeight hN₀ hr (hN.trans hρr) u hx) (by positivity))
  let scale (u : I) := qRel^2*w u
  have hScale (u : I) : 0 < scale u := mul_pos (sq_pos_of_pos (div_pos hρ hr)) (hw u)
  let read (u : I) := screeningRegionalInput φ W hε (reads u) (noiseReads u)
    Metric.isClosed_closedBall.measurableSet (Fin.elim0 : Fin 0 → Set UnitTorus)
  let G (u : I) := regionalPhysicalInitialQuadraticCellAverage φ W hm hB hε hα hρ strength C L q
    (reads u) (noiseReads u) Metric.isClosed_closedBall.measurableSet ψ (S u) (scale u)
  let X' (u : I) := G u ∘ read u
  have hReach : R+screeningScheduleInputReach q ≤ R := by simp [screeningScheduleInputReach]
  obtain ⟨colour,hInd⟩ := exists_iIndepFun_physicalNonlinearMeshInput_colour hN₀ b hR₀ hε φ W L q hReach hColour
  let J (k : Pal) := {u // colour u = k}
  have hG (u : I) : Measurable (G u) :=
    measurable_regionalPhysicalInitialQuadraticCellAverage φ W hm hB hε hα hρ strength C L q
      (reads u) (noiseReads u) Metric.isClosed_closedBall.measurableSet ψ (S u) (scale u)
  have hRead (u : I) : Measurable (read u) := measurable_screeningRegionalInput φ W hε (reads u) (noiseReads u)
    Metric.isClosed_closedBall.measurableSet _ (fun i ↦ i.elim0)
  have hX' (u : I) : Measurable (X' u) := (hG u).comp (hRead u)
  have hXInd (k : Pal) : iIndepFun (fun u : J k ↦ X' u.1) μ :=
    (hInd k).comp (fun u : J k ↦ G u.1) (fun u ↦ hG u.1)
  let X₀ (u : I) (ω : Ω) :=
    physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ ht U) ψ (S u) ω/scale u
  let X (u : I) (p : Ω × (Fin 0 → UnitTorusCandidate)) := X₀ u p.1
  have hXm (u : I) : Measurable (X₀ u) :=
    (measurable_physicalKernelSourceCellPairing _ (measurable_physicalQuadraticCorrectionKernel hm hρ ht U)
      ψ (S u)).div_const (scale u)
  let e := H*B₀*Real.exp (-(γ*(R/ρ)))
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hD : 0 < D := by
    have hcoup : 0 < coupling strength ε := div_pos hg (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
    dsimp only [D]
    positivity
  have hXM (u : I) (n : ℕ) : Integrable (fun p ↦ |X u p|^n) μ ∧
      (∫ p, |X u p|^n ∂μ) ≤ (D+D*(n:ℝ))^n := by
    have mp := measurePreserving_physicalScreeningProductLaw_fst P L q
    have ⟨hI,hLe⟩ := hMom W hB hε hg hε₁ hClear hSize hTerm h₁ hπ
      (show 2*(α*ρ^2) ≤ 1 by linarith only [hTime]) hr ψ (S u) (hS u) (hVol u) hH.le (hw u) (hWeight u) n
    have hm : Measurable (fun ω ↦ |X₀ u ω|^n) := (hXm u).abs.pow_const _
    refine ⟨(mp.integrable_comp hm.aestronglyMeasurable).2 hI,?_⟩
    change (∫ p, |X₀ u p.1|^n ∂μ) ≤ _
    have hMap : (∫ p, |X₀ u p.1|^n ∂μ) = ∫ ω, |X₀ u ω|^n ∂P := by
      rw [← mp.map_eq,integral_map mp.measurable.aemeasurable hm.aestronglyMeasurable]
    rw [hMap]
    refine hLe.trans (pow_le_pow_left₀ (by positivity) ?_ n)
    have h := mul_le_mul_of_nonneg_right (show B₁*H ≤ (B₁+1)*H from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH.le)
      (show 0 ≤ (coupling strength ε+ρ^2 * |C|)^2*(n:ℝ) by positivity)
    rw [mul_assoc (B₁*H)]
    exact (h.trans_eq (by dsimp only [D]; exact (mul_assoc ((B₁+1)*H) _ _).symm)).trans
      (le_add_of_nonneg_left hD.le)
  have hXI (u : I) : Integrable (X u) μ :=
    (integrable_norm_iff ((hXm u).comp measurable_fst).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs,pow_one] using (hXM u 1).1)
  have hRawI (u : I) : Integrable (raw u) μ := by
    apply ((hXI u).const_mul (scale u)).congr
    exact ae_of_all _ fun p ↦ mul_div_cancel₀ _ (hScale u).ne'
  have hZ (p : Ω × (Fin 0 → UnitTorusCandidate)) : (∑ u, centeredKernelStatistic μ (raw u) p) = Z p := by
    obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN₀
    exact sum_centered_physicalKernelSourceCellPairing_eq_full Q ψ S hS hDis hCover
      (fun p ↦ continuous_physicalQuadraticCorrectionKernel hm hρ ht U p.1) hRawI p
  have hRegion (u : I) : (∫ p, X' u p ∂μ) = ∫ p, X u p ∂μ ∧
      (∀ᵐ p ∂μ, |X u p-X' u p| ≤ e) ∧
      ∀ n : ℕ, Integrable (fun p ↦ |X' u p|^n) μ ∧
        (∫ p, |X' u p|^n ∂μ) ≤ (D+D*(n:ℝ))^n := by
    obtain ⟨hMean,hErr,hPM⟩ := hLocal φ W hB hε h₁ hπ hTime hRadius strength C L q (centre u) hSize hTerm
      (noiseReads u) Metric.isClosed_closedBall.measurableSet Subset.rfl ψ (S u) (hS u) (hSub u)
      (mul_nonneg (div_nonneg hH.le (sq_nonneg r)) (hw u).le) (hScale u) (hWeight u) (hXI u)
    have hC : (H/r^2)*w u*B₀*ρ^2*Real.exp (-(γ*(R/ρ)))/scale u = e := by
      dsimp only [scale,qRel,e]
      field_simp [hr.ne',hρ.ne',(hw u).ne'] <;> ring
    rw [hC] at hErr
    exact ⟨hMean,hErr,fun n ↦ ⟨(hPM n (hXM u n).1).1,((hPM n (hXM u n).1).2).trans (hXM u n).2⟩⟩
  have hE : e*qRel^2*(∑ u, w u) = E := by dsimp only [e,E]; ring
  have hResult := measure_centeredKernelGrid_abs_gt_le (μ := μ) (q := qRel) (div_pos hρ hr) hD.le hD le_rfl
    (show 0 < (3:ℝ)^6 by positivity) hτ he colour w hw (fun u ↦ coarseMeshWeight_le N r u) raw X' hX' hXInd
    (fun u ↦ (hRegion u).1) (fun u ↦ (hRegion u).2.1)
    (fun u n ↦ ((hRegion u).2.2 n).1) (fun u n ↦ ((hRegion u).2.2 n).2)
  simp only [Fintype.card_fin,Pal] at hResult
  change μ.real {p | M*a+e*qRel^2*(∑ u, w u) < |∑ u, centeredKernelStatistic μ (raw u) p|} ≤
    4*M*Real.exp (-τ) at hResult
  simpa only [hE,hZ] using hResult

end FixedMass
