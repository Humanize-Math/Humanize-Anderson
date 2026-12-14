import FixedMass.PhysicalNonlinearFrozenRegional
import FixedMass.PhysicalNonlinearFrozenPartition
import FixedMass.PhysicalNonlinearMeshColour
import FixedMass.NonlinearBernsteinCellGrid

/-! The colored concentration estimate for a complete fixed-screening
interval of the ordinary nonlinear cutoff flow. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_measure_physicalFrozenNonlinearIntervalCellSum_abs_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B₀ B₁ D₀ γ : ℝ, 0 ≤ B₀ ∧ 0 < B₁ ∧ 0 < D₀ ∧ 0 < γ ∧ ∀ {N n b : ℕ} (hN₀ : 0 < N)
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε r r₀ ρmax R M L z₀ a t₁ : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε) (hr : 0 < r) (hr₀ : 0 < r₀) (hρmax : 0 < ρmax),
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → 0 ≤ M → ρmax ≤ r →
      a ≤ t₁ → t₁-a ≤ 1 → ρmax ≤ R/(32*Real.pi) → 1/(N:ℝ) ≤ ρmax →
      (∀ s ∈ Ioc a t₁, let ρ := r₀*Real.exp s;
        1/(N:ℝ) ≤ ρ ∧ ρ ≤ ρmax ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1) →
      2*(M+ε*φ.radius) ≤ (b:ℝ)/(N:ℝ) →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), R+screeningScheduleInputReach q ≤ M →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ s ∈ Ioc a t₁, ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator p)) →
      (∀ s ∈ Ioc a t₁, ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s))))
          (r₀*Real.exp s) z (ordinaryEffectivePath hm r₀ U.operator s) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ)),
      Measurable (fun p : ℝ × (UnitTorus × UnitTorus) ↦ ψ p.1 p.2) →
      ∀ {H τ : ℝ}, 0 < H → 0 < τ → (∀ s ∈ Ioc a t₁, ∀ x y, ‖ψ s (x,y)‖ ≤ (H/r^2)*coarsePolynomialWeight r x) →
      let Z := centeredKernelStatistic μ (fun p : Ω × (Fin n → UnitTorusCandidate) ↦
        ∫ s in a..t₁, physicalFrozenNonlinearPairing hm hr₀ hα U.operator (fun p ↦ ψ p.1 p.2) univ s p)
      let qRel := ρmax/r
      let w := coarseMeshWeight N r
      let V := qRel^4*(∑ u, (w u)^2)
      let T := B₁*H*(2*z₀^2+4*D₀^2/L)
      let D := B₁*H*(4*D₀^2/L)
      let E := H*B₀*qRel^2*(∑ u, w u)*Real.exp (-(γ*(R/ρmax)))
      let a := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*(16*Real.exp 5))*T*Real.sqrt (V*τ) +
        8*(16*Real.exp 5)*D*((3:ℝ)^6*qRel^2)*τ
      let palette := (((2*b+1)^4 : ℕ) : ℝ)
      μ.real {p | palette*a+E < |Z p|} ≤ 4*palette*Real.exp (-τ) := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ :=
    exists_regionalPhysicalFrozenNonlinearIntervalAverage_error_and_moments (P := P) hm hδ hα hα'
  obtain ⟨B₁,D₀,hB₁,hD₀,hMom⟩ := exists_integral_abs_physicalFrozenNonlinearInterval_pow_le hm hδ hα hα' hc hA hz₁
  refine ⟨B₀,B₁+1,D₀,γ,hB₀,by positivity,hD₀,hγ,?_⟩
  intro N n b hN₀ φ W B ε r r₀ ρmax R M L z₀ a t₁ hB hε hr hr₀ hρmax hL hz₀ hzUpper hM hρr hab hAb
    hRadius hNmax hGeom hColour strength C₀ q hReach μ U hGap hTail ψ hψm H τ hH hτ hψ Z qRel w V T D E s palette
  let I := Fin 4 → Fin N
  let Pal := Fin ((2*b+1)^4)
  let centre := unitCoarseGridCentre N
  let reads (u : I) := Metric.closedBall (centre u) M
  let noiseReads (u : I) := Metric.closedBall (centre u) (M+ε*φ.radius)
  let markReads (u : I) (j : Fin n) := Metric.closedBall (centre u) (R+screeningScheduleCentreReach q j)
  letI (u : I) : Nonempty (reads u) := ⟨⟨centre u,Metric.mem_closedBall_self hM⟩⟩
  let S := unitCoarseGridSource N
  let raw (u : I) (p : Ω × (Fin n → UnitTorusCandidate)) :=
    ∫ s in a..t₁, physicalFrozenNonlinearPairing hm hr₀ hα U.operator (fun p ↦ ψ p.1 p.2) (S u) s p
  have hS (u : I) : MeasurableSet (S u) := measurableSet_unitCoarseGridSource N u
  have hSub (u : I) (s : ℝ) (hs : s ∈ Ioc a t₁) : S u ⊆ Metric.closedBall (centre u) ((r₀*Real.exp s)/2) :=
    (unitCoarseGridSource_subset_ball hN₀ u).trans (Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_right (hGeom s hs).1 (by norm_num)))
  have hVol (u : I) (s : ℝ) (hs : s ∈ Ioc a t₁) : (volume : Measure UnitTorus).real (S u) ≤ (r₀*Real.exp s)^4 := by
    have h := unitTorus_measureReal_closedBall_le (centre u) (show 0 ≤ r₀*Real.exp s/2 by positivity)
    exact (measureReal_mono (hSub u s hs)).trans
      (by simpa only [show 2*(r₀*Real.exp s/2)=r₀*Real.exp s by ring] using h)
  have hw (u : I) : 0 < w u := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  have hWeight (u : I) (s : ℝ) (hs : s ∈ Ioc a t₁) (x : UnitTorus) (hx : x ∈ S u) (y : UnitTorus) :
      ‖ψ s (x,y)‖ ≤ (H/r^2)*w u :=
    (hψ s hs x y).trans (mul_le_mul_of_nonneg_left
      (coarsePolynomialWeight_le_coarseMeshWeight hN₀ hr (hNmax.trans hρr) u hx) (by positivity))
  let scale (u : I) := qRel^2*w u
  have hScale (u : I) : 0 < scale u := mul_pos (sq_pos_of_pos (div_pos hρmax hr)) (hw u)
  let read (u : I) := screeningRegionalInput φ W hε (reads u) (noiseReads u)
    Metric.isClosed_closedBall.measurableSet (markReads u)
  let G (u : I) := regionalPhysicalFrozenNonlinearIntervalAverage φ W hm hB hε hα hr₀ strength C₀ L q
    (reads u) (noiseReads u) Metric.isClosed_closedBall.measurableSet (markReads u)
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet) ψ (S u) (scale u) a t₁
  let X' (u : I) := G u ∘ read u
  obtain ⟨colour,hInd⟩ := exists_iIndepFun_physicalNonlinearMeshInput_colour hN₀ b hM hε φ W L q hReach hColour
  let J (k : Pal) := {u // colour u = k}
  have hG (u : I) : Measurable (G u) := measurable_regionalPhysicalFrozenNonlinearIntervalAverage
    φ W hm hB hε hα hr₀ strength C₀ L q (reads u) (noiseReads u) Metric.isClosed_closedBall.measurableSet
    (markReads u) (fun _ ↦ Metric.isClosed_closedBall.measurableSet) ψ hψm (S u) (scale u) a t₁
  have hRead (u : I) : Measurable (read u) := measurable_screeningRegionalInput φ W hε (reads u) (noiseReads u)
    Metric.isClosed_closedBall.measurableSet (markReads u) (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hX' (u : I) : Measurable (X' u) := (hG u).comp (hRead u)
  have hXInd (k : Pal) : iIndepFun (fun u : J k ↦ X' u.1) μ :=
    (hInd k).comp (fun u : J k ↦ G u.1) (fun u ↦ hG u.1)
  let X (u : I) (p : Ω × (Fin n → UnitTorusCandidate)) := raw u p/scale u
  let ν := (volume : Measure ℝ).restrict (Ioc a t₁)
  let F (u : I) (p : (Ω × (Fin n → UnitTorusCandidate)) × ℝ) :=
    physicalFrozenNonlinearPairing hm hr₀ hα U.operator
      (fun p ↦ ψ p.1 p.2) (S u) p.2 p.1/scale u
  have hConv (u : I) (p : Ω × (Fin n → UnitTorusCandidate)) : (∫ s, F u (p,s) ∂ν) = X u p := by
    dsimp only [ν,F,X,raw]
    rw [integral_div,intervalIntegral.integral_of_le hab]
  have hFinite (u : I) (k : ℕ) (hk : 0 < k) := hMom μ hL hz₀ hzUpper hr₀ hr hρmax hab U
    (fun s hs ↦ (hGeom s hs).2) hGap hTail ψ hψm (S u) (hS u) (hVol u)
    hH.le (hw u) (hWeight u) k hk
  have hFM (u : I) (k : ℕ) (hk : 0 < k) :
      Integrable (fun p ↦ |X u p|^k) μ ∧ ∫ p, |X u p|^k ∂μ ≤
        ((t₁-a)*B₁*H*(2*z₀^2+4*D₀^2*(k:ℝ)/L))^k := by
    have h := (hFinite u k hk).2
    simpa only [intervalIntegral.integral_div] using h
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDT : D ≤ T := by dsimp only [D,T]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hDur : 0 ≤ t₁-a := sub_nonneg.mpr hab
  have hXM (u : I) (k : ℕ) : Integrable (fun p ↦ |X u p|^k) μ ∧
      (∫ p, |X u p|^k ∂μ) ≤ (T+D*(k:ℝ))^k := by
    by_cases hk : k=0
    · simp [hk]
    obtain ⟨hI,hLe⟩ := hFM u k (Nat.pos_of_ne_zero hk)
    refine ⟨hI,hLe.trans (pow_le_pow_left₀ (by positivity) ?_ k)⟩
    calc
      _ = (t₁-a)*(B₁*H*(2*z₀^2+4*D₀^2*(k:ℝ)/L)) := by ring
      _ ≤ B₁*H*(2*z₀^2+4*D₀^2*(k:ℝ)/L) := mul_le_of_le_one_left (by positivity) hAb
      _ ≤ (B₁+1)*H*(2*z₀^2+4*D₀^2*(k:ℝ)/L) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) hH.le) (by positivity)
      _ ≤ T+D*(k:ℝ) := by
        refine (le_add_of_nonneg_left hD.le).trans_eq ?_
        dsimp only [T,D]
        ring
  let e := H*B₀*Real.exp (-(γ*(R/ρmax)))
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hRegion (u : I) : (∫ p, X' u p ∂μ) = ∫ p, X u p ∂μ ∧
      (∀ᵐ p ∂μ, |X u p-X' u p| ≤ e) ∧
      ∀ k : ℕ, Integrable (fun p ↦ |X' u p|^k) μ ∧
        (∫ p, |X' u p|^k ∂μ) ≤ (T+D*(k:ℝ))^k := by
    obtain ⟨_,hMean,hErr,hPM⟩ := hLocal φ W hB hε hr₀ hρmax hab hRadius (fun s hs ↦ (hGeom s hs).2)
      strength C₀ L q (centre u) hReach (noiseReads u) Metric.isClosed_closedBall.measurableSet Subset.rfl (markReads u)
      (fun _ ↦ Metric.isClosed_closedBall.measurableSet) (fun _ ↦ Subset.rfl) hGap ψ hψm (S u) (hS u) (hSub u)
      (mul_nonneg (div_nonneg hH.le (sq_nonneg r)) (hw u).le) (hScale u) (hWeight u) (hFinite u 1 one_pos).1
    have hC : (t₁-a)*(H/r^2*w u)*B₀*ρmax^2*Real.exp (-(γ*(R/ρmax)))/scale u = (t₁-a)*e := by
      dsimp only [scale,qRel,e]
      field_simp [hr.ne',hρmax.ne',(hw u).ne'] <;> ring
    let Y (p : Ω × (Fin n → UnitTorusCandidate)) := ∫ s, F u (p,s) ∂ν
    have hXY : Y = X u := funext (hConv u)
    change (∫ p, X' u p ∂μ) = ∫ p, Y p ∂μ at hMean
    change ∀ᵐ p ∂μ, |Y p-X' u p| ≤ (t₁-a)*(H/r^2*w u)*B₀*ρmax^2*Real.exp (-(γ*(R/ρmax)))/scale u at hErr
    change ∀ k : ℕ, Integrable (fun p ↦ |Y p|^k) μ →
      Integrable (fun p ↦ |X' u p|^k) μ ∧ (∫ p, |X' u p|^k ∂μ) ≤ ∫ p, |Y p|^k ∂μ at hPM
    rw [hXY] at hMean hErr hPM
    rw [hC] at hErr
    exact ⟨hMean,hErr.mono (fun _ hp ↦ hp.trans (mul_le_of_le_one_left he hAb)),
      fun k ↦ ⟨(hPM k (hXM u k).1).1,((hPM k (hXM u k).1).2).trans (hXM u k).2⟩⟩
  have hE : e*qRel^2*(∑ u, w u) = E := by dsimp only [e,E]; ring
  have hRawI (u : I) : Integrable (fun p : (Ω × (Fin n → UnitTorusCandidate)) × ℝ ↦
      physicalFrozenNonlinearPairing hm hr₀ hα U.operator (fun p ↦ ψ p.1 p.2) (S u) p.2 p.1) (μ.prod ν) := by
    have h : Integrable (F u) (μ.prod ν) := (hFinite u 1 one_pos).1
    apply (h.const_mul (scale u)).congr
    exact ae_of_all _ fun p ↦ mul_div_cancel₀ _ (hScale u).ne'
  have hZ : (fun p ↦ ∑ u, centeredKernelStatistic μ (raw u) p) =ᵐ[μ] Z := by
    obtain ⟨hDis,hCover⟩ := unitCoarseGrid_partition hN₀
    exact ae_sum_centered_physicalFrozenNonlinearPairing_eq_full hm hr₀ hα hα' hab U.operator ψ S hS hDis hCover hRawI
  have hEvt : {p | palette*s+E < |∑ u, centeredKernelStatistic μ (raw u) p|} =ᵐ[μ]
      {p | palette*s+E < |Z p|} := by
    filter_upwards [hZ] with p hp
    change (palette*s+E < |∑ u, centeredKernelStatistic μ (raw u) p|) = (palette*s+E < |Z p|)
    rw [show (∑ u, centeredKernelStatistic μ (raw u) p) = Z p from hp]
  have hResult := measure_centeredKernelGrid_abs_gt_le (μ := μ) (q := qRel) (div_pos hρmax hr) hT hD hDT
    (show 0 < (3:ℝ)^6 by positivity) hτ he colour w hw (fun u ↦ coarseMeshWeight_le N r u) raw X' hX' hXInd
    (fun u ↦ (hRegion u).1) (fun u ↦ (hRegion u).2.1)
    (fun u k ↦ ((hRegion u).2.2 k).1) (fun u k ↦ ((hRegion u).2.2 k).2)
  rw [← measureReal_congr hEvt]
  simpa only [Fintype.card_fin,V,s,Pal,palette,hE] using hResult

end FixedMass
