import FixedMass.PhysicalMarkedFlowDyadicCells
import FixedMass.RareMarkedRegionalConcentration

/-! Regional conditional expectations of the physical marked flow
with the separate bounded and Gaussian parts of the moment estimate. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass Topology BigOperators

noncomputable section
namespace FixedMass

local instance physicalMarkedFlowRareRegionalUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 3000 in
theorem exists_regional_physicalMarkedFlow_rare_cells
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) :
    ∃ B γ D : ℝ, 0 < B ∧ 0 < γ ∧ 0 ≤ D ∧ ∀ {N n : ℕ}, 0 < N →
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r ρ L z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)] [Fact (0 < (1 : ℝ)/r)]
      (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ),
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ρ ≤ r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let V := fun p ↦ effectivePotential K (U.operator p)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {H n₀ : ℝ}, 0 < H → 1 ≤ n₀ →
      (∀ x y, ‖ψ (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      let I := Fin 4 → Fin N
      let w (i : I) := H*(ρ/r)^4*coarseMeshWeight N r i
      let raw (i : I) := physicalMarkedFlowCellPairing hm hρ hα U ψ (unitCoarseGridSource N i)
      let X (i : I) (ω : Ω × (Fin n → UnitTorusCandidate)) := raw i ω/w i
      ∃ (K : ℕ) (colour : I → Fin K) (Y : I → Ω × (Fin n → UnitTorusCandidate) → ℝ),
        (K:ℝ) ≤ D*(n₀^4) ∧ (∀ i, Measurable (Y i)) ∧
        (∀ k, iIndepFun (fun i : {i // colour i = k} => Y i.1) μ) ∧
        (∀ i, (∫ ω,X i ω ∂μ) = ∫ ω,Y i ω ∂μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, |X i ω-Y i ω| ≤ B*Real.exp (-(γ*n₀))) ∧
        (∀ i (p : ℕ), 0 < p → eLpNorm (Y i) p μ ≤ ENNReal.ofReal (B*z₀+(B/Real.sqrt L)*Real.sqrt p)) ∧
        (∀ i, Integrable (X i) μ) := by
  obtain ⟨B₀,γ₀,hB₀,hγ₀,hRegion⟩ := exists_regionalPhysicalMarkedFlowCellAverage_error_and_moments (P := P) hm hδ hα hα'
  obtain ⟨B₁,C₁,hB₁,hC₁,hMom⟩ := exists_integral_screened_physicalMarkedFlowCellPairing_pow_le hm hδ hα hα' hc hA hz₁
  let k := 32*Real.pi
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  let D := (8*(k+T)+3)^4
  let B := B₀+B₁+B₁*C₁+1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,γ₀*k,D,hB,mul_pos hγ₀ hk,by dsimp only [D]; positivity,?_⟩
  intro N n hN φ W Binit ε r ρ L z₀ _ _ hBinit hε hr hρ hL hz₀ hzUpper hρr hHalf hπ hTime
    hNlo hNhi strength C₀ q hReach μ U hGap ht K V hTail ψ H n₀ hH hn₀ hψ I scale raw X
  let centre := unitCoarseGridCentre N
  let cell := unitCoarseGridSource N
  let R := k*n₀*ρ
  let M := R+screeningScheduleInputReach q
  let E (u : I) := Metric.closedBall (centre u) M
  let A (u : I) := Metric.closedBall (centre u) (M+ε*φ.radius)
  let marks (u : I) (_ : Fin n) := E u
  let qRel := ρ/r
  have hqRel : 0 < qRel := div_pos hρ hr
  let w := coarseMeshWeight N r
  have hw (u : I) : 0 < w u := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  have hScale (u : I) : 0 < scale u := mul_pos (mul_pos hH (pow_pos hqRel 4)) (hw u)
  have hM : 0 ≤ M := add_nonneg (by dsimp only [R]; positivity) (Finset.sum_nonneg fun i _ => (q i).inputReach_nonneg)
  have hRad : ρ ≤ R/(32*Real.pi) := by
    rw [show R/(32*Real.pi) = n₀*ρ by dsimp only [R,k]; field_simp [Real.pi_ne_zero]; ring]
    exact le_mul_of_one_le_left hρ.le hn₀
  letI (u : I) : Nonempty (E u) := ⟨⟨centre u,Metric.mem_closedBall_self hM⟩⟩
  let input (u : I) := screeningRegionalInput φ W hε (E u) (A u)
    Metric.isClosed_closedBall.measurableSet (marks u)
  let F (u : I) := regionalPhysicalMarkedFlowCellAverage φ W hm hBinit hε hα hρ strength C₀ L q
    (E u) (A u) Metric.isClosed_closedBall.measurableSet (marks u)
    (fun _ => Metric.isClosed_closedBall.measurableSet) ψ (cell u) (scale u)
  let Y (u : I) := F u ∘ input u
  have hXm (u : I) : Measurable (X u) := (measurable_physicalMarkedFlowCellPairing hm hρ hα U ψ (cell u)).div_const _
  have hF (u : I) : Measurable (F u) := measurable_regionalPhysicalMarkedFlowCellAverage
    φ W hm hBinit hε hα hρ strength C₀ L q (E u) (A u) Metric.isClosed_closedBall.measurableSet
    (marks u) (fun _ => Metric.isClosed_closedBall.measurableSet) ψ (cell u) (scale u)
  have hY (u : I) : Measurable (Y u) := (hF u).comp
    (measurable_screeningRegionalInput φ W hε (E u) (A u) Metric.isClosed_closedBall.measurableSet
      (marks u) (fun _ => Metric.isClosed_closedBall.measurableSet))
  have hS (u : I) : MeasurableSet (cell u) := measurableSet_unitCoarseGridSource N u
  have hSub (u : I) : cell u ⊆ Metric.closedBall (centre u) (ρ/2) :=
    (unitCoarseGridSource_subset_ball hN u).trans (Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_right hNhi (by norm_num)))
  have hVol (u : I) : (volume : Measure UnitTorus).real (cell u) ≤ ρ^4 := by
    have h := unitTorus_measureReal_closedBall_le (centre u) (show 0 ≤ ρ/2 by positivity)
    exact (measureReal_mono (hSub u)).trans (by simpa only [show 2*(ρ/2)=ρ by ring] using h)
  have hWeight (u : I) (x : UnitTorus) (hx : x ∈ cell u) (y : UnitTorus) :
      ‖ψ (x,y)‖ ≤ H/r^4*w u :=
    (hψ x y).trans (mul_le_mul_of_nonneg_left
      (coarsePolynomialWeight_le_coarseMeshWeight hN hr (hNhi.trans hρr) u hx) (by positivity))
  have hRaw (u : I) (p : ℕ) : Integrable (fun ω => |X u ω|^p) μ ∧
      (∫ ω,|X u ω|^p ∂μ) ≤ (B₁*(z₀+C₁*Real.sqrt p/Real.sqrt L))^p := by
    obtain ⟨hI,hLe⟩ := hMom μ hL hz₀ hzUpper hρ hr hHalf hπ hTime U hGap hTail ψ (cell u)
      (hS u) (hVol u) hH.le (hw u) (hWeight u) p
    let X₁ (ω : Ω × (Fin n → UnitTorusCandidate)) := raw u ω/(qRel^4*w u)
    have hEq (ω) : |X u ω|^p = (H⁻¹)^p*|X₁ ω|^p := by
      have h : X u ω = H⁻¹*X₁ ω := by
        dsimp only [X,X₁,scale,qRel,w]
        rw [mul_assoc, mul_comm H ((ρ/r)^4*coarseMeshWeight N r u), ← div_div,
          div_eq_mul_inv _ H, mul_comm (H⁻¹)]
      rw [h,abs_mul,abs_of_nonneg (inv_nonneg.mpr hH.le),mul_pow]
    have hIE := (hI.const_mul ((H⁻¹)^p)).congr (.of_forall fun ω => (hEq ω).symm)
    refine ⟨hIE,?_⟩
    simp_rw [hEq,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hLe (pow_nonneg (inv_nonneg.mpr hH.le) _)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp [hH.ne'] <;> ring
  have hXI (u : I) : Integrable (X u) μ :=
    (integrable_norm_iff (hXm u).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs,pow_one] using (hRaw u 1).1)
  have hReg (u : I) : (∫ ω,Y u ω ∂μ) = ∫ ω,X u ω ∂μ ∧
      (∀ᵐ ω ∂μ, |X u ω-Y u ω| ≤ B₀*Real.exp (-((γ₀*k)*n₀))) ∧
      ∀ p : ℕ, Integrable (fun ω => |Y u ω|^p) μ ∧
        (∫ ω,|Y u ω|^p ∂μ) ≤ (B₁*(z₀+C₁*Real.sqrt p/Real.sqrt L))^p := by
    obtain ⟨hM,hLoc,hP⟩ := hRegion φ W hBinit hε hρ hHalf hπ hTime hRad strength C₀ L q (centre u)
      (le_refl M) (A u) Metric.isClosed_closedBall.measurableSet Subset.rfl (marks u)
      (fun _ => Metric.isClosed_closedBall.measurableSet) (fun i => Metric.closedBall_subset_closedBall
        (add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) _)) hGap ψ (cell u) (hS u) (hSub u)
      (mul_nonneg (div_nonneg hH.le (pow_nonneg hr.le 4)) (hw u).le) (hScale u) (hWeight u) (hXI u)
    have hExp : (H/r^4*w u)*B₀*ρ^4*Real.exp (-γ₀*(R/ρ))/scale u = B₀*Real.exp (-((γ₀*k)*n₀)) := by
      have hR : (-γ₀)*(R/ρ) = -(γ₀*k*n₀) := by dsimp only [R]; field_simp [hρ.ne']; ring
      rw [hR]
      have hFactor : (H/r^4*w u)*ρ^4 = scale u := by
        dsimp only [scale,qRel]
        rw [div_pow]
        ring
      calc
        _ = (B₀*Real.exp (-(γ₀*k*n₀)))*((H/r^4*w u)*ρ^4)/scale u := by ring
        _ = _ := by rw [hFactor,mul_div_cancel_right₀ _ (hScale u).ne']
    rw [hExp] at hLoc
    exact ⟨hM,hLoc,fun t => ⟨(hP t (hRaw u t).1).1,((hP t (hRaw u t).1).2).trans (hRaw u t).2⟩⟩
  let Mplus := M+ε*φ.radius
  let b := ⌈2*(N:ℝ)*Mplus⌉₊
  have hMplus : 0 ≤ Mplus := add_nonneg hM (mul_nonneg hε.le φ.radius_nonneg)
  have hPal : 2*Mplus ≤ (b:ℝ)/(N:ℝ) ∧ (((2*b+1)^4:ℕ):ℝ) ≤ D*n₀^4 := by
    apply nonlinear_logPalette_ceil_bounds hN hρ hMplus hk.le hT hn₀ hNlo
    dsimp only [Mplus,M,R]
    linarith only [hReach,add_mul (k*n₀) T ρ]
  have hViews := exists_iIndepFun_physicalMeshInput_grouped_colour hN b hε φ W L q hPal.1
    (fun u (_ : Bool) => E u) (fun u _ => A u) (fun _ _ => Metric.isClosed_closedBall.measurableSet)
    (fun _ _ => Subset.rfl) (fun u _ => marks u) (fun _ _ _ => Metric.isClosed_closedBall.measurableSet)
    (fun u _ _ => Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg)))
  obtain ⟨colour,hViewInd⟩ := hViews
  have hInd (j : Fin ((2*b+1)^4)) : iIndepFun (fun u : {u // colour u = j} => Y u.1) μ := by
    have h := (hViewInd j).comp
      (fun (u : {u // colour u = j}) (f : Bool → ScreeningRegionalInput n) => F u.1 (f true))
      (fun u => (hF u.1).comp (measurable_pi_apply true))
    exact h
  have hB₀B : B₀ ≤ B := by dsimp only [B]; linarith only [hB₁,mul_nonneg hB₁ hC₁.le]
  have hB₁B : B₁ ≤ B := by dsimp only [B]; linarith only [hB₀,mul_nonneg hB₁ hC₁.le]
  have hCB : B₁*C₁ ≤ B := by dsimp only [B]; linarith only [hB₀,hB₁]
  refine ⟨(2*b+1)^4,colour,Y,hPal.2,hY,hInd,fun u => (hReg u).1.symm,?_,?_,hXI⟩
  · intro u
    exact (hReg u).2.1.mono fun ω hω => hω.trans (mul_le_mul_of_nonneg_right hB₀B (Real.exp_nonneg _))
  · intro u p hp
    let a := B₁*(z₀+C₁*Real.sqrt p/Real.sqrt L)
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hAbs : eLpNorm (fun ω => |Y u ω|) p μ = eLpNorm (Y u) p μ := by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm (p := (p:ℝ≥0∞)) (μ := μ) (Y u))
    rw [← hAbs]
    refine ((eLpNorm_nonneg_nat_le_iff μ (fun ω => abs_nonneg (Y u ω)) ha hp ((hReg u).2.2 p).1).2
      ((hReg u).2.2 p).2).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      a = B₁*z₀+(B₁*C₁)*(Real.sqrt p/Real.sqrt L) := by dsimp only [a]; ring
      _ ≤ B*z₀+B*(Real.sqrt p/Real.sqrt L) := add_le_add (mul_le_mul_of_nonneg_right hB₁B hz₀)
        (mul_le_mul_of_nonneg_right hCB (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = _ := by ring

end FixedMass
