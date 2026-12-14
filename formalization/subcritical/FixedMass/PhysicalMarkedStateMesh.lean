import FixedMass.PhysicalMarkedStateRegional
import FixedMass.PhysicalMarkedGroupedMesh
import FixedMass.PhysicalNonlinearMeshRates
import FixedMass.RareMarkedRegionalRate

/-! A logarithmic regional partition for the deterministic marked
starting cells in §6, with the original sample retained. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMarkedStateMeshUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem exists_regional_physicalMarkedState_cells
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hT : 0 ≤ T) :
    ∃ B γ D : ℝ, 0 < B ∧ 0 < γ ∧ 0 ≤ D ∧ ∀ {N n : ℕ}, 0 < N →
      ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r ρ L : ℝ} [Fact (0 < (1:ℝ)/ρ)] [Fact (0 < (1:ℝ)/r)]
      (hBinit : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hρ : 0 < ρ),
      ρ ≤ r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ/2 ≤ 1/(N:ℝ) → 1/(N:ℝ) ≤ ρ →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), screeningScheduleInputReach q+ε*φ.radius ≤ T*ρ →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBinit strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {H n₀ : ℝ}, 0 < H → 1 ≤ n₀ →
      (∀ x y, ‖ψ (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      let I := Fin 4 → Fin N
      let w (i : I) := H*(ρ/r)^4*coarseMeshWeight N r i
      let raw (i : I) := physicalMarkedStateCellPairing hm hρ hα U ψ (unitCoarseGridSource N i)
      let X (i : I) (ω : Ω × (Fin n → UnitTorusCandidate)) := raw i ω/w i
      ∃ (K : ℕ) (colour : I → Fin K) (Y : I → Ω × (Fin n → UnitTorusCandidate) → ℝ),
        (K:ℝ) ≤ D*n₀^4 ∧ (∀ i, Measurable (Y i)) ∧
        (∀ k, iIndepFun (fun i : {i // colour i = k} => Y i.1) μ) ∧
        (∀ i, (∫ ω,X i ω ∂μ) = ∫ ω,Y i ω ∂μ) ∧
        (∀ i, ∀ᵐ ω ∂μ, |X i ω-Y i ω| ≤ B*Real.exp (-(γ*n₀))) ∧
        (∀ i, ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ B) ∧ (∀ i, Integrable (X i) μ) := by
  obtain ⟨B₀,γ₀,hB₀,hγ₀,hRegion⟩ := exists_regionalPhysicalMarkedStateCellAverage_error_and_moments
    (P := P) hm hδ hα
  obtain ⟨B₁,hB₁,hAbs⟩ := exists_abs_physicalMarkedStateCellPairing_le hm hδ hα
  let k := 32*Real.pi
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  let B := B₀+B₁+1
  let D := (8*(k+T)+3)^4
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,γ₀*k,D,hB,mul_pos hγ₀ hk,by positivity,?_⟩
  intro N n hN φ W Binit ε r ρ L _ _ hBinit hε hr hρ hρr hHalf hπ hTime hNlo hNhi
    strength C₀ q hReach μ U hGap ψ H n₀ hH hn₀ hψ I scale raw X
  let centre := unitCoarseGridCentre N
  let cell := unitCoarseGridSource N
  let R := k*n₀*ρ
  let M := R+screeningScheduleInputReach q
  let Mplus := M+ε*φ.radius
  let E (u : I) := Metric.closedBall (centre u) M
  let A (u : I) := Metric.closedBall (centre u) Mplus
  let marks (u : I) (_ : Fin n) := E u
  let w := coarseMeshWeight N r
  have hr₁ : ρ ≤ 1 := hHalf.trans (by norm_num)
  have hw (u : I) : 0 < w u := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  have hScale (u : I) : 0 < scale u := mul_pos (mul_pos hH (pow_pos (div_pos hρ hr) 4)) (hw u)
  have hM : 0 ≤ M :=
    add_nonneg (by dsimp only [R]; positivity) (Finset.sum_nonneg fun i _ => (q i).inputReach_nonneg)
  have hRad : ρ ≤ R/(32*Real.pi) := by
    dsimp only [R,k]
    rw [show (32*Real.pi*n₀*ρ)/(32*Real.pi) = n₀*ρ by field_simp [Real.pi_ne_zero]; ring]
    exact le_mul_of_one_le_left hρ.le hn₀
  have hMplus : 0 ≤ Mplus := add_nonneg hM (mul_nonneg hε.le φ.radius_nonneg)
  letI (u : I) : Nonempty (E u) := ⟨⟨centre u,Metric.mem_closedBall_self hM⟩⟩
  let input (u : I) := screeningRegionalInput φ W hε (E u) (A u)
    Metric.isClosed_closedBall.measurableSet (marks u)
  let F (u : I) := regionalPhysicalMarkedStateCellAverage φ W hm hBinit hε hα hρ strength C₀ L q
    (E u) (A u) Metric.isClosed_closedBall.measurableSet (marks u)
    (fun _ => Metric.isClosed_closedBall.measurableSet) ψ (cell u) (scale u)
  let Y (u : I) := F u ∘ input u
  have hF (u : I) : Measurable (F u) := measurable_regionalPhysicalMarkedStateCellAverage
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
  have hWeight₀ (u : I) : 0 ≤ H/r^4*w u := mul_nonneg (div_nonneg hH.le (by positivity)) (hw u).le
  have hFactor (u : I) : (H/r^4*w u)*ρ^4 = scale u := by
    dsimp only [scale,w]
    rw [div_pow]
    ring
  have hRaw (u : I) : ∀ᵐ ω ∂μ, |X u ω| ≤ B₁ := by
    filter_upwards [hGap] with ω hω
    have h := hAbs hρ hr₁ hπ hTime U ω hω ψ (cell u) (hS u) (hVol u) (hWeight₀ u) (hWeight u)
    rw [show (H/r^4*w u)*B₁*ρ^4 = B₁*scale u by rw [← hFactor]; ring] at h
    change |raw u ω/scale u| ≤ B₁
    rw [abs_div,abs_of_pos (hScale u)]
    exact (div_le_iff₀ (hScale u)).mpr h
  have hXI (u : I) : Integrable (X u) μ :=
    (integrable_const B₁).mono' ((measurable_physicalMarkedStateCellPairing hm hρ hα U ψ (cell u)).div_const _).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hRaw u)
  have hReg (u : I) : ((∫ ω,Y u ω ∂μ) = ∫ ω,X u ω ∂μ) ∧
      (∀ᵐ ω ∂μ, |X u ω-Y u ω| ≤ B₀*Real.exp (-((γ₀*k)*n₀))) := by
    obtain ⟨hMean,hLoc,_⟩ := hRegion φ W hBinit hε hρ hr₁ hπ hTime hRad strength C₀ L q (centre u)
      (le_refl M) (A u) Metric.isClosed_closedBall.measurableSet Subset.rfl (marks u)
      (fun _ => Metric.isClosed_closedBall.measurableSet) (fun i => Metric.closedBall_subset_closedBall
        (add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) _)) hGap ψ (cell u) (hS u) (hSub u)
      (hWeight₀ u) (hScale u) (hWeight u) (hXI u)
    have hErr : (H/r^4*w u)*B₀*ρ^4*Real.exp (-γ₀*(R/ρ))/scale u = B₀*Real.exp (-((γ₀*k)*n₀)) := by
      have hR : (-γ₀)*(R/ρ) = -(γ₀*k*n₀) := by dsimp only [R]; field_simp [hρ.ne']; ring
      rw [hR]
      calc
        _ = (B₀*Real.exp (-(γ₀*k*n₀)))*((H/r^4*w u)*ρ^4)/scale u := by ring
        _ = _ := by rw [hFactor,mul_div_cancel_right₀ _ (hScale u).ne']
    rw [hErr] at hLoc
    exact ⟨hMean,hLoc⟩
  let b := ⌈2*(N:ℝ)*Mplus⌉₊
  have hPal : 2*Mplus ≤ (b:ℝ)/(N:ℝ) ∧ (((2*b+1)^4:ℕ):ℝ) ≤ D*n₀^4 := by
    apply nonlinear_logPalette_ceil_bounds hN hρ hMplus hk.le hT hn₀ hNlo
    dsimp only [Mplus,M,R]
    linarith only [hReach,add_mul (k*n₀) T ρ]
  obtain ⟨colour,hViewInd⟩ := exists_iIndepFun_physicalMeshInput_grouped_colour hN b hε φ W L q hPal.1
    (fun u (_ : Bool) => E u) (fun u _ => A u) (fun _ _ => Metric.isClosed_closedBall.measurableSet)
    (fun _ _ => Subset.rfl) (fun u _ => marks u) (fun _ _ _ => Metric.isClosed_closedBall.measurableSet)
    (fun u _ _ => Metric.closedBall_subset_closedBall (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg)))
  have hInd (j : Fin ((2*b+1)^4)) : iIndepFun (fun u : {u // colour u = j} => Y u.1) μ :=
    (hViewInd j).comp
      (fun (u : {u // colour u = j}) (f : Bool → ScreeningRegionalInput n) => F u.1 (f true))
      (fun u => (hF u.1).comp (measurable_pi_apply true))
  refine ⟨(2*b+1)^4,colour,Y,hPal.2,hY,hInd,fun u => (hReg u).1.symm,?_,?_,hXI⟩
  · intro u
    refine (hReg u).2.mono fun ω hω => hω.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    dsimp only [B]
    linarith only [hB₁]
  · intro u
    filter_upwards [hRaw u,(hReg u).2] with ω hω hNear
    have hExp : Real.exp (-((γ₀*k)*n₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hNear' := hNear.trans (mul_le_of_le_one_right hB₀ hExp)
    rw [Real.norm_eq_abs,show Y u ω = (Y u ω-X u ω)+X u ω by ring]
    exact (abs_add_le ..).trans ((add_le_add (by simpa only [abs_sub_comm] using hNear') hω).trans
      (le_add_of_nonneg_right zero_le_one))

end FixedMass
