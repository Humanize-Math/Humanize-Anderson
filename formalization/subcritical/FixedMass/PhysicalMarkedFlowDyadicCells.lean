import FixedMass.PhysicalMarkedFlowRegional
import FixedMass.PhysicalMarkedFlowMoments
import FixedMass.PhysicalMarkedGroupedMesh
import FixedMass.PhysicalNonlinearMeshRates
import FixedMass.RareMarkedWeightedDyadic

/-! The genuine physical marked flow, tested against a polynomially
localized kernel, has the full fourth-root-volume gain after centering. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass Topology BigOperators

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3000 in
theorem exists_eLpNorm_physicalMarkedFlow_centered_cells
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {N n : ℕ}, 0 < N →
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
      ∀ {p : ℕ}, 0 < p →
      let raw (i : Fin 4 → Fin N) := physicalMarkedFlowCellPairing hm hρ hα U ψ (unitCoarseGridSource N i)
      let Z := centeredWeightedCellSum μ (fun _ => 1) raw
      eLpNorm Z p μ ≤ ENNReal.ofReal (B*H*(ρ/r)^2*Real.sqrt p*
        ((1+n₀)^4*(z₀+1/Real.sqrt L)+Real.exp (-(γ*n₀)))) := by
  obtain ⟨B₀,γ₀,hB₀,hγ₀,hRegion⟩ := exists_regionalPhysicalMarkedFlowCellAverage_error_and_moments (P := P) hm hδ hα hα'
  obtain ⟨B₁,C₁,hB₁,hC₁,hMom⟩ := exists_integral_screened_physicalMarkedFlowCellPairing_pow_le hm hδ hα hα' hc hA hz₁
  obtain ⟨D₀,hD₀,hMesh⟩ := exists_coarseMeshWeight_scaled_sums_le
  let k := 32*Real.pi
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨D₁,hD₁,hDyadic⟩ := exists_eLpNorm_marked_weighted_dyadic_cells (mul_pos hγ₀ hk)
  let D := (8*(k+T)+3)^4
  let S₀ := Real.sqrt ((3:ℝ)^6*D₀+1)
  have hS₀ : 0 < S₀ := Real.sqrt_pos.2 (by positivity)
  let M₀ := (B₁+1)*max C₁ 1
  have hM₀ : 0 < M₀ := mul_pos (by positivity) (zero_lt_one.trans_le (le_max_right _ _))
  let C := max M₀ (B₀+1)
  let B := D₁*D*S₀*C
  refine ⟨B,γ₀*k/2,by dsimp only [B,D,C]; positivity,by positivity,?_⟩
  intro N n hN φ W Binit ε r ρ L z₀ _ _ hBinit hε hr hρ hL hz₀ hzUpper hρr hHalf hπ hTime
    hNlo hNhi strength C₀ q hReach μ U hGap ht K V hTail ψ H n₀ hH hn₀ hψ p hp raw Z
  let I := Fin 4 → Fin N
  let centre := unitCoarseGridCentre N
  let cell := unitCoarseGridSource N
  let z k := (2:ℝ)^k*n₀
  let R (l : ℕ) := k*z l*ρ
  let M (l : ℕ) := R l+screeningScheduleInputReach q
  let E (l : ℕ) (u : I) := Metric.closedBall (centre u) (M l)
  let A (l : ℕ) (u : I) := Metric.closedBall (centre u) (M l+ε*φ.radius)
  let marks (l : ℕ) (u : I) (_ : Fin n) := E l u
  let qRel := ρ/r
  have hqRel : 0 < qRel := div_pos hρ hr
  let w := coarseMeshWeight N r
  let scale (u : I) := H*qRel^4*w u
  have hw (u : I) : 0 < w u := by dsimp only [w,coarseMeshWeight,coarsePolynomialWeight]; positivity
  have hScale (u : I) : 0 < scale u := mul_pos (mul_pos hH (pow_pos hqRel 4)) (hw u)
  have hz (l : ℕ) : 1 ≤ z l := by
    refine hn₀.trans ?_
    dsimp only [z]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (zero_le_one.trans hn₀)
  have hM (l : ℕ) : 0 ≤ M l :=
    add_nonneg (by dsimp only [R]; positivity) (Finset.sum_nonneg fun i _ => (q i).inputReach_nonneg)
  have hRad (l : ℕ) : ρ ≤ R l/(32*Real.pi) := by
    dsimp only [R,k]
    rw [show (32*Real.pi*z l*ρ)/(32*Real.pi) = z l*ρ by field_simp [Real.pi_ne_zero]; ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hz l) hρ.le
  letI (l : ℕ) (u : I) : Nonempty (E l u) := ⟨⟨centre u,Metric.mem_closedBall_self (hM l)⟩⟩
  let input (l : ℕ) (u : I) := screeningRegionalInput φ W hε (E l u) (A l u)
    Metric.isClosed_closedBall.measurableSet (marks l u)
  let G (l : ℕ) (u : I) := regionalPhysicalMarkedFlowCellAverage φ W hm hBinit hε hα hρ strength C₀ L q
    (E l u) (A l u) Metric.isClosed_closedBall.measurableSet (marks l u)
    (fun _ => Metric.isClosed_closedBall.measurableSet) ψ (cell u) (scale u)
  let Y (l : ℕ) (u : I) := G l u ∘ input l u
  let X (u : I) (ω : Ω × (Fin n → UnitTorusCandidate)) := raw u ω/scale u
  have hXm (u : I) : Measurable (X u) := (measurable_physicalMarkedFlowCellPairing hm hρ hα U ψ (cell u)).div_const _
  have hG (l : ℕ) (u : I) : Measurable (G l u) := measurable_regionalPhysicalMarkedFlowCellAverage
    φ W hm hBinit hε hα hρ strength C₀ L q (E l u) (A l u) Metric.isClosed_closedBall.measurableSet
    (marks l u) (fun _ => Metric.isClosed_closedBall.measurableSet) ψ (cell u) (scale u)
  have hY (l : ℕ) (u : I) : Measurable (Y l u) := (hG l u).comp
    (measurable_screeningRegionalInput φ W hε (E l u) (A l u) Metric.isClosed_closedBall.measurableSet
      (marks l u) (fun _ => Metric.isClosed_closedBall.measurableSet))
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
  let g := z₀+1/Real.sqrt L
  have hg : 0 < g := add_pos_of_nonneg_of_pos hz₀ (div_pos one_pos (Real.sqrt_pos.2 hL))
  have hRaw (u : I) (t : ℕ) : Integrable (fun p => |X u p|^t) μ ∧
      (∫ p, |X u p|^t ∂μ) ≤ (B₁*(z₀+C₁*Real.sqrt t/Real.sqrt L))^t := by
    obtain ⟨hI,hLe⟩ := hMom μ hL hz₀ hzUpper hρ hr hHalf hπ hTime U hGap hTail ψ (cell u)
      (hS u) (hVol u) hH.le (hw u) (hWeight u) t
    let X₁ (p : Ω × (Fin n → UnitTorusCandidate)) := raw u p/(qRel^4*w u)
    have hEq (p : Ω × (Fin n → UnitTorusCandidate)) : |X u p|^t = (H⁻¹)^t*|X₁ p|^t := by
      have h : X u p = H⁻¹*X₁ p := by
        dsimp only [X,X₁,scale]
        rw [mul_assoc, mul_comm H (qRel^4*w u), ← div_div, div_eq_mul_inv _ H, mul_comm (H⁻¹)]
      rw [h,abs_mul,abs_of_nonneg (inv_nonneg.mpr hH.le),mul_pow]
    have hIE := (hI.const_mul ((H⁻¹)^t)).congr (.of_forall fun p => (hEq p).symm)
    refine ⟨hIE,?_⟩
    simp_rw [hEq,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hLe (pow_nonneg (inv_nonneg.mpr hH.le) _)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp [hH.ne'] <;> ring
  have hXI (u : I) : Integrable (X u) μ :=
    (integrable_norm_iff (hXm u).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs,pow_one] using (hRaw u 1).1)
  have hReg (l : ℕ) (u : I) : (∫ p,Y l u p ∂μ) = ∫ p,X u p ∂μ ∧
      (∀ᵐ p ∂μ, |X u p-Y l u p| ≤ B₀*Real.exp (-((γ₀*k)*z l))) ∧
      ∀ t : ℕ, Integrable (fun p => |Y l u p|^t) μ ∧
        (∫ p,|Y l u p|^t ∂μ) ≤ (B₁*(z₀+C₁*Real.sqrt t/Real.sqrt L))^t := by
    obtain ⟨hM,hL,hP⟩ := hRegion φ W hBinit hε hρ hHalf hπ hTime (hRad l) strength C₀ L q (centre u)
      (le_refl (M l)) (A l u) Metric.isClosed_closedBall.measurableSet Subset.rfl (marks l u)
      (fun _ => Metric.isClosed_closedBall.measurableSet) (fun i => Metric.closedBall_subset_closedBall
        (add_le_add_left (screeningScheduleCentreReach_le_inputReach q i) _)) hGap ψ (cell u) (hS u) (hSub u)
      (mul_nonneg (div_nonneg hH.le (pow_nonneg hr.le 4)) (hw u).le) (hScale u) (hWeight u) (hXI u)
    have hExp : (H/r^4*w u)*B₀*ρ^4*Real.exp (-γ₀*(R l/ρ))/scale u =
        B₀*Real.exp (-((γ₀*k)*z l)) := by
      have hR : (-γ₀)*(R l/ρ) = -(γ₀*k*z l) := by dsimp only [R]; field_simp [hρ.ne']; ring
      rw [hR]
      dsimp only [scale,qRel]
      field_simp [hr.ne',hρ.ne',hH.ne',(hw u).ne'] <;> ring
    rw [hExp] at hL
    exact ⟨hM,hL,fun t => ⟨(hP t (hRaw u t).1).1,((hP t (hRaw u t).1).2).trans (hRaw u t).2⟩⟩
  have hYI (l : ℕ) (u : I) : Integrable (Y l u) μ :=
    (integrable_norm_iff (hY l u).aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs,pow_one] using ((hReg l u).2.2 1).1)
  have hYM (u : I) (t : ℕ) (ht₀ : 0 < t) : eLpNorm (Y 0 u) t μ ≤ ENNReal.ofReal ((M₀*g)*Real.sqrt t) := by
    let b := B₁*(z₀+C₁*Real.sqrt t/Real.sqrt L)
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hAbs : eLpNorm (fun ω => |Y 0 u ω|) t μ = eLpNorm (Y 0 u) t μ := by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm (p := (t:ℝ≥0∞)) (μ := μ) (Y 0 u))
    rw [← hAbs]
    refine ((eLpNorm_nonneg_nat_le_iff μ (fun ω => abs_nonneg (Y 0 u ω)) hb ht₀ ((hReg 0 u).2.2 t).1).2
      ((hReg 0 u).2.2 t).2).trans (ENNReal.ofReal_le_ofReal ?_)
    have ht₁ : (1:ℝ) ≤ Real.sqrt t := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ (t:ℝ) by exact_mod_cast ht₀)
    calc
      b ≤ B₁*(z₀+max C₁ 1/Real.sqrt L)*Real.sqrt t := by
        dsimp only [b]
        have hz := mul_le_mul_of_nonneg_left ht₁ hz₀
        have hC := mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (show 0 ≤ Real.sqrt t/Real.sqrt L by positivity)
        calc
          _ = B₁*(z₀*1+C₁*(Real.sqrt t/Real.sqrt L)) := by ring
          _ ≤ B₁*(z₀*Real.sqrt t+max C₁ 1*(Real.sqrt t/Real.sqrt L)) :=
            mul_le_mul_of_nonneg_left (add_le_add hz hC) hB₁
          _ = _ := by ring
      _ ≤ M₀*g*Real.sqrt t := by
        dsimp only [M₀,g]
        have h := mul_le_mul (show B₁ ≤ B₁+1 by linarith) 
          (show z₀+max C₁ 1/Real.sqrt L ≤ max C₁ 1*(z₀+1/Real.sqrt L) by
            have hz := mul_le_mul_of_nonneg_right (le_max_right C₁ 1) hz₀
            rw [mul_add,mul_one_div]
            linarith only [hz]) (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq (by ring)
  let read (l : ℕ) (t : Bool) := if t then l else l-1
  have hZread (l : ℕ) (t : Bool) : z (read l t) ≤ z l := by
    apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) _) (by positivity)
    cases t <;> simp [read]
  have hRead (l : ℕ) (t : Bool) : M (read l t) ≤ M l := by
    dsimp only [M,R]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hZread l t) hk.le) hρ.le) _
  let Mplus (l : ℕ) := M l+ε*φ.radius
  let b (l : ℕ) := ⌈2*(N:ℝ)*Mplus l⌉₊
  have hMplus (l : ℕ) : 0 ≤ Mplus l := add_nonneg (hM l) (mul_nonneg hε.le φ.radius_nonneg)
  have hPal (l : ℕ) : 2*Mplus l ≤ (b l:ℝ)/(N:ℝ) ∧ (((2*b l+1)^4:ℕ):ℝ) ≤ D*(z l)^4 := by
    apply nonlinear_logPalette_ceil_bounds hN hρ (hMplus l) hk.le hT (hz l) hNlo
    dsimp only [Mplus,M,R]
    linarith only [hReach,add_mul (k*z l) T ρ]
  have hViews (l : ℕ) := exists_iIndepFun_physicalMeshInput_grouped_colour hN (b l) hε φ W L q (hPal l).1
    (fun u t => E (read l t) u) (fun u t => A (read l t) u) (fun _ _ => Metric.isClosed_closedBall.measurableSet)
    (fun u t => Metric.closedBall_subset_closedBall (add_le_add_right (hRead l t) _))
    (fun u t => marks (read l t) u) (fun _ _ _ => Metric.isClosed_closedBall.measurableSet)
    (fun u t _ => Metric.closedBall_subset_closedBall ((hRead l t).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg))))
  choose colour hViewInd using hViews
  have hInd₀ (j : Fin ((2*b 0+1)^4)) : iIndepFun (fun u : {u // colour 0 u = j} => Y 0 u.1) μ := by
    have h := (hViewInd 0 j).comp
      (fun (u : {u // colour 0 u = j}) (f : Bool → ScreeningRegionalInput n) => G 0 u.1 (f true))
      (fun u => (hG 0 u.1).comp (measurable_pi_apply true))
    exact h
  have hInd (l : ℕ) (j : Fin ((2*b (l+1)+1)^4)) :
      iIndepFun (fun u : {u // colour (l+1) u = j} => Y (l+1) u.1-Y l u.1) μ := by
    have h := (hViewInd (l+1) j).comp
      (fun (u : {u // colour (l+1) u = j}) (f : Bool → ScreeningRegionalInput n) =>
        G (l+1) u.1 (f true)-G l u.1 (f false))
      (fun u => ((hG (l+1) u.1).comp (measurable_pi_apply true)).sub ((hG l u.1).comp (measurable_pi_apply false)))
    exact h
  let S := H*qRel^2*S₀
  have hS₀' : 0 < S := by dsimp only [S]; positivity
  have hS₂ : (∑ i, (scale i)^2) ≤ S^2 := by
    have h := (hMesh hN hr hρ hρr hNlo hNhi).2
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ H^2*qRel^4 by positivity)
    have hSsq : S₀^2 = (3:ℝ)^6*D₀+1 := Real.sq_sqrt (by positivity)
    calc
      _ = (H^2*qRel^4)*(qRel^4*∑ i,w i^2) := by
        simp_rw [scale,mul_pow,← Finset.mul_sum]
        ring
      _ ≤ (H^2*qRel^4)*((3:ℝ)^6*D₀) := h₁
      _ ≤ S^2 := by
        dsimp only [S]
        rw [mul_pow,mul_pow,← pow_mul,hSsq]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1))
          (mul_nonneg (sq_nonneg H) (pow_nonneg hqRel.le 4))
  let Z' := centeredWeightedCellSum μ scale X
  have hZE : Z = Z' := by
    funext ω
    dsimp only [Z,Z',centeredWeightedCellSum]
    apply Finset.sum_congr rfl
    intro i _
    have hEq : scale i * X i ω = raw i ω := by dsimp only [X]; exact mul_div_cancel₀ _ (hScale i).ne'
    have hMean : scale i * (∫ p,X i p ∂μ) = ∫ p,raw i p ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun p => by dsimp only [X]; exact mul_div_cancel₀ _ (hScale i).ne')
    rw [one_mul,mul_sub,hEq,hMean]
  rw [hZE]
  have hBound := hDyadic (M := M₀*g) (S := S) (D := D) (A := B₀) (n₀ := n₀)
    (mul_pos hM₀ hg) hS₀' (by dsimp only [D]; positivity) hB₀ hn₀ scale hS₂ X Y hXm hY hYI
    (fun l i => (hReg l i).1) (fun l i => (hReg l i).2.1) hYM colour
    (fun l => ((by simpa only [Fintype.card_fin] using (hPal l).2 :
      (Fintype.card (Fin ((2*b l+1)^4)):ℝ) ≤ D*(z l)^4)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hz l))
          (le_add_of_nonneg_left zero_le_one) 4) (by dsimp only [D]; positivity))) hInd₀ hInd hp
  refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [B,S]
  have hLeft := mul_le_mul_of_nonneg_right (le_max_left M₀ (B₀+1)) (show 0 ≤ (1+n₀)^4*g by positivity)
  have hRight := mul_le_mul_of_nonneg_right (le_max_right M₀ (B₀+1)) (Real.exp_nonneg (-(γ₀*k/2*n₀)))
  have hExp : -(γ₀*k*n₀/2) = -(γ₀*k/2*n₀) := by ring
  rw [hExp]
  have := mul_le_mul_of_nonneg_left (add_le_add hLeft hRight)
    (show 0 ≤ D₁*D*(H*qRel^2*S₀)*Real.sqrt p by positivity)
  nlinarith only [this]

end FixedMass
