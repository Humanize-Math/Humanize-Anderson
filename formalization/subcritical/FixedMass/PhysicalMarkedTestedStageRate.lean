import FixedMass.PhysicalMarkedTestedStageBlock
import FixedMass.PhysicalMarkedTestedIntervalRate
import FixedMass.PhysicalMarkedJumpMeshRate
import FixedMass.PhysicalCoupledGeometricPrefix

/-! The quantitative marked block tail on the full physical schedule,
including the clock interval and its next genuine modification. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedTestedStageRateUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem markedBlock_gap_congr_radius {m δ r r' : ℝ} (hm : 0 < m)
    (hr : 0 < r) (hr' : 0 < r') (hrEq : r = r') (A : UnitTorusOperator) :
    physicalScreeningGapAt m hm hr δ A → physicalScreeningGapAt m hm hr' δ A := by
  subst r'
  exact id

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 3500 in
theorem eventually_measure_physicalMarkedTestedStageBlock_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c A z₁ T c₀ J ℓ₀ B d : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hT : 0 ≤ T) (hc₀ : 0 < c₀) (hJ : 0 < J)
    (hℓ₀ : 0 ≤ ℓ₀) (hB : 16 ≤ B) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {I : Type*} [Fintype I] {N M : ℕ} (hM : 0 < M)
      (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r r₀ z₀ a b : ℝ} [Fact (0 < (1:ℝ)/r)]
      (hBi : 0 ≤ Binit) (hε : 0 < ε) (hr : 0 < r) (hr₀ : 0 < r₀)
      (hz₀ : 0 ≤ z₀) (hz : z₀ ≤ z₁) (hab : a ≤ b) (hSpan : b-a ≤ ℓ₀)
      (strength C₀ : ℝ) (q : Fin N → ScreeningRadius) (i : Fin N)
      (hRadius : r₀*Real.exp b = (q i).radius)
      (w : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
      (hs : ∀ l, α*cutoffTime r₀ b ≤ s l) (ht : ∀ l, α*cutoffTime r₀ b ≤ t l),
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hBi strength ε C₀ (φ.sample WN ε) (φ.measurable_sample WN ε)
      let q₀ := q ∘ Fin.castLE (Nat.le_of_lt i.isLt)
      let q₁ := physicalStagePrefix q i
      let μ₀ := physicalScreeningProductLaw P L q₀
      let μ₁ := physicalScreeningProductLaw P L q₁
      let V₀ := physicalScreeningOnProduct m hm U q₀
      let V₁ := physicalScreeningOnProduct m hm U q₁
      let U₀ := physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)
      let U₁ := physicalScreeningOnSchedulePrefix m hm U q i.isLt
      let ρ (v : ℝ) := r₀*Real.exp v
      let hρ (v : ℝ) := mul_pos hr₀ (Real.exp_pos v)
      let ψ (v : ℝ) := physicalResidualTensorTest w f k s t (α*cutoffTime r₀ v)
      let H₀ := physicalMixedHeatTensorFunctional w f k s t
        (fun l => (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs l))
        (fun l => (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht l))
      let S v := cutoffGreenLog m hm r₀ v
      let X p := H₀ (effectiveMarked (S b) (U₁.operator p))-H₀ (effectiveMarked (S a) (U₀.operator p))
      let Z := centeredKernelStatistic μ X
      (∀ v ∈ Icc a b, ρ v ≤ r ∧ ρ v ≤ 1/2 ∧ 2*Real.pi*ρ v ≤ 1 ∧ 4*(α*(ρ v)^2) ≤ 1 ∧
        screeningScheduleInputReach q₀+ε*φ.radius ≤ T*ρ v) →
      (ρ b)/2 ≤ 1/(M:ℝ) → 1/(M:ℝ) ≤ ρ b → c₀*L^(-(20:ℝ)) ≤ ρ b/r →
      screeningScheduleInputReach q₁+ε*φ.radius ≤ T*ρ b →
      (q i).width = B*(q i).radius → (q i).width ≤ 8 → 0 < (q i).delta →
      (∀ᵐ p ∂μ₀, ∀ v ∈ Icc a b, physicalScreeningGapAt m hm (hρ v) δ (V₀.operator p)) →
      (∀ᵐ p ∂μ₁, physicalScreeningGapAt m hm (hρ b) δ (V₁.operator p)) →
      (∀ v ∈ Icc a b, ∀ x : UnitTorus, ∀ z ∈ Icc z₀ z₁,
        μ₀ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hρ v))) (ρ v) z
          (effectivePotential (cutoffGreen m ((ρ v)^2) hm (pow_pos (hρ v) 2)) ∘ V₀.operator) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      (∀ x, μ₀ {p | screeningEnergy m hm (q i) V₀ p x < 5*(q i).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*L)))) →
      ∀ {H : ℝ}, 0 < H →
      (∀ v ∈ Icc a b, ∀ x y, ‖ψ v (x,y)‖ ≤ H/r^4*coarsePolynomialWeight r x) →
      let qRel := ρ b/r
      μ.real {p | C*H*(z₀+(1+|Real.log qRel|)^4*qRel^2+qRel^3) < |Z p|} ≤ 5*Real.exp (-(J*L)) := by
  obtain ⟨C₀',hC₀,hCont⟩ := eventually_measure_physicalMarkedTestedClockIncrement_rate (P := P)
    hm hδ hα hα' hc hA hz₁ hT hc₀ hJ hℓ₀
  obtain ⟨C₁,hC₁,hJump⟩ := eventually_measure_physicalMarkedLastJumpPairing_rate (P := P)
    hm hδ hα hB hd hc₀ hJ hT
  refine ⟨C₀'+C₁,add_nonneg hC₀ hC₁,?_⟩
  filter_upwards [hCont,hJump] with L hContL hJumpL
  intro I _ N M hM φ WN Binit ε r r₀ z₀ a b _ hBi hε hr hr₀ hz₀ hz hab hSpan
    strength C₀ q i hRadius w f k s t hs ht μ U q₀ q₁ μ₀ μ₁ V₀ V₁ U₀ U₁ ρ hρ ψ H₀ S X Z
    hGeo hMlo hMhi hLower hReach hWidth hSmall hΔ hGap hPost hRough hRare H hH hψ qRel
  let hs' (l : I) := (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (hs l)
  let ht' (l : I) := (mul_pos hα (cutoffTime_pos hr₀ b)).le.trans (ht l)
  have hTimes (v : ℝ) (hv : v ∈ Icc a b) (l : I) :
      α*cutoffTime r₀ v ≤ s l ∧ α*cutoffTime r₀ v ≤ t l :=
    let h := mul_le_mul_of_nonneg_left (monotone_cutoffTime r₀ hv.2) hα.le
    ⟨h.trans (hs l),h.trans (ht l)⟩
  have hb : cutoffTime r₀ b = (q i).radius^2 := by rw [cutoffTime_eq_logRadius_sq,hRadius]
  have hRadius' : ρ b = (q₁ (Fin.last i.val)).radius := hRadius
  have hPrefix : q₁ ∘ Fin.castSucc = q₀ := physicalStagePrefix_castSucc_eq q i
  let preView := screeningPrefixView (Ω := Ω) (Nat.le_succ i.val)
  have hPreView : MeasurePreserving preView μ₁ μ₀ := by
    have hCast : (Fin.castLE (Nat.le_succ i.val) : Fin i.val → Fin (i.val+1)) = Fin.castSucc :=
      funext fun _ => Fin.ext rfl
    simpa only [preView,μ₀,μ₁,hCast,hPrefix] using
      (measurePreserving_screeningPrefixView P L (Nat.le_succ i.val) q₁)
  have hPreOp (p : Ω × (Fin (i.val+1) → UnitTorusCandidate)) :
      (physicalScreeningPrefixSection m hm U q₁).operator p = V₀.operator (preView p) := by
    rw [physicalScreeningPrefixSection,ScreeningPotentialSection.operator_reindex,hPrefix]
    rfl
  have hGapPreJump : ∀ᵐ p ∂μ₁, physicalScreeningGapAt m hm (q₁ (Fin.last i.val)).radius_pos δ
      ((physicalScreeningPrefixSection m hm U q₁).operator p) := by
    filter_upwards [hPreView.quasiMeasurePreserving.ae hGap] with p hp
    rw [hPreOp]
    exact markedBlock_gap_congr_radius hm (hρ b) (q₁ (Fin.last i.val)).radius_pos hRadius' _
      (hp b ⟨hab,le_rfl⟩)
  have hGapPostJump : ∀ᵐ p ∂μ₁, physicalScreeningGapAt m hm (q₁ (Fin.last i.val)).radius_pos δ (V₁.operator p) :=
    hPost.mono fun _ hp => markedBlock_gap_congr_radius hm (hρ b) (q₁ (Fin.last i.val)).radius_pos hRadius' _ hp
  have hPreFull := measurePreserving_screeningPrefixView P L (Nat.le_of_lt i.isLt) q
  have hStageFull := measurePreserving_screeningPrefixView P L i.isLt q
  have hGapFull (v : ℝ) (hv : v ∈ Icc a b) : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (hρ v) δ (U₀.operator p) := by
    filter_upwards [hPreFull.quasiMeasurePreserving.ae hGap] with p hp
    unfold U₀
    rw [physicalScreeningOnSchedulePrefix_operator]
    exact hp v hv
  have hPostFull : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (hρ b) δ (U₁.operator p) := by
    filter_upwards [hStageFull.quasiMeasurePreserving.ae hPost] with p hp
    unfold U₁
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningPrefixOperator_post]
    exact hp
  have hCont' := hContL φ WN hBi hε hr hr₀ hz₀ hz hab hSpan strength C₀ q₀ w f k s t hs' ht'
    hGeo hGap hTimes hRough hH hψ hLower
  have hGeoB := hGeo b ⟨hab,le_rfl⟩
  letI : Fact (0 < (1:ℝ)/(q₁ (Fin.last i.val)).radius) := ⟨one_div_pos.mpr (q₁ (Fin.last i.val)).radius_pos⟩
  have hTest (x y : UnitTorus) : ‖physicalResidualTensorTest w f k s t (α*((q₁ (Fin.last i.val)).radius)^2) (x,y)‖ ≤
      H/r^4*coarsePolynomialWeight r x := by
    rw [← hRadius',← cutoffTime_eq_logRadius_sq]
    exact hψ b ⟨hab,le_rfl⟩ x y
  have hJump' := hJumpL hM φ WN hBi hε hr strength C₀ q₁
    (by simpa only [← hRadius'] using hGeoB.1)
    (by simpa only [← hRadius'] using hGeoB.2.1.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (by simpa only [← hRadius'] using hGeoB.2.2.1) (by simpa only [← hRadius'] using hGeoB.2.2.2.1)
    (by simpa only [← hRadius'] using hMlo) (by simpa only [← hRadius'] using hMhi)
    (by simpa only [← hRadius'] using hLower) (by simpa only [← hRadius'] using hReach)
    hWidth hSmall hΔ (by simpa only [hPrefix] using hRare) hGapPreJump hGapPostJump _ hH hTest
  let Q := (1+|Real.log qRel|)^4*qRel^2+qRel^3
  let e₀ := C₀'*H*(z₀+Q)
  let e₁ := C₁*H*Q
  have hBlock := measureReal_physicalMarkedTestedStageBlock_le (P := P) hm hδ hα hr₀ L a b U q i hb
    w f k s t hs ht e₀ e₁ (hGapFull a ⟨le_rfl,hab⟩) (hGapFull b ⟨hab,le_rfl⟩) hPostFull
  have hE : e₀+e₁ ≤ (C₀'+C₁)*H*(z₀+(1+|Real.log qRel|)^4*qRel^2+qRel^3) := by
    dsimp only [e₀,e₁,Q]
    nlinarith only [mul_nonneg (mul_nonneg hC₁ hH.le) hz₀]
  refine (measureReal_mono (fun _ hp => hE.trans_lt hp)).trans (hBlock.trans ?_)
  calc
    _ ≤ Real.exp (-(J*L))+4*Real.exp (-(J*L)) := by
      refine add_le_add ?_ ?_
      · simpa only [e₀,Q,add_assoc] using hCont'
      · simpa only [e₁,Q,qRel,hRadius',hb] using hJump'
    _ = _ := by ring

end FixedMass
