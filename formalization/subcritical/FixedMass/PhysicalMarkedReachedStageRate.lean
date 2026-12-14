import FixedMass.PhysicalMarkedTestedStageRate
import FixedMass.PhysicalOrdinaryHighZoomWindows
import FixedMass.ScreeningEnergyLaw

/-! A reached ordinary physical window supplies all the gap, locality,
and rarity bounds for a marked tested stage on its same sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedReachedStageUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3500 in
theorem eventually_measure_physicalMarked_reachedStage_rate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α rate A z₁ H c₀ J B rareRate a : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hRate : 0 < rate) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hH : 0 ≤ H)
    (hc₀ : 0 < c₀) (hJ : 0 < J) (hB : 16 ≤ B) (hRareRate : 0 < rareRate) (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {I : Type*} [Fintype I] {N : ℕ}
      (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Binit ε r₀ z₀ T u : ℝ} (hBi : 0 ≤ Binit) (hε : 0 < ε) (hr₀ : 0 < r₀)
      [Fact (0 < (1:ℝ)/(r₀*Real.exp T))]
      (hz₀ : 0 ≤ z₀) (hz : z₀ ≤ z₁)
      (strength C₀ : ℝ) (q : Fin N → ScreeningRadius) (i : Fin N)
      (hu₀ : (i.val:ℝ)*Real.log a ≤ u) (hu₁ : u ≤ ((i.val+1:ℕ):ℝ)*Real.log a)
      (w : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ),
      let v := ((i.val+1:ℕ):ℝ)*Real.log a
      let r := r₀*Real.exp T
      let rr := r₀*Real.exp v/r
      let M := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hBi strength ε C₀ (φ.sample WN ε) (φ.measurable_sample WN ε)
      let U₀ := physicalScreeningOnSchedulePrefix m hm U q (Nat.le_of_lt i.isLt)
      let U₁ := physicalScreeningOnSchedulePrefix m hm U q i.isLt
      let ψ (x : ℝ) := physicalResidualTensorTest w f k s t (α*cutoffTime r₀ x)
      (hs : ∀ l, α*cutoffTime r₀ v ≤ s l) → (ht : ∀ l, α*cutoffTime r₀ v ≤ t l) →
      let F := physicalMixedHeatTensorFunctional w f k s t
        (fun l => (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (hs l))
        (fun l => (mul_pos hα (cutoffTime_pos hr₀ v)).le.trans (ht l))
      let X p := F (effectiveMarked (cutoffGreenLog m hm r₀ v) (U₁.operator p)) -
        F (effectiveMarked (cutoffGreenLog m hm r₀ u) (U₀.operator p))
      PhysicalOrdinaryReachedWindow P hm hr₀ hα L δ a B H (ε*φ.radius) rate rareRate A z₀ z₁ T U q →
      c₀*L^(-(20:ℝ)) ≤ rr →
      ∀ {K : ℝ}, 0 < K →
      (∀ z ∈ Icc u v, ∀ x y, ‖ψ z (x,y)‖ ≤ K/r^4*coarsePolynomialWeight r x) →
      M.real {p | C*K*(z₀+(1+|Real.log rr|)^4*rr^2+rr^3) < |centeredKernelStatistic M X p|}
        ≤ 5*Real.exp (-(J*L)) := by
  obtain ⟨C,hC,hStage⟩ := eventually_measure_physicalMarkedTestedStageBlock_rate (P := P)
    hm hδ hα hα' hRate hA hz₁ hH hc₀ hJ (Real.log_pos ha).le hB hRareRate
  refine ⟨C,hC,hStage.mono fun L hStageL => ?_⟩
  intro I _ N φ WN Binit ε r₀ z₀ T u hBi hε hr₀ _ hz₀ hz strength C₀ q i hu₀ hu₁ w f k s t
    v r rr M U U₀ U₁ ψ hs ht F X hReached hLower K hK hΨ
  let pre := q ∘ Fin.castLE (Nat.le_of_lt i.isLt)
  let post := q ∘ Fin.castLE i.isLt
  let ρ (z : ℝ) := r₀*Real.exp z
  let hρ (z : ℝ) := mul_pos hr₀ (Real.exp_pos z)
  have hr : 0 < r := hρ T
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hMono : Monotone ρ := fun _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hr₀.le
  have hvT : v ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt) (Real.log_pos ha).le).trans hReached.clock_lower
  have hv : ρ v = (q i).radius := by
    rw [hReached.stage_geometry i |>.1]
    change r₀*Real.exp (((i.val+1:ℕ):ℝ)*Real.log a) = r₀*a^(i.val+1)
    rw [Real.exp_nat_mul,Real.exp_log ha₀]
  have hSpan : v-u ≤ Real.log a := by
    dsimp only [v]
    push_cast
    linarith only [hu₀]
  have hI (z : ℝ) (hz : z ∈ Icc u v) : z ∈ Icc ((i.val:ℝ)*Real.log a)
      (if i.val=N then T else ((i.val+1:ℕ):ℝ)*Real.log a) := by
    rw [if_neg i.isLt.ne]
    exact ⟨hu₀.trans hz.1,hz.2⟩
  have hJ : v ∈ Icc (((i.val+1:ℕ):ℝ)*Real.log a)
      (if i.val+1=N then T else ((i.val+1+1:ℕ):ℝ)*Real.log a) := by
    refine ⟨le_rfl,?_⟩
    split
    · exact hvT
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ (i.val+1))) (Real.log_pos ha).le
  have hPre (z : ℝ) (hz : z ∈ Icc u v) :=
    physicalOrdinaryReachedWindow_rare_prefix_readout φ WN hm hr₀ hα hε hBi strength C₀ L δ a B H
      rate rareRate A z₀ z₁ T hH q i.val i.isLt.le z (hI z hz) hReached
  have hGeo (z : ℝ) (hz : z ∈ Icc u v) :
      ρ z ≤ r ∧ ρ z ≤ 1/2 ∧ 2*Real.pi*ρ z ≤ 1 ∧ 4*(α*(ρ z)^2) ≤ 1 ∧
        screeningScheduleInputReach pre+ε*φ.radius ≤ H*ρ z := by
    have hRad := hMono (hz.2.trans hvT)
    exact ⟨hRad,hRad.trans hReached.radius_le_half,
      (mul_le_mul_of_nonneg_left hRad (by positivity)).trans hReached.radius_periodic,
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hρ z).le hRad 2)
        hα.le) (by norm_num)).trans hReached.heat_time_small,(hPre z hz).2.2⟩
  let G := ⌈(ρ v)⁻¹⌉₊
  have hGrid := physicalRoughRareGrid_ceil (hρ v)
  have hρ₁ : ρ v ≤ 1 := (hGeo v ⟨hu₁,le_rfl⟩).2.1.trans (by norm_num)
  have hGapPre : ∀ᵐ p ∂physicalScreeningProductLaw P L pre, ∀ z ∈ Icc u v,
      physicalScreeningGapAt m hm (hρ z) δ ((physicalScreeningOnProduct m hm U pre).operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L pre] with p hp
    intro z hz
    have h := hReached.gap i.val i.isLt.le z (hI z hz) p
    rw [physicalScreeningValidOnProduct_operator,hp] at h
    exact h
  have hQ : physicalStagePrefix q i = post := rfl
  have hGapPost : ∀ᵐ p ∂physicalScreeningProductLaw P L (physicalStagePrefix q i),
      physicalScreeningGapAt m hm (hρ v) δ
        ((physicalScreeningOnProduct m hm U (physicalStagePrefix q i)).operator p) := by
    rw [hQ]
    exact ae_physicalScreeningOnProduct_gap_of_valid hm (hρ v) L U post (hReached.gap _ i.isLt v hJ)
  have hReachPost : screeningScheduleInputReach (physicalStagePrefix q i)+ε*φ.radius ≤ H*ρ v := by
    rw [hQ]
    exact hReached.input_reach _ i.isLt
  have hRare (x : UnitTorus) := (measure_physicalScreeningEnergy_lt_eq φ WN m hm hBi hε
    strength C₀ L pre (q i) x 0 (5*(q i).delta)).trans_le (hReached.activation i)
  exact hStageL (I := I) (M := G) hGrid.1 φ WN hBi hε hr hr₀ hz₀ hz hu₁ hSpan
    strength C₀ q i hv w f k s t hs ht hGeo (hGrid.2.2 hρ₁) hGrid.2.1 hLower hReachPost
    (hReached.stage_geometry i).2.1 (hReached.stage_geometry i).2.2.1
    (hReached.stage_geometry i).2.2.2 hGapPre hGapPost
    (fun z hz x z' hz' => (hPre z hz).2.1 x z' hz') hRare hK hΨ

end FixedMass
