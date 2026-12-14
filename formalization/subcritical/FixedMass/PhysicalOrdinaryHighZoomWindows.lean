import FixedMass.PhysicalOrdinaryRarePrefixReadout
import FixedMass.PhysicalTerminalRareClockRange
import FixedMass.PhysicalLateStagePrefixBounds
import FixedMass.RareRayleighScales

/-! Window estimates on the actual prefix at each cut in the ordinary
positive-threshold analysis. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem measureReal_physicalRoughKernelBad_onSchedulePrefix_eq_origin_at_radius
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α ε B R : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hB : 0 ≤ B) (hε : 0 < ε)
    (hR : 0 < R) (strength C L : ℝ) {N j : ℕ} (q : Fin N → ScreeningRadius) (hj : j ≤ N)
    (v z : ℝ) (hr : R = r₀*Real.exp v) :
    let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let μ := physicalScreeningProductLaw P L q
    let V := fun w ↦ effectivePotential (cutoffGreen m (R^2) hm (pow_pos hR 2))
      ((physicalScreeningOnSchedulePrefix m hm U q hj).operator w)
    μ.real (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hR)) R z V 0)ᶜ =
      physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v z := by
  subst R
  intro U μ V
  have h := measure_physicalRoughKernelBad_onSchedulePrefix_eq_origin φ W hm hr₀ hα hB hε
    strength C L q hj v z 0
  dsimp only at h
  rw [ordinaryEffectivePath_eq_at_logRadius hm hr₀] at h
  have hTail : 0 ≤ physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v z := by
    rw [physicalOrdinaryRoughTail_eq_at_cutoff]
    exact ENNReal.toReal_nonneg
  change (μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hR)) (r₀*Real.exp v) z V 0)ᶜ).toReal = _
  rw [h,ENNReal.toReal_ofReal hTail]

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 3500 in
theorem physicalOrdinaryReachedWindow_rare_schedule_inputs
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m α δ a B H rate rareRate A z₁ strength : ℝ} (hm : 0 < m) (hα : 0 < α)
    (ha : 1 < a) (hH : 0 ≤ H)
    (ε r₀ C₀ L zFloor T Bclamp : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hr₀ : ∀ n, 0 < r₀ n)
    (hBclamp : ∀ n, 0 ≤ Bclamp n) (hL : Tendsto L atTop atTop)
    (hzFloor : ∀ᶠ n in atTop, 0 ≤ zFloor n ∧ zFloor n ≤ z₁)
    {S : ℕ → ℕ} (q : ∀ n, Fin (S n) → ScreeningRadius)
    (step : ℕ → ∀ n, Fin (S n)) (d : RareRayleighScales)
    (v : ℕ → ℕ → ℝ) (cut : ℕ → ℕ → ℕ) (hcut : ∀ j n, cut j n ≤ S n)
    (hCutTime : ∀ j n, v j n ∈ Icc ((cut j n:ℝ)*Real.log a)
      (if cut j n=S n then T n else ((cut j n+1:ℕ):ℝ)*Real.log a))
    (hRadius₀ : ∀ n, (d.L n)⁻¹ = r₀ n*Real.exp (T n))
    (hRadius : ∀ j n, Real.sqrt (d.τ j n) = r₀ n*Real.exp (v j n))
    (hRadiusLe : ∀ j n, Real.sqrt (d.τ j n) ≤ (d.L n)⁻¹) :
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let N (j n : ℕ) := ⌈(ρ j n)⁻¹⌉₊
    let U₀ (n : ℕ) := clampedScreeningInitial (hBclamp n) strength (ε n) (C₀ n)
      (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let u (j n : ℕ) := q n ∘ Fin.castLE (hcut j n)
    let USmall (j n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (u j n)
    let Turn (j n : ℕ) := q n (step j n)
    let uTurn (j n : ℕ) := q n ∘ Fin.castLE (step j n).isLt
    let Up (j n : ℕ) := physicalScreeningOnProduct m hm (U₀ n) (uTurn j n ∘ Fin.castSucc)
    let μSmall (j n : ℕ) := physicalScreeningProductLaw P (L n) (u j n)
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
      rate rareRate A (zFloor n) z₁ (T n) (U₀ n) (q n)) →
    (∀ j n, 0 < N j n ∧ 1/(N j n:ℝ) ≤ ρ j n) ∧
    (∀ j n, ∀ᵐ p ∂(μSmall j n), physicalScreeningGapAt m hm (hρ j n) δ ((USmall j n).operator p)) ∧
    (∀ j, ∀ᶠ n in atTop, 0 < N j n ∧ 0 < L n ∧ 0 ≤ zFloor n ∧ zFloor n ≤ z₁ ∧
      ρ j n ≤ r n ∧ ρ j n ≤ 1 ∧ 2*Real.pi*ρ j n ≤ 1 ∧ 4*(α*(ρ j n)^2) ≤ 1 ∧
      ρ j n/2 ≤ 1/(N j n:ℝ) ∧ 1/(N j n:ℝ) ≤ ρ j n ∧
      screeningScheduleInputReach (u j n)+ε n*φ.radius ≤ H*ρ j n) ∧
    (∀ j n,
      let ht := mul_pos hα (sq_pos_of_pos (hρ j n))
      let K := cutoffGreen m ((ρ j n)^2) hm (pow_pos (hρ j n) 2)
      let VS := fun p ↦ effectivePotential K ((USmall j n).operator p)
      ∀ (x : UnitTorus) (z' : ℝ), z' ∈ Icc (zFloor n) z₁ →
        (μSmall j n) (physicalRoughKernelGood ht (ρ j n) z' VS x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(rate*L n*(z')^2)))) ∧
    (∀ j n, (Turn j n).width = B*(Turn j n).radius ∧ (Turn j n).width ≤ 8 ∧
      0 < (Turn j n).delta ∧ (Turn j n).radius/2 ≤ 1) ∧
    (∀ j n, physicalScreeningProductLaw P (L n) (uTurn j n ∘ Fin.castSucc)
      {p | screeningEnergy m hm (Turn j n) (Up j n) p 0 < 5*(Turn j n).delta} ≤
        ENNReal.ofReal (Real.exp (-(rareRate*L n)))) := by
  intro r ρ hρ N U₀ u USmall Turn uTurn Up μSmall hRead
  have hGrid (j n : ℕ) := physicalRoughRareGrid_ceil (hρ j n)
  have hRead' (j n : ℕ) := physicalOrdinaryReachedWindow_rare_prefix_readout φ W hm (hr₀ n) hα (hε n)
    (hBclamp n) strength (C₀ n) (L n) δ a B H rate rareRate A (zFloor n) z₁ (T n) hH
    (q n) (cut j n) (hcut j n) (v j n) (hCutTime j n) (hRead n)
  refine ⟨fun j n ↦ ⟨(hGrid j n).1,(hGrid j n).2.1⟩,?_,?_,?_,?_,?_⟩
  · intro j n
    exact (hRead' j n).1.mono fun w hw ↦
      (physicalScreeningGapAt_congr_radius hm (hRadius j n) _).2 hw
  · intro j
    filter_upwards [hL.eventually_gt_atTop (0:ℝ),hzFloor] with n hn hz
    have hrHalf : r n ≤ 1/2 := (hRadius₀ n).le.trans (hRead n).radius_le_half
    have hρr : ρ j n ≤ r n := hRadiusLe j n
    have hρ₁ : ρ j n ≤ 1 := hρr.trans (hrHalf.trans (by norm_num))
    have hPer : 2*Real.pi*ρ j n ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hρr.trans (hRadius₀ n).le) (by positivity)).trans (hRead n).radius_periodic
    have hTime : 4*(α*(ρ j n)^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hρ j n).le (hρr.trans (hRadius₀ n).le) 2) hα.le)
        (by norm_num)).trans (hRead n).heat_time_small
    exact ⟨(hGrid j n).1,hn,hz.1,hz.2,hρr,hρ₁,hPer,hTime,(hGrid j n).2.2 hρ₁,(hGrid j n).2.1,
      (hRead' j n).2.2.trans_eq (congrArg (H*·) (hRadius j n).symm)⟩
  · intro j n ht K VS x z hz
    have hR := (hRead' j n).2.1 x z hz
    have hQ {t b : ℝ} (ht' : 0 < t) (hb : 0 < b) (h : t=b) :
        physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos ht')) t z
          (fun w ↦ effectivePotential (cutoffGreen m (t^2) hm (pow_pos ht' 2)) ((USmall j n).operator w)) x =
        physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hb)) b z
          (fun w ↦ effectivePotential (cutoffGreen m (b^2) hm (pow_pos hb 2)) ((USmall j n).operator w)) x := by
      subst b
      rfl
    have he := hQ (hρ j n) (mul_pos (hr₀ n) (Real.exp_pos (v j n))) (hRadius j n)
    rw [← he] at hR
    exact hR
  · intro j n
    exact (physicalOrdinaryReachedWindow_rare_step_readout hm (hr₀ n) hα ha (U₀ n) (q n)
      (step j n) (hRead n)).1
  · intro j n
    exact (physicalOrdinaryReachedWindow_rare_step_readout hm (hr₀ n) hα ha (U₀ n) (q n)
      (step j n) (hRead n)).2

end FixedMass

