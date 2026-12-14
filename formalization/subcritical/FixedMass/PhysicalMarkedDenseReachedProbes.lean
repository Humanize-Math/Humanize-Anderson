import FixedMass.PhysicalMarkedReachedProbeBlocks
import FixedMass.RareMarkedCompactProbeBudget
import FixedMass.RareMarkedProjectedMeanReadout
import FixedMass.RareRayleighEarlierRadius

/-! The completed physical-clock blocks control all pairs in one fixed
dense list of real compact smooth Gram tests. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance physicalMarkedDenseReachedUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_denseReached_probe_exclusions
    (d : RareRayleighScales) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α rate A z₁ H B rareRate a strength I J b : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hRate : 0 < rate) (hA : 1 ≤ A) (hz₁ : 0 < z₁) (hH : 0 ≤ H)
    (hJ₀ : 0 < J) (hJ : I < J) (hB : 16 ≤ B) (hRareRate : 0 < rareRate)
    (ha : 1 < a) (hStrength : 0 ≤ strength) (hb : 0 < b)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (L r₀ T ε clamp C₀ floor : ℕ → ℝ)
    (hL₀ : ∀ n, 0 < L n) (hr₀ : ∀ n, 0 < r₀ n) (hL : Tendsto L atTop atTop)
    (hε : ∀ n, 0 < ε n) (hClamp : ∀ n, 0 ≤ clamp n)
    (hη : ∀ j, b*(a⁻¹)^j ≤ d.η j ∧ d.η j ≤ (a⁻¹)^j)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n) :
    let c (i : ℕ) := (i:ℝ)*Real.log a
    let R n := r₀ n*Real.exp (T n)
    let start n := max 0 (T n-20*Real.log (L n))
    let cut (j n : ℕ) := N n-j
    let U n := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let M n := physicalScreeningProductLaw P (L n) (q n)
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate rareRate A (floor n) z₁ (T n) (U n) (q n)) →
    (∀ᶠ n in atTop, 0 ≤ roughThreshold strength (L n) k₀ ∧
      floor n ≤ roughThreshold strength (L n) k₀ ∧ roughThreshold strength (L n) k₀ ≤ z₁) →
    Tendsto (fun n => r₀ n/R n) atTop (𝓝 0) →
    (∀ n, c (head n) ≤ start n ∧ start n < c (head n+1)) →
    (∀ n, R n = (d.L n)⁻¹) → (∀ j n, d.τ j n ≤ (R n)^2) →
    (∀ j, 1 ≤ j → ∀ n, d.τ j n = cutoffTime (r₀ n) (c (cut j n))) →
    (∀ (j : ℕ), 1 ≤ j → ∀ (F K : ℕ → Unit → C(UnitTorus, ℝ)) {C : ℝ}, 0 < C →
      let t (n : ℕ) (_ : Unit) := α*cutoffTime (r₀ n) (c (cut j n))
      let ht (n : ℕ) (_ : Unit) := (mul_pos hα (cutoffTime_pos (hr₀ n) (c (cut j n)))).le
      let w (n : ℕ) (_ : Unit) := (d.L n)^2
      let ψ n := physicalResidualTensorTest (w n) (F n) (K n) (t n) (t n) (α*cutoffTime (r₀ n) (start n))
      let G n := physicalMixedHeatTensorFunctional (w n) (F n) (K n) (t n) (t n) (ht n) (ht n)
      let S n p := G n (effectiveMarked (cutoffGreenLog m hm (r₀ n) (start n))
        ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)).operator p))
      (∀ᶠ n in atTop, ∀ x y, ‖ψ n (x,y)‖ ≤ C/(R n)^4*coarsePolynomialWeight (R n) x) →
      ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∃ P₀ ≥ 0, ∀ᶠ n in atTop,
        M n {p | E n < ‖centeredKernelStatistic (M n) (S n) p‖} ≤ ENNReal.ofReal (P₀*Real.exp (-((J+1)*L n)))) →
    ∃ (probe : ℕ → EuclideanRealL2) (Bad : ℕ → ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate))),
      DenseRange probe ∧
      (∀ k, ∃ d > I, ∀ᶠ n in atTop, M n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*L n))) ∧
      ∀ (θ : ℕ → ℕ) (w : ∀ n, Ω × (Fin (N (θ n)) → UnitTorusCandidate)), StrictMono θ →
        (∀ k, ∀ᶠ n in atTop, w n ∉ Bad k (θ n)) →
        ∀ i l, Tendsto (fun p : ℕ × ℕ => centeredKernelStatistic (M (θ p.2)) (fun v =>
          (d.physicalMarkedProbePair hα p.1 (θ p.2)
            (effectiveMarked (cutoffGreen m (d.τ p.1 (θ p.2)) hm (d.hτ₀ p.1 (θ p.2)))
              ((physicalScreeningOnSchedulePrefix m hm (U (θ p.2)) (q (θ p.2))
                (Nat.sub_le (N (θ p.2)) p.1)).operator v)) (probe i) (probe l)).re) (w p.2))
              rareIteratedLimit (𝓝 0) := by
  intro c R start cut U M hWin hFloor hMicro hBracket hR hScale hτ hStart
  classical
  obtain ⟨f,hDense⟩ := exists_dense_rareWeakPDETest_seq
  let probe i := (f i).asLp
  let w (n : ℕ) (_ : Unit) := (d.L n)^2
  let i₁ k := (Nat.unpair k).1
  let i₂ k := (Nat.unpair k).2
  let G (C : ℝ) (k n : ℕ) (F K : Unit → C(UnitTorus, ℝ)) :=
    ∀ j,
      let t := α*d.τ j n
      let ht := mul_nonneg hα.le (d.hτ₀ j n).le
      let Q := physicalMixedHeatTensorFunctional (w n) F K (fun _ => t) (fun _ => t) (fun _ => ht) (fun _ => ht)
      (∀ J, (d.physicalMarkedProbePair hα j n J (probe (i₁ k)) (probe (i₂ k))).re = Q J) ∧
      ∀ v ∈ Icc 0 t, ∀ x y, ‖physicalResidualTensorTest (w n) F K (fun _ => t) (fun _ => t) v (x,y)‖ ≤
        C/((d.L n)⁻¹)^4*coarsePolynomialWeight (d.L n)⁻¹ x
  have hPacket k : ∃ C > 0, ∀ᶠ n in atTop, ∃ F K, G C k n F K :=
    d.exists_eventually_markedCompactProbe_budget hα (f (i₁ k)) (f (i₂ k)) (fun j n => by
      simpa only [← hR n] using hScale j n)
  choose C hC hPacket using hPacket
  let F k n := if h : ∃ F K, G (C k) k n F K then h.choose else 0
  let K k n := if h : ∃ F K, G (C k) k n F K then h.choose_spec.choose else 0
  have hG k : ∀ᶠ n in atTop, G (C k) k n (F k n) (K k n) := (hPacket k).mono fun n hn => by
    simpa only [F,K,dif_pos hn] using hn.choose_spec.choose_spec
  have hRel j (hj : 1 ≤ j) :
      Tendsto (fun n => r₀ n*Real.exp (c (cut j n))/R n) atTop (𝓝 (d.η j)) :=
    (d.relativeRadius_lim j).congr fun n => by
      rw [hτ j hj n,cutoffTime_eq_logRadius_sq,Real.sqrt_sq (mul_pos (hr₀ n) (Real.exp_pos _)).le,hR n]
  obtain ⟨Dcount,hDcount,hBudget⟩ := physicalMarked_reversed_stage_budget ha hb
    L r₀ T hL₀ hr₀ hL d.η hη head cut hMicro hBracket
    (fun j _ n => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le (N n) j)) (Real.log_pos ha).le).trans (hWin n).clock_lower)
    hRel
  have hTest (k j : ℕ) (hj : 1 ≤ j) : ∀ᶠ n in atTop, ∀ v ≤ c (cut j n), ∀ x y,
      ‖physicalResidualTensorTest (w n) (F k n) (K k n)
        (fun _ => α*cutoffTime (r₀ n) (c (cut j n))) (fun _ => α*cutoffTime (r₀ n) (c (cut j n)))
        (α*cutoffTime (r₀ n) v) (x,y)‖ ≤ C k/(R n)^4*coarsePolynomialWeight (R n) x := by
    filter_upwards [hG k] with n hn v hv x y
    rw [← hτ j hj n,hR n]
    exact (hn j).2 _ ⟨(mul_pos hα (cutoffTime_pos (hr₀ n) v)).le,
      (mul_le_mul_of_nonneg_left (monotone_cutoffTime (r₀ n) hv) hα.le).trans_eq
        (congrArg (α*·) (hτ j hj n).symm)⟩ x y
  obtain ⟨Bad,hBad,hLimit⟩ := exists_physicalMarked_reachedProbe_exclusions
    (k₀ := k₀) hm hδ hα hα' hRate hA hz₁ hH hJ₀ hJ hB hRareRate ha hStrength hb φ WN
    q L r₀ T ε clamp C₀ floor hL₀ hr₀ hL hε hClamp d.η hη head hHead F K w C hC
    hWin hFloor hMicro hBracket hRel hTest (fun k j hj => by
      have h := hStart j hj (F k) (K k) (hC k) (by
        filter_upwards [hTest k j hj,hBudget j hj] with n h hn x y
        exact h _ hn.2.1.le x y)
      simpa only [min_eq_left (hHead _)] using h)
  refine ⟨probe,Bad,hDense,hBad,fun θ p hθ hp i l => ?_⟩
  let k := Nat.pair i l
  have hIdx : i₁ k = i ∧ i₂ k = l := by simp only [i₁,i₂,k,Nat.unpair_pair,and_self]
  refine (hLimit θ p hθ hp k).congr' ?_
  apply Filter.eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  filter_upwards [hθ.tendsto_atTop.eventually (hG k)] with n hn
  have hGreen : cutoffGreenLog m hm (r₀ (θ n)) (c (cut j (θ n))) =
      cutoffGreen m (d.τ j (θ n)) hm (d.hτ₀ j (θ n)) := by
    rw [cutoffGreenLog,← hτ j hj (θ n),cutoffGreenPath_of_pos]
  dsimp only [c,cut] at hGreen
  congr 1
  funext v
  simpa only [hIdx.1,hIdx.2,hτ j hj (θ n),hGreen,min_eq_left (Nat.sub_le _ _)] using
    ((hn j).1 (effectiveMarked (cutoffGreen m (d.τ j (θ n)) hm (d.hτ₀ j (θ n)))
      ((physicalScreeningOnSchedulePrefix m hm (U (θ n)) (q (θ n)) (Nat.sub_le (N (θ n)) j)).operator v))).symm

end RareRayleighScales
end FixedMass
