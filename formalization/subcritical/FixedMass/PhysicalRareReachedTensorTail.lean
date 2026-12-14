import FixedMass.PhysicalGeometricRareTensorError
import FixedMass.PhysicalOrdinaryRareTelescopeInputs
import FixedMass.PhysicalRareGeometricStart
import FixedMass.PhysicalSmallThresholdGeometricWindows

/-! On a genuine reached schedule, each retained positive observation
has a nonlinear error on the full sample, with uniform constants. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 6100000 in
set_option maxRecDepth 3500 in
theorem exists_physicalRareReachedTensor_test_error
    {m δ α rate A z₁ strength J Pcost H B d a : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : 2*α < 1) (hRate : 0 < rate) (hA : 1 ≤ A) (hz₁ : 0 < z₁)
    (hstrength : 0 < strength) (hJ : 0 < J) (hCost : Pcost < J)
    (hH : 0 ≤ H) (hB : 16 ≤ B) (hd : 0 < d) {Btest : ℝ} (hBtest : 0 < Btest)
    (ha : 1 < a) (ha' : Real.log a ≤ Real.log (4/3)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
      (head cut : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n) (hCut : ∀ n, cut n ≤ N n)
      (L r₀ ε stop T clamp C₀ floor : ℕ → ℝ)
      (hL₀ : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
      (hr₀ : ∀ n, 0 < r₀ n) (hε : ∀ n, 0 < ε n) (hClamp : ∀ n, 0 ≤ clamp n),
      let t (j : ℕ) := (j:ℝ)*Real.log a
      let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
      let r (n : ℕ) (v : ℝ) := r₀ n*Real.exp v
      let R (n : ℕ) := r n (T n)
      let η (n : ℕ) := r n (stop n)/R n
      let b (n : ℕ) := r n (start n)/R n
      let U (n : ℕ) := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
      (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate d A (floor n) z₁ (T n) (U n) (q n)) →
      (∀ᶠ n in atTop, ∀ w ∈ Icc (roughThreshold strength (L n) k₀) z₁, floor n ≤ w) →
      (∀ᶠ n in atTop, cut n < N n ∧ t (cut n) ≤ stop n ∧ stop n ≤ t (cut n+1) ∧ stop n ≤ T n) →
      (∀ᶠ n in atTop, t (head n) ≤ start n ∧ start n < t (head n+1)) →
      Tendsto (fun n ↦ r₀ n/R n) atTop (𝓝 0) →
      ∀ {η₀ : ℝ}, 0 < η₀ → Tendsto η atTop (𝓝 η₀) →
      ∀ {Jtest : Type} [Fintype Jtest] (w : Jtest → ℝ) (f k : ℕ → Jtest → C(UnitTorus, ℝ))
        (Z : ∀ n, Ω × (Fin (N n) → UnitTorusCandidate) → ℝ),
      let s (n : ℕ) (_ : Jtest) := α*cutoffTime (r₀ n) (stop n)
      (∀ᶠ n in atTop, ∀ v ≤ stop n, ∀ x y, ‖physicalResidualTensorTest w (f n) (k n) (s n) (s n)
        (α*cutoffTime (r₀ n) v) (x,y)‖ ≤ (Btest/(R n)^2)*coarsePolynomialWeight (R n) x) →
      let G (n : ℕ) := physicalMixedHeatTensorFunctional w (f n) (k n) (s n) (s n)
        (fun _ ↦ (mul_pos hα (cutoffTime_pos (hr₀ n) _)).le)
        (fun _ ↦ (mul_pos hα (cutoffTime_pos (hr₀ n) _)).le)
      let Y (n : ℕ) p := G n (ordinaryEffectivePath hm (r₀ n)
        (physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)).operator (start n) p)
      let X (n : ℕ) p := G n (ordinaryEffectivePath hm (r₀ n)
        (physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hCut n)).operator (stop n) p)
      ∀ {Cstart Mstart : ℝ}, 0 ≤ Cstart → 0 ≤ Mstart →
      (∀ᶠ n in atTop, (μ n).real {p | Cstart*((1+|Real.log (b n)|)^4*(1/Real.sqrt (L n)+(b n)^2)+(b n)^3) <
        |centeredKernelStatistic (μ n) (Y n) p-Z n p|} ≤ Mstart*Real.exp (-(J*(L n)))) →
      Tendsto (fun n ↦ ∫ p,X n p ∂μ n) atTop (𝓝 0) →
      ∃ (E : ℕ → ℝ) (J' : ℝ), Pcost < J' ∧ Tendsto E atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, μ n {p | C*(η n)^2*(1+|Real.log (η n)|)^4+E n < ‖X n p-Z n p‖} ≤
          ENNReal.ofReal (Real.exp (-(J'*(L n)))) := by
  obtain ⟨C,hC,hTest⟩ := exists_physicalGeometricRare_test_error hm hδ hα hα' hRate hA hz₁
    hstrength (c₀ := 1) zero_lt_one hJ hCost hH hB hd hBtest ha ha' hk₀ φ W
  refine ⟨C,hC,?_⟩
  intro N q head cut hHead hCut L r₀ ε stop T clamp C₀ floor hL₀ hL hr₀ hε hClamp
    t start r R η b U μ hWin hFloor hStop hStart hMicro η₀ hη₀ hη Jtest _ w f k Z s hResid G Y X
    Cstart Mstart hCstart hMstart hStartRate hMean
  let first (n : ℕ) := min (head n) (cut n)
  let span (n : ℕ) := cut n-first n
  have hSum (n : ℕ) : first n+span n=cut n := Nat.add_sub_of_le (min_le_right _ _)
  let hN (n : ℕ) : first n+span n ≤ N n := (hSum n).le.trans (hCut n)
  let Q (n : ℕ) := q n ∘ Fin.castLE (hN n)
  have hQt (n : ℕ) : cut n ≤ first n+span n := (hSum n).ge
  have hOrder : ∀ᶠ n in atTop, start n < stop n :=
    eventually_physicalRare_start_lt_of_relative_limit L r₀ T stop hL₀ hr₀ hL hMicro hη₀ hη
  have hFirst : ∀ᶠ n in atTop, first n = head n := by
    filter_upwards [hOrder,hStart,hStop] with n hO hS hT
    apply min_eq_left
    by_contra! h
    have hLe : stop n ≤ t (head n) :=
      hT.2.2.1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Real.log_pos ha).le)
    exact (not_lt_of_ge (hLe.trans hS.1)) hO
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    refine (tendsto_physicalRare_relative_initialRadius L r₀ R hL hMicro).congr fun n ↦ ?_
    exact (physicalRare_relative_initialClock (hL₀ n) (hr₀ n)).symm
  have hb : Tendsto b atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb₀
      (.of_forall fun n ↦ div_pos (mul_pos (hr₀ n) (Real.exp_pos _)) (mul_pos (hr₀ n) (Real.exp_pos _)))
  have hB := eventually_physicalRare_relative_start_log_bound L r₀ T hL₀ hr₀ hL (.of_forall fun n ↦
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos ha).le).trans (hWin n).clock_lower)
  have hClocks : ∀ᶠ n in atTop, t (first n) ≤ start n ∧ start n ≤ t (first n+1) ∧
      start n ≤ stop n ∧ stop n ≤ T n ∧ t (first n+span n) ≤ stop n ∧ stop n ≤ t (first n+span n+1) ∧
      R n ≤ 1/2 ∧ 2*Real.pi*R n ≤ 1 ∧ 4*(α*(R n)^2) ≤ 1 ∧ 1*(L n)^(-(20:ℝ)) ≤ b n := by
    filter_upwards [hFirst,hStart,hOrder,hStop,hB] with n hF hS hO hT hB
    have Hn := hWin n
    have hs₀ : t (first n) ≤ start n := (congrArg t hF).le.trans hS.1
    have hs₁ : start n ≤ t (first n+1) := hS.2.le.trans_eq (congrArg (fun j ↦ t (j+1)) hF).symm
    exact ⟨hs₀,hs₁,hO.le,hT.2.2.2,
      (congrArg t (hSum n)).le.trans hT.2.1,
      hT.2.2.1.trans_eq (congrArg (fun j ↦ t (j+1)) (hSum n)).symm,
      Hn.radius_le_half,Hn.radius_periodic,Hn.heat_time_small,by simpa only [one_mul] using hB.2.1⟩
  let e (n : ℕ) (j : ℕ) := if j=first n+span n then stop n else t (j+1)
  have hRead : ∀ᶠ n in atTop,
      (∀ j, (q n j).radius = screeningRadius (r₀ n) a (j.val+1)) ∧
      (∀ j : Fin (first n+span n), (Q n j).width = B*(Q n j).radius ∧ (Q n j).width ≤ 8 ∧
        0 < (Q n j).delta) ∧
      (∀ (j : ℕ) (hj : j ≤ first n+span n),
        screeningScheduleInputReach (Q n ∘ Fin.castLE hj)+(ε n)*φ.radius ≤ H*r n (t j)) ∧
      (∀ (j : ℕ) (hj : j ≤ first n+span n), ∀ v ∈ Icc (t j) (e n j), ∀ p,
        physicalScreeningGapAt m hm (mul_pos (hr₀ n) (Real.exp_pos v)) δ
          ((physicalScreeningValidOnProduct hm (U n) (Q n ∘ Fin.castLE hj)).operator p)) ∧
      (∀ (j : ℕ) (hj : j ≤ first n+span n) (v w : ℝ), v ∈ Icc (t j) (e n j) →
        w ∈ Icc (roughThreshold strength (L n) k₀) z₁ →
        physicalOrdinaryRoughTail P (L n) m hm (hr₀ n) hα (U n) (Q n ∘ Fin.castLE hj) v w ≤
          A*Real.exp (-(rate*(L n)*w^2))) ∧
      (∀ j : Fin (first n+span n), let q₀ := Q n ∘ Fin.castLE (Nat.le_of_lt j.isLt);
        physicalScreeningProductLaw P (L n) q₀ {p | screeningEnergy m hm (Q n j)
          (physicalScreeningOnProduct m hm (U n) q₀) p 0 < 5*(Q n j).delta} ≤
        ENNReal.ofReal (Real.exp (-(d*(L n))))) :=
    (hStop.and hFloor).mono fun n hn ↦ physicalOrdinaryReachedWindow_rare_telescope_inputs hm (hr₀ n) hα (U n) (q n)
      (show first n+span n < N n from (hSum n).le.trans_lt hn.1.1) (hWin n)
      (fun j hj v w hv hw ↦ (hWin n).rough j hj.le v w
        ⟨hv.1,hv.2.trans_eq (if_neg hj.ne).symm⟩ ⟨hn.2 w hw,hw.2⟩)
      (hn.1.2.2.1.trans_eq (congrArg (fun j : ℕ ↦ ((j+1:ℕ):ℝ)*Real.log a) (hSum n)).symm)
  have hYeq : ∀ᶠ n in atTop, ∀ p,
      G n (ordinaryEffectivePath hm (r₀ n) (physicalScreeningOnSchedulePrefix m hm
        (U n) (q n) ((Nat.le_add_right (first n) (span n)).trans (hN n))).operator (start n) p) = Y n p := by
    filter_upwards [hFirst] with n hn
    intro p
    have he := physicalScreeningOnSchedulePrefix_congr_index m hm (U n) (q n)
      ((Nat.le_add_right (first n) (span n)).trans (hN n)) (hHead n) hn
    exact congrArg (fun U' : ScreeningPotentialSection _ ↦ G n (ordinaryEffectivePath hm (r₀ n) U'.operator (start n) p)) he
  have hXeq (n : ℕ) (p : Ω × (Fin (N n) → UnitTorusCandidate)) :
      G n (ordinaryEffectivePath hm (r₀ n) (physicalScreeningOnSchedulePrefix m hm
        (U n) (q n) (hN n)).operator (stop n) p) = X n p := by
    have he := physicalScreeningOnSchedulePrefix_congr_index m hm (U n) (q n) (hN n) (hCut n) (hSum n)
    exact congrArg (fun U' : ScreeningPotentialSection _ ↦ G n (ordinaryEffectivePath hm (r₀ n) U'.operator (stop n) p)) he
  have hLocal := hTest q first span hN L r₀ ε start stop T clamp C₀ hr₀ hε hClamp hL hb
    (hB.mono fun _ h ↦ h.2.2.2) hClocks
    (hRead.mono fun _ h ↦ h.1) (hRead.mono fun _ h ↦ h.2.1) (hRead.mono fun _ h ↦ h.2.2.1)
    (hRead.mono fun _ h ↦ h.2.2.2.1) (hRead.mono fun _ h ↦ h.2.2.2.2.1)
    (hRead.mono fun _ h ↦ h.2.2.2.2.2) w f k s s (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) Z hResid hCstart hMstart
  let Y' (n : ℕ) p := G n (ordinaryEffectivePath hm (r₀ n) (physicalScreeningOnSchedulePrefix m hm
    (U n) (q n) ((Nat.le_add_right (first n) (span n)).trans (hN n))).operator (start n) p)
  have hStart' : ∀ᶠ n in atTop, (μ n).real {p | Cstart*((1+|Real.log (b n)|)^4*(1/Real.sqrt (L n)+(b n)^2)+(b n)^3) <
      |centeredKernelStatistic (μ n) (Y' n) p-Z n p|} ≤ Mstart*Real.exp (-(J*(L n))) := by
    filter_upwards [hStartRate,hYeq] with n hn he
    rw [show Y' n = Y n from funext he]
    exact hn
  obtain ⟨E,J',hJ',hE,hTail⟩ := hLocal hStart' (hMean.congr fun n ↦ integral_congr_ae (.of_forall (fun p ↦ (hXeq n p).symm)))
  refine ⟨E,J',hJ',hE,hTail.mono fun n hn ↦ ?_⟩
  let X' p := G n (ordinaryEffectivePath hm (r₀ n) (physicalScreeningOnSchedulePrefix m hm
    (U n) (q n) (hN n)).operator (stop n) p)
  change μ n {p | C*(η n)^2*(1+|Real.log (η n)|)^4+E n < ‖X' p-Z n p‖} ≤ _ at hn
  rw [show X' = X n from funext (hXeq n)] at hn
  exact hn

end FixedMass
