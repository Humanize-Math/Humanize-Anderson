import FixedMass.PhysicalMarkedReachedStageRate
import FixedMass.PhysicalMarkedEndpointTelescope
import FixedMass.PhysicalMarkedGeometricBudget
import FixedMass.PhysicalSmallThresholdGeometricWindows

/-! All completed marked test blocks, including the first partially
traversed interval, are evaluated on a single reached product sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedReachedProbeUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_reachedProbe_exclusions
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
    (η : ℕ → ℝ) (hη : ∀ j, b*(a⁻¹)^j ≤ η j ∧ η j ≤ (a⁻¹)^j)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
    (F K : ℕ → ℕ → Unit → C(UnitTorus, ℝ)) (w : ℕ → Unit → ℝ)
    (C : ℕ → ℝ) (hC : ∀ k, 0 < C k) :
    let c (i : ℕ) := (i:ℝ)*Real.log a
    let R n := r₀ n*Real.exp (T n)
    let start n := max 0 (T n-20*Real.log (L n))
    let cut (j n : ℕ) := N n-j
    let U n := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let t (j n : ℕ) (_ : Unit) := α*cutoffTime (r₀ n) (c (cut j n))
    let ht (j n : ℕ) (_ : Unit) := (mul_pos hα (cutoffTime_pos (hr₀ n) (c (cut j n)))).le
    let test (k j n : ℕ) := physicalMixedHeatTensorFunctional (w n) (F k n) (K k n)
      (t j n) (t j n) (ht j n) (ht j n)
    let raw (k j n i : ℕ) (s : ℝ) p := test k j n
      (effectiveMarked (cutoffGreenLog m hm (r₀ n) s)
        ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (Nat.min_le_right i (N n))).operator p))
    let Z (k j n : ℕ) := centeredKernelStatistic (M n) (raw k j n (cut j n) (c (cut j n)))
    let A₀ (k j n : ℕ) := centeredKernelStatistic (M n) (raw k j n (head n) (start n))
    (∀ n, PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate rareRate A (floor n) z₁ (T n) (U n) (q n)) →
    (∀ᶠ n in atTop, 0 ≤ roughThreshold strength (L n) k₀ ∧
      floor n ≤ roughThreshold strength (L n) k₀ ∧ roughThreshold strength (L n) k₀ ≤ z₁) →
    Tendsto (fun n => r₀ n/R n) atTop (𝓝 0) →
    (∀ n, c (head n) ≤ start n ∧ start n < c (head n+1)) →
    (∀ j, 1 ≤ j → Tendsto (fun n => r₀ n*Real.exp (c (cut j n))/R n) atTop (𝓝 (η j))) →
    (∀ k j, 1 ≤ j → ∀ᶠ n in atTop, ∀ v ≤ c (cut j n), ∀ x y,
      ‖physicalResidualTensorTest (w n) (F k n) (K k n) (t j n) (t j n) (α*cutoffTime (r₀ n) v) (x,y)‖
        ≤ C k/(R n)^4*coarsePolynomialWeight (R n) x) →
    (∀ k j, 1 ≤ j → ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∃ P₀ ≥ 0, ∀ᶠ n in atTop,
      (M n) {p | E n < ‖A₀ k j n p‖} ≤ ENNReal.ofReal (P₀*Real.exp (-((J+1)*L n)))) →
    ∃ Bad : ℕ → ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate)),
      (∀ k, ∃ d > I, ∀ᶠ n in atTop, M n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*L n))) ∧
      ∀ (θ : ℕ → ℕ) (p : ∀ n, Ω × (Fin (N (θ n)) → UnitTorusCandidate)), StrictMono θ →
        (∀ k, ∀ᶠ n in atTop, p n ∉ Bad k (θ n)) →
        ∀ k, Tendsto (fun v : ℕ × ℕ => Z k v.1 (θ v.2) (p v.2)) rareIteratedLimit (𝓝 0) := by
  intro c R start cut U M t ht test raw Z A₀ hWin hFloor hMicro hBracket hLim hTest hStart
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hc : Monotone c := fun _ _ hab => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (Real.log_pos ha).le
  have hT (n : ℕ) : 0 ≤ T n := (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos ha).le).trans (hWin n).clock_lower
  have hCut (j n : ℕ) : c (cut j n) ≤ T n := (hc (Nat.sub_le _ _)).trans (hWin n).clock_lower
  obtain ⟨Dcount,hDcount,hBudget⟩ := physicalMarked_reversed_stage_budget ha hb
    L r₀ T hL₀ hr₀ hL η hη head cut hMicro hBracket (fun j _ n => hCut j n) hLim
  obtain ⟨Dstage,hDstage,hStage⟩ := eventually_measure_physicalMarked_reachedStage_rate (P := P)
    hm hδ hα hα' hRate hA hz₁ hH zero_lt_one (show 0 < J+1 from add_pos hJ₀ zero_lt_one) hB hRareRate ha
  let Z' k j n p := if 1 ≤ j then Z k j n p else 0
  let A' k j n p := if 1 ≤ j then A₀ k j n p else 0
  let count j n := if 1 ≤ j then cut j n-head n else 0
  let ω (n i : ℕ) := max (start n) (c i)
  let u j i n := r₀ n*Real.exp (c (cut j n-i))/R n
  let D k j i n := centeredKernelStatistic (M n) (fun p =>
    raw k j n (cut j n-(i-j)) (ω n (cut j n-(i-j))) p -
    raw k j n (cut j n-(i-j+1)) (ω n (cut j n-(i-j+1))) p)
  have hStart' (k j : ℕ) : ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∃ P₀ ≥ 0, ∀ᶠ n in atTop,
      (M n) {p | E n < ‖A' k j n p‖} ≤ ENNReal.ofReal (P₀*Real.exp (-((J+1)*L n))) := by
    by_cases hj : 1 ≤ j
    · simpa only [A',if_pos hj] using hStart k j hj
    · exact ⟨fun _ => 0,tendsto_const_nhds,0,le_rfl,.of_forall fun _ => by simp [A',hj]⟩
  choose E hE P₀ hP₀ hStart' using hStart'
  let Pref k j := max (P₀ k j) 5
  have hPref k j : 0 ≤ Pref k j := (show (0:ℝ) ≤ 5 by norm_num).trans (le_max_right _ _)
  have hWin' (n : ℕ) (hFloor' : floor n ≤ roughThreshold strength (L n) k₀) :
      PhysicalOrdinaryReachedWindow P hm (hr₀ n) hα (L n) δ a B H (ε n*φ.radius)
        rate rareRate A (roughThreshold strength (L n) k₀) z₁ (T n) (U n) (q n) := by
    let W := hWin n
    exact ⟨W.clock_lower,W.clock_upper,W.radius_le_half,W.radius_periodic,W.heat_time_small,
      W.heat_periodic,W.stage_geometry,W.input_reach,W.gap,
      fun i hi v z hv hz => W.rough i hi v z hv ⟨hFloor'.trans hz.1,hz.2⟩,W.activation⟩
  have hGeo (n i : ℕ) (hi₀ : head n ≤ i) (hstartT : start n ≤ T n) :
      ω n i ∈ Icc (c i) (if i=N n then T n else c (i+1)) := by
    refine ⟨le_max_right _ _,max_le ?_ ?_⟩
    · by_cases hi : i=N n
      · simpa only [hi,if_pos rfl] using hstartT
      · rw [if_neg hi]
        exact (hBracket n).2.le.trans (hc (Nat.succ_le_succ hi₀))
    · by_cases hi : i=N n
      · simpa only [hi,if_pos rfl] using (hWin n).clock_lower
      · simpa only [if_neg hi] using hc (Nat.le_succ i)
  have hStartLow := eventually_physicalRare_relative_start_log_bound L r₀ T hL₀ hr₀ hL (.of_forall hT)
  have hCounts (j : ℕ) : ∀ᶠ n in atTop, (count j n:ℝ) ≤ Dcount*(1+Real.log (L n)) := by
    by_cases hj : 1 ≤ j
    · exact (hBudget j hj).mono fun n hn => by simpa only [count,if_pos hj] using hn.2.2.1
    · filter_upwards [hL.eventually_ge_atTop (1:ℝ)] with n hn
      simpa only [count,if_neg hj,Nat.cast_zero] using
        mul_nonneg hDcount (add_nonneg zero_le_one (Real.log_nonneg hn))
  have hRadial (j : ℕ) : ∀ᶠ n in atTop, ∀ i < count j n,
      (b/2)*(a⁻¹)^(j+i) ≤ u j i n ∧ u j i n ≤ 2*(a⁻¹)^(j+i) := by
    by_cases hj : 1 ≤ j
    · exact (hBudget j hj).mono fun n hn => by simpa only [count,if_pos hj] using hn.2.2.2
    · exact .of_forall fun _ i hi => False.elim (Nat.not_lt_zero i (by simpa only [count,if_neg hj] using hi))
  have hTel (k j : ℕ) : ∀ᶠ n in atTop, ∀ p,
      Z' k j n p = A' k j n p+∑ i ∈ Finset.range (count j n),D k j (j+i) n p := by
    by_cases hj : 1 ≤ j
    · filter_upwards [hBudget j hj] with n hn p
      have hHeadEq : ω n (head n) = start n := max_eq_left (hBracket n).1
      have hCutEq : ω n (cut j n) = c (cut j n) := max_eq_right hn.2.1.le
      change max (start n) ((head n:ℝ)*Real.log a) = start n at hHeadEq
      change max (start n) ((cut j n:ℝ)*Real.log a) = c (cut j n) at hCutEq
      have hGap (i : ℕ) (hi : i ∈ Finset.Icc (head n) (cut j n)) :=
        ae_physicalScreeningOnSchedulePrefix_gapOn_of_valid (P := P) hm (L n) (U n) (q n)
          (Nat.min_le_right i (N n)) (fun v => r₀ n*Real.exp v)
          (fun v => mul_pos (hr₀ n) (Real.exp_pos v)) ({ω n i} : Set ℝ) (by
            intro p v hv
            have hi₀ := (Finset.mem_Icc.mp hi).1
            have hi₁ := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
            have heq : min i (N n) = i := min_eq_left hi₁
            simp only [mem_singleton_iff] at hv
            subst v
            have hh := hGeo n i hi₀ (hn.2.1.le.trans (hCut j n))
            have h := hWin n |>.gap _ (Nat.min_le_right i (N n)) (ω n i)
              (by simpa only [heq] using hh) p
            exact h)
      have hGap' (i : ℕ) (hi : i ∈ Finset.Icc (head n) (cut j n)) :
          ∀ᵐ p ∂M n,physicalScreeningGapAt m hm (mul_pos (hr₀ n) (Real.exp_pos (ω n i))) δ
            ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (Nat.min_le_right i (N n))).operator p) :=
        (hGap i hi).mono fun p hp => hp _ (mem_singleton _)
      have h := physicalMarked_reverse_reached_endpoint_sum (P := P) hm hδ (hr₀ n) (L n) a (start n)
        (U n) (q n) (head n) (cut j n) hn.1 (Nat.sub_le _ _) (w n) (F k n) (K k n) (t j n) (t j n)
        (ht j n) (ht j n) hGap' p
      simpa only [Z',A',if_pos hj,Z,A₀,D,count,ω,hHeadEq,hCutEq,Nat.add_sub_cancel_left] using h
    · exact .of_forall fun n p => by simp [Z',A',count,hj]
  have hBlocks (k j : ℕ) : ∀ᶠ n in atTop, ∀ i < count j n,
      (M n) {p | (Dstage*C k)*(roughThreshold strength (L n) k₀+(u j i n)^2*(1+|Real.log (u j i n)|)^4+
        (u j i n)^3) < ‖D k j (j+i) n p‖} ≤ ENNReal.ofReal (Pref k j*Real.exp (-((J+1)*L n))) := by
    by_cases hj : 1 ≤ j
    · filter_upwards [hL.eventually hStage,hBudget j hj,hFloor,hStartLow,hTest k j hj] with n hs hn hf hSL hψ i hi
      have hi' : i < cut j n-head n := by simpa only [count,if_pos hj] using hi
      have hCN : cut j n ≤ N n := Nat.sub_le _ _
      let l : Fin (N n) := ⟨cut j n-(i+1),by omega⟩
      have hl₀ : head n ≤ l.val := by dsimp only [l]; omega
      have hl₁ : l.val+1 = cut j n-i := by dsimp only [l]; omega
      have hMax : ω n (cut j n-i) = c (cut j n-i) := by
        apply max_eq_right
        rw [← hl₁]
        exact (hBracket n).2.le.trans (hc (Nat.succ_le_succ hl₀))
      have hObs : c (l.val+1) ≤ c (cut j n) := hc (hl₁.trans_le (Nat.sub_le _ _))
      have hLo : 1*(L n)^(-(20:ℝ)) ≤ r₀ n*Real.exp (c (l.val+1))/R n := by
        rw [one_mul]
        refine hSL.2.1.trans (div_le_div_of_nonneg_right ?_ (mul_pos (hr₀ n) (Real.exp_pos _)).le)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((hBracket n).2.le.trans (hc (Nat.succ_le_succ hl₀)))) (hr₀ n).le
      have hOrder : ω n l.val ≤ c (l.val+1) := max_le
        ((hBracket n).2.le.trans (hc (Nat.succ_le_succ hl₀))) (hc (Nat.le_succ _))
      have hTLe : ∀ j' : Unit, α*cutoffTime (r₀ n) (c (l.val+1)) ≤ t j n j' :=
        fun _ => mul_le_mul_of_nonneg_left (monotone_cutoffTime (r₀ n) hObs) hα.le
      letI : Fact (0 < (1:ℝ)/(r₀ n*Real.exp (T n))) :=
        ⟨one_div_pos.mpr (mul_pos (hr₀ n) (Real.exp_pos _))⟩
      have h := hs φ WN (hClamp n) (hε n) (hr₀ n) hf.1 hf.2.2 strength (C₀ n) (q n) l
        (le_max_right (start n) (c l.val)) hOrder (w n) (F k n) (K k n) (t j n) (t j n)
        hTLe hTLe (hWin' n hf.2.1) hLo (hC k)
        (fun v hv => hψ v (hv.2.trans hObs))
      have hSame : D k j (j+i) n = centeredKernelStatistic (M n) (fun p =>
          raw k j n (l.val+1) (c (l.val+1)) p - raw k j n l.val (ω n l.val) p) := by
        simp only [D,Nat.add_sub_cancel_left,hl₁,hMax,l]
      let rRel := r₀ n*Real.exp (c (l.val+1))/R n
      let G (p : Ω × (Fin (N n) → UnitTorusCandidate)) :=
        test k j n (effectiveMarked (cutoffGreenLog m hm (r₀ n) (c (l.val+1)))
          ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) l.isLt).operator p)) -
        test k j n (effectiveMarked (cutoffGreenLog m hm (r₀ n) (ω n l.val))
          ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) l.isLt.le).operator p))
      have hEqR : rRel = u j i n := by simp only [rRel,u,hl₁]
      have he₀ := physicalScreeningOnSchedulePrefix_congr_index m hm (U n) (q n)
        (Nat.min_le_right l.val (N n)) l.isLt.le (min_eq_left l.isLt.le)
      have he₁ := physicalScreeningOnSchedulePrefix_congr_index m hm (U n) (q n)
        (Nat.min_le_right (l.val+1) (N n)) l.isLt (min_eq_left l.isLt)
      have hRead : D k j (j+i) n = centeredKernelStatistic (M n) G := by
        simpa only [raw,he₀,he₁,G] using hSame
      change (M n).real {p | Dstage*C k*(roughThreshold strength (L n) k₀+(1+|Real.log rRel|)^4*rRel^2+
        rRel^3) < |centeredKernelStatistic (M n) G p|} ≤ 5*Real.exp (-((J+1)*L n)) at h
      have hE : ENNReal.ofReal (5*Real.exp (-((J+1)*L n))) ≤
          ENNReal.ofReal (Pref k j*Real.exp (-((J+1)*L n))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right (P₀ k j) 5) (Real.exp_nonneg _))
      have hLimit := (ENNReal.ofReal_le_ofReal h).trans hE
      rw [ofReal_measureReal] at hLimit
      simpa only [hEqR,← hRead,Real.norm_eq_abs,mul_comm ((1+|Real.log (u j i n)|)^4) ((u j i n)^2)] using hLimit
    · exact .of_forall fun _ i hi => False.elim (Nat.not_lt_zero i (by simpa only [count,if_neg hj] using hi))
  obtain ⟨Bad,hBad,hLimit⟩ := exists_marked_geometric_fluctuation_exclusions M L hL hJ
    (show 0 < b/2 by positivity) (show (0:ℝ) < 2 by norm_num) (inv_pos.mpr ha₀) ((inv_lt_one₀ ha₀).2 ha)
    hStrength hDcount k₀ Z' A' D count u (fun k => Dstage*C k)
    (fun k => mul_nonneg hDstage (hC k).le) Pref hPref E hCounts hRadial hTel
    (fun k j => (hStart' k j).mono fun n hn => hn.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))) hBlocks hE
  refine ⟨Bad,hBad,fun θ p hθ hp k => (hLimit θ p hθ hp k).congr' ?_⟩
  have hj : ∀ᶠ v : ℕ × ℕ in rareIteratedLimit, 1 ≤ v.1 := by
    simpa only [rareIteratedLimit,Filter.eventually_curry_iff,Filter.eventually_const]
      using eventually_ge_atTop (1:ℕ)
  exact hj.mono fun v hv => if_pos hv

end FixedMass
