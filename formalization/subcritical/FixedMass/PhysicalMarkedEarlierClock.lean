import FixedMass.PhysicalTerminalScheduleGeometry
import FixedMass.ScaleBudget
import FixedMass.ContinuationMeanPrefix

/-! Moving back a fixed number of physical stages preserves the limiting
fraction of logarithmic time in the marked response. -/

open Filter Function PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem eventually_physicalMarked_focus_clock_le_logCutoff
    (φ : UnitTorusMollifier) {c a α δ B : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hStep : a^2 ≤ 1+δ/2) :
    ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      ∀ head < screeningCount (c*ε) a (terminalPhysicalRadius ε),
        ((head+1:ℕ):ℝ)*Real.log a ≤ logCutoff ε := by
  filter_upwards [eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep] with ε hGeo hε head hh
  obtain ⟨_,_,_,_,_,_,_,ht,_,hn,_,hS,_⟩ := hGeo hε
  exact ((ht.monotone hh).trans hn).trans hS

theorem tendsto_physicalMarked_earlierStage_clock_fraction
    (ε r : ℕ → ℝ) (head : ℕ → ℕ) {c a t : ℝ} (hc : 0 < c) (ha : 1 < a)
    (hε : ∀ n, 0 < ε n) (hL : Tendsto (fun n ↦ logCutoff (ε n)) atTop atTop)
    (hRadius : ∀ n, r n = screeningRadius (c*ε n) a (head n+1))
    (hClock : ∀ᶠ n in atTop, ((head n+1:ℕ):ℝ)*Real.log a ≤ logCutoff (ε n))
    (hFraction : Tendsto (fun n ↦ scaleFraction (ε n) c (r n)) atTop (𝓝 t)) (j : ℕ) :
    let stop (n : ℕ) := ((head n-j:ℕ):ℝ)*Real.log a
    (∀ᶠ n in atTop, stop n ≤ logCutoff (ε n)) ∧
    Tendsto (fun n ↦ stop n/logCutoff (ε n)) atTop (𝓝 t) := by
  intro stop
  let T (n : ℕ) := ((head n+1:ℕ):ℝ)*Real.log a
  have hL₀ : ∀ᶠ n in atTop, 0 < logCutoff (ε n) := hL.eventually (eventually_gt_atTop 0)
  have hLog (n : ℕ) : Real.log (r n/(c*ε n)) = T n := by
    have hR : r n/(c*ε n) = a^(head n+1) := by
      rw [hRadius,screeningRadius]
      field_simp [(mul_pos hc (hε n)).ne']
    rw [hR,Real.log_pow]
  have hFrac : Tendsto (fun n ↦ T n/logCutoff (ε n)) atTop (𝓝 t) := by
    apply hFraction.congr'
    filter_upwards [hClock,hL₀] with n hn hLn
    rw [scaleFraction,hLog,min_eq_right ((div_le_one hLn).2 hn)]
  have hDiff (n : ℕ) : 0 ≤ T n-stop n ∧ T n-stop n ≤ ((j:ℝ)+1)*Real.log a := by
    have hLower : ((head n-j:ℕ):ℝ) ≤ ((head n+1:ℕ):ℝ) := by exact_mod_cast (show head n-j ≤ head n+1 by omega)
    have hUpper : ((head n+1:ℕ):ℝ) ≤ ((head n-j:ℕ):ℝ)+(j:ℝ)+1 := by
      exact_mod_cast (show head n+1 ≤ head n-j+j+1 by omega)
    have hlog := (Real.log_pos ha).le
    dsimp only [T,stop]
    rw [← sub_mul]
    exact ⟨mul_nonneg (sub_nonneg.mpr hLower) hlog,
      mul_le_mul_of_nonneg_right (by linarith only [hUpper]) hlog⟩
  have hUpper : Tendsto (fun n ↦ (((j:ℝ)+1)*Real.log a)/logCutoff (ε n)) atTop (𝓝 (0:ℝ)) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero.comp hL).const_mul (((j:ℝ)+1)*Real.log a))
  have hSmall : Tendsto (fun n ↦ (T n-stop n)/logCutoff (ε n)) atTop (𝓝 (0:ℝ)) := by
    refine squeeze_zero' ?_ ?_ hUpper
    · exact hL₀.mono fun n hn ↦ div_nonneg (hDiff n).1 hn.le
    · exact hL₀.mono fun n hn ↦ div_le_div_of_nonneg_right (hDiff n).2 hn.le
  refine ⟨hClock.mono fun n hn ↦ (sub_nonneg.mp (hDiff n).1).trans hn,?_⟩
  have h := hFrac.sub hSmall
  rw [sub_zero] at h
  exact h.congr fun n ↦ by ring

theorem ContinuationData.earlierStage_entry {d : ContinuationData} {N head cut : ℕ}
    (hHead : head ≤ N) (hCut : cut ≤ head)
    (hInit : d.StrictRough (d.tailBefore 0 0))
    (hNext : ∀ i < N, d.tailBefore (i+1) 0 = d.tailDuringJump i 1)
    (hWeak : ∀ i ≤ N, d.History i → d.Rough (d.tailBefore i 0) →
      ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u)
    (hHistory : d.History head) (hMean : d.MeanPrefix head 1) :
    d.History cut ∧ d.MeanPrefix cut 0 ∧ d.weakBefore cut 0 := by
  have hCutN := hCut.trans hHead
  have hH : d.History cut := fun i hi ↦ hHistory i (hi.trans_le hCut)
  have hM : d.MeanPrefix cut 1 := by
    rcases hCut.lt_or_eq with h | h
    · exact ContinuationData.meanPrefix_earlier hMean h
    · exact h.symm ▸ hMean
  have hLeft : d.Rough (d.tailBefore cut 0) := by
    cases cut with
    | zero => exact d.rough_of_strict hInit
    | succ i =>
      rw [hNext i ((Nat.lt_succ_self i).trans_le hCutN)]
      exact (hH i (Nat.lt_succ_self i)).2.2 1 (by norm_num)
  exact ⟨hH,ContinuationData.meanPrefix_mono hM zero_le_one,hWeak cut hCutN hH hLeft 0 ⟨le_rfl,zero_le_one⟩⟩

end FixedMass
