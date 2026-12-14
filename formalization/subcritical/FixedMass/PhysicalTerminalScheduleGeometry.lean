import FixedMass.PhysicalTerminalCovarianceClock
import FixedMass.PhysicalCandidateScheduleBound

/-! The geometric screening schedule at the manuscript's terminal
radius, with the actual last partial clock piece and locality reach. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Topology

noncomputable section
namespace FixedMass

def physicalScreeningPrefixes {n : ℕ} (q : Fin n → ScreeningRadius) (fallback : ScreeningRadius)
    (j : ℕ) : Fin j → ScreeningRadius :=
  if h : j ≤ n then q ∘ Fin.castLE h else fun _ ↦ fallback

theorem physicalScreeningPrefixes_of_le {n : ℕ} (q : Fin n → ScreeningRadius) (fallback : ScreeningRadius)
    {j : ℕ} (hj : j ≤ n) : physicalScreeningPrefixes q fallback j = q ∘ Fin.castLE hj := dif_pos hj

set_option maxHeartbeats 2300000 in
theorem eventually_physicalTerminalSchedule_geometry (φ : UnitTorusMollifier) {c a α δ B : ℝ}
    (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hStep : a^2 ≤ 1+δ/2) :
    ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let Q := physicalScreeningPrefixes q ⟨r₀,h₀,B*r₀,δ⟩
      let t (j : ℕ) := (j : ℝ)*Real.log a
      let S := terminalPhysicalClock c ε
      let r (s : ℝ) := Real.exp s*r₀
      let last (j : ℕ) := Q (j+1) (Fin.last j)
      let β (j : ℕ) := if j=n then S else t (j+1)
      let G := (5/2)*B*(a/(a-1))+φ.radius/c
      r₀ ≤ rFinal ∧ r S = rFinal ∧ (r S)^2 ≤ 1/2 ∧ rFinal ≤ 1 ∧ 2*Real.pi*rFinal ≤ 1 ∧ B*rFinal ≤ 1 ∧
      4*(α*rFinal^2) ≤ 1 ∧ StrictMono t ∧ t 0 = 0 ∧ t n ≤ S ∧ S < t (n+1) ∧ S ≤ logCutoff ε ∧
      (n : ℝ) ≤ logCutoff ε/Real.log a ∧
      (∀ j < n, Q (j+1) ∘ Fin.castSucc = Q j) ∧
      (∀ j < n, (last j).radius = r (t (j+1))) ∧
      (∀ j ≤ n, (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2) ∧
      (∀ j < n, 2*Real.pi*(last j).radius ≤ 1 ∧ 4*(α*(last j).radius^2) ≤ 1 ∧
        (last j).width = B*(last j).radius ∧ (last j).width ≤ 8 ∧ 0 < (last j).delta ∧
        screeningScheduleInputReach (Q (j+1))+ε*φ.radius ≤ G*(last j).radius) := by
  have hπ : ∀ᶠ ε in cutoffFilter, 2*Real.pi*terminalPhysicalRadius ε ≤ 1 :=
    ((by simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2*Real.pi)) :
      Tendsto (fun ε ↦ 2*Real.pi*terminalPhysicalRadius ε) cutoffFilter (𝓝 0)).eventually_le_const (by norm_num)
  have hWidth : ∀ᶠ ε in cutoffFilter, B*terminalPhysicalRadius ε ≤ 1 :=
    ((by simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul B) :
      Tendsto (fun ε ↦ B*terminalPhysicalRadius ε) cutoffFilter (𝓝 0)).eventually_le_const (by norm_num)
  have hSq : Tendsto (fun ε ↦ (terminalPhysicalRadius ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using tendsto_terminalPhysicalRadius_zero.pow 2
  have hTime : ∀ᶠ ε in cutoffFilter, 4*(α*(terminalPhysicalRadius ε)^2) ≤ 1 :=
    ((by simpa only [mul_zero] using (hSq.const_mul α).const_mul 4) :
      Tendsto (fun ε ↦ 4*(α*(terminalPhysicalRadius ε)^2)) cutoffFilter (𝓝 0)).eventually_le_const (by norm_num)
  filter_upwards [eventually_terminalPhysicalClock_mem hc,hπ,hWidth,hTime,hSq.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with ε hClock hπ' hWidth' hTime' hHalf
  intro hε r₀ rFinal h₀ n q Q t S r last β G
  have hr : r S = rFinal := terminalPhysicalClock_radius_eq hc hε
  have hS : 0 ≤ S := hClock.1
  have hrF : r₀ ≤ rFinal := hr ▸ le_mul_of_one_le_left h₀.le (Real.one_le_exp_iff.mpr hS)
  have hF : rFinal ≤ 1 := terminalPhysicalRadius_le_one ε
  have ht : StrictMono t := fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (Real.log_pos ha)
  have ht₀ : t 0 = 0 := by simp only [t,Nat.cast_zero,zero_mul]
  have hR (j : ℕ) : r (t j) = screeningRadius r₀ a j := by
    dsimp only [r,t,screeningRadius]
    rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans ha),mul_comm]
  have hMon : Monotone r := fun _ _ hij ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hij) h₀.le
  have hStrict : StrictMono r := fun _ _ hij ↦ mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hij) h₀
  obtain ⟨hLo,hHi⟩ := screeningCount_brackets h₀ ha hrF
  have htN : t n ≤ S := hStrict.le_iff_le.mp ((hR n).le.trans (hLo.trans hr.ge))
  have htN' : S < t (n+1) := hStrict.lt_iff_lt.mp (hr.le.trans_lt (hHi.trans_le (hR (n+1)).ge))
  have hCount : (n : ℝ) ≤ logCutoff ε/Real.log a := screeningCount_le_logCost h₀ ha hrF hClock.2
  have hLast (j : ℕ) (hj : j < n) : last j = q ⟨j,hj⟩ := by
    dsimp only [last,Q]
    rw [physicalScreeningPrefixes_of_le q _ hj]
    exact congrArg q (Fin.ext rfl)
  have hQ (j : ℕ) (hj : j < n) : Q (j+1) ∘ Fin.castSucc = Q j := by
    dsimp only [Q]
    rw [physicalScreeningPrefixes_of_le q _ hj,physicalScreeningPrefixes_of_le q _ hj.le]
    funext i
    exact congrArg q (Fin.ext rfl)
  have hRad (j : ℕ) (hj : j < n) : (last j).radius = r (t (j+1)) := by
    rw [hLast j hj,hR]
    rfl
  have hRatio (j : ℕ) (hj : j ≤ n) : (r (β j))^2 ≤ (1+δ/2)*(r (t j))^2 := by
    have hβ : β j ≤ t (j+1) := by
      by_cases h : j=n
      · simpa only [β,if_pos h,h] using htN'.le
      · simp only [β,if_neg h,le_refl]
    refine (pow_le_pow_left₀ (mul_pos (Real.exp_pos _) h₀).le (hMon hβ) 2).trans ?_
    rw [hR,hR,show screeningRadius r₀ a (j+1)^2 = a^2*screeningRadius r₀ a j^2 by
      simp only [screeningRadius,pow_succ]; ring]
    exact mul_le_mul_of_nonneg_right hStep (sq_nonneg _)
  refine ⟨hrF,hr,hr ▸ hHalf,hF,hπ',hWidth',hTime',ht,ht₀,htN,htN',hClock.2,hCount,hQ,hRad,hRatio,?_⟩
  intro j hj
  have hSmall : (last j).radius ≤ rFinal := (hRad j hj).le.trans ((hMon ((ht.monotone hj).trans htN)).trans_eq hr)
  have hRlast : r₀ ≤ (last j).radius := by
    rw [hRad j hj,hR]
    exact le_mul_of_one_le_right h₀.le (one_le_pow₀ ha.le)
  have hWidth'' : (last j).width = B*(last j).radius := by rw [hLast j hj]; rfl
  have hDelta : (last j).delta = δ := by rw [hLast j hj]; rfl
  have hReach : screeningScheduleInputReach (Q (j+1)) ≤ (5/2)*B*(a/(a-1))*(last j).radius := by
    have hSum := sum_screeningRadius_succ_mul (r₀ := r₀) (a := a) (j+1)
    have hSum' : (∑ i ∈ Finset.range (j+1),screeningRadius r₀ a (i+1)) ≤
        (a/(a-1))*screeningRadius r₀ a (j+1) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr ha)]
      rw [mul_comm _ (a-1),hSum]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (show 0 ≤ r₀ from h₀.le)) (zero_lt_one.trans ha).le
    rw [hRad j hj,hR,show (5/2)*B*(a/(a-1))*screeningRadius r₀ a (j+1) =
      ((5/2)*B)*((a/(a-1))*screeningRadius r₀ a (j+1)) by ring]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hSum' (by positivity))
    dsimp only [screeningScheduleInputReach,Q]
    rw [physicalScreeningPrefixes_of_le q _ hj,Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    change (5/2)*max 0 (B*screeningRadius r₀ a (i.val+1)) = _
    rw [max_eq_right (mul_nonneg hB (screeningRadius_pos h₀ (zero_lt_one.trans ha) _).le)]
    ring
  have hNoise : ε*φ.radius ≤ (φ.radius/c)*(last j).radius := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    have h := mul_le_mul_of_nonneg_left hRlast φ.radius_nonneg
    dsimp only [r₀] at h
    nlinarith only [h]
  refine ⟨(mul_le_mul_of_nonneg_left hSmall (by positivity)).trans hπ',?_,hWidth'',?_,hDelta.symm ▸ hδ,?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (last j).radius_pos.le hSmall 2) hα.le) (by norm_num)).trans hTime'
  · rw [hWidth'']
    exact ((mul_le_mul_of_nonneg_left hSmall hB).trans hWidth').trans (by norm_num)
  · exact (add_le_add hReach hNoise).trans_eq (by dsimp only [G]; ring)

end FixedMass
