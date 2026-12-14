import FixedMass.PhysicalNonlinearPointSplit

/-! A split interval of the geometric screening schedule has the
exact endpoint clocks used by the early and late concentration theorems. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem exists_physicalNonlinear_clockWindow {ℓ n : ℕ} {a start stop : ℝ} (ha : 1 < a)
    (hStart₀ : (ℓ:ℝ)*Real.log a ≤ start)
    (hStart₁ : start ≤ ((ℓ+1:ℕ):ℝ)*Real.log a)
    (hWindow : start ≤ stop)
    (hStop₀ : ((ℓ+n:ℕ):ℝ)*Real.log a ≤ stop)
    (hStop₁ : stop ≤ ((ℓ+n+1:ℕ):ℝ)*Real.log a) :
    ∃ A B : Fin (n+1) → ℝ, A 0 = start ∧ B (Fin.last n) = stop ∧ Monotone A ∧
      (∀ i : Fin n, B i.castSucc = A i.succ) ∧
      (∀ i, A i ≤ B i ∧ B i-A i ≤ Real.log a) ∧
      (∀ i, A i ∈ Icc start stop ∧ B i ∈ Icc start stop) ∧
      ∀ (r₀ : ℝ) (i : Fin n), cutoffTime r₀ (A i.succ) = screeningRadius r₀ a (ℓ+i.val+1)^2 := by
  let A := physicalScreeningSuffixLogTimes (ℓ := ℓ) (n := n) a start
  let B (i : Fin (n+1)) := if hi : i.val < n then A (Fin.succ ⟨i.val,hi⟩) else stop
  have hA₀ : A 0 = start := physicalScreeningSuffixLogTimes_zero a start
  have hB₀ : B (Fin.last n) = stop := by simp [B]
  have hA : Monotone A := physicalScreeningSuffixLogTimes_monotone ha.le hStart₁
  have hB (i : Fin n) : B i.castSucc = A i.succ := by
    change (if hi : i.val < n then A (Fin.succ ⟨i.val,hi⟩) else stop) = _
    rw [dif_pos i.isLt]
  have hALast₀ : ((ℓ+n:ℕ):ℝ)*Real.log a ≤ A (Fin.last n) := by
    by_cases hn : n = 0
    · simpa only [A,physicalScreeningSuffixLogTimes,Fin.val_last,hn,if_pos rfl,Nat.add_zero] using hStart₀
    · simp [A,physicalScreeningSuffixLogTimes,hn]
  have hALast₁ : A (Fin.last n) ≤ stop := by
    by_cases hn : n = 0
    · simpa only [A,physicalScreeningSuffixLogTimes,Fin.val_last,hn,if_pos rfl] using hWindow
    · simpa only [A,physicalScreeningSuffixLogTimes,Fin.val_last,if_neg hn] using hStop₀
  have hAWindow (i : Fin (n+1)) : A i ∈ Icc start stop :=
    ⟨hA₀ ▸ hA (Fin.zero_le i), (hA (Fin.le_last i)).trans hALast₁⟩
  refine ⟨A,B,hA₀,hB₀,hA,hB,?_,?_,?_⟩
  · intro i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val,hi⟩
      have hI : i = j.castSucc := Fin.ext rfl
      rw [hI,hB]
      exact ⟨hA (Fin.le_iff_val_le_val.mpr (Nat.le_succ j.val)),
        physicalScreeningSuffixLogTimes_step_length_le hStart₀ j⟩
    · have hI : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      rw [hI,hB₀]
      refine ⟨hALast₁,?_⟩
      have h := sub_le_sub hStop₁ hALast₀
      push_cast at h
      linarith only [h]
  · intro i
    refine ⟨hAWindow i,?_⟩
    by_cases hi : i.val < n
    · rw [show i = (⟨i.val,hi⟩ : Fin n).castSucc from Fin.ext rfl,hB]
      exact hAWindow _
    · rw [show i = Fin.last n from Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega),hB₀]
      exact ⟨hWindow,le_rfl⟩
  · intro r₀ i
    exact physicalScreeningSuffixLogTimes_cutoffTime r₀ (zero_lt_one.trans ha) i

theorem exists_physicalGeometricClock_prefix {a u v : ℝ} (ha : 1 < a) {N : ℕ}
    (hv₀ : 0 ≤ v) (hv : v ≤ u) (hN₁ : u ≤ ((N+1:ℕ):ℝ)*Real.log a) :
    ∃ ℓ ≤ N, (ℓ:ℝ)*Real.log a ≤ v ∧ v ≤ ((ℓ+1:ℕ):ℝ)*Real.log a := by
  let d := Real.log a
  have hd : 0 < d := Real.log_pos ha
  let ℓ := min N ⌊v/d⌋₊
  refine ⟨ℓ,min_le_left _ _,?_,?_⟩
  · have h : (ℓ:ℝ) ≤ (⌊v/d⌋₊:ℝ) := by exact_mod_cast min_le_right N ⌊v/d⌋₊
    exact (le_div_iff₀ hd).mp (h.trans (Nat.floor_le (div_nonneg hv₀ hd.le)))
  · by_cases h : N ≤ ⌊v/d⌋₊
    · dsimp only [ℓ]
      rw [min_eq_left h]
      exact hv.trans hN₁
    · dsimp only [ℓ]
      rw [min_eq_right (le_of_not_ge h),Nat.cast_add,Nat.cast_one]
      exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (v/d)) |>.le

theorem physicalNonlinearPoint_screened_initialClock {L r₀ u : ℝ} (hL : 0 < L) :
    r₀*Real.exp (u-20*Real.log L) = (L^(-(20:ℝ)))*(r₀*Real.exp u) := by
  rw [Real.exp_sub,Real.rpow_def_of_pos hL,show Real.log L*(-(20:ℝ)) = -(20*Real.log L) by ring,
    Real.exp_neg,div_eq_mul_inv]
  ac_rfl

theorem physicalNonlinearPoint_screened_initialClock_le_split {L u : ℝ} (hL : 2 ≤ L) :
    u-20*Real.log L ≤ physicalNonlinearPointSplitTime u := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) hL
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  dsimp only [physicalNonlinearPointSplitTime]
  linarith only [h,h₂]

theorem physicalNonlinearClockWindow_geometric_count
    {a r₀ R c₀ L : ℝ} (ha : 1 < a) (hr₀ : 0 < r₀) (hR : 0 < R) (hc₀ : 0 < c₀) (hL : 1 ≤ L)
    {ℓ n : ℕ} (hEnd : screeningRadius r₀ a (ℓ+n) ≤ R)
    (hScale : ∀ i : Fin n, c₀*L^(-(20:ℝ)) ≤ screeningRadius r₀ a (ℓ+i.val+1)/R) :
    (n:ℝ)+1 ≤ (2+(|Real.log c₀|+20)/Real.log a)*(1+Real.log L) := by
  let η := screeningRadius r₀ a (ℓ+n)/R
  have ha₀ := zero_lt_one.trans ha
  have hη : 0 < η := div_pos (screeningRadius_pos hr₀ ha₀ _) hR
  have hη₁ : η ≤ 1 := (div_le_one hR).mpr hEnd
  have hd := Real.log_pos ha
  have hSafe (j : ℕ) (hj : j ∈ Finset.range n) : c₀*L^(-(20:ℝ)) ≤ η*Real.exp (-Real.log a*(j:ℝ)) := by
    let i : Fin n := Fin.rev ⟨j,Finset.mem_range.mp hj⟩
    have h := hScale i
    rw [screeningRadius_suffix_reverse r₀ ha₀ hR] at h
    simpa only [i,Fin.rev_rev] using h
  have hCount : (n:ℝ) ≤ 1+(|Real.log c₀|+20*Real.log L)/Real.log a := by
    simpa only [Finset.card_range] using
      nonlinear_geometric_schedule_count_le hL hη hη₁ hd hc₀ (Finset.range n) hSafe
  have hLog := Real.log_nonneg hL
  refine (add_le_add_right hCount 1).trans ?_
  apply (mul_le_mul_right (show 0 < Real.log a from hd)).mp
  field_simp [hd.ne'] <;> nlinarith only [hLog,hd,mul_nonneg (abs_nonneg (Real.log c₀)) hLog,
    mul_nonneg hd.le hLog,abs_nonneg (Real.log c₀)]

theorem physicalNonlinearClockWindow_comparable_count
    {a r₀ R : ℝ} (ha : 1 < a) (hr₀ : 0 < r₀) (hR : 0 < R)
    {ℓ n : ℕ} (hEnd : screeningRadius r₀ a (ℓ+n) ≤ R)
    (hScale : ∀ i : Fin n, R/2 ≤ screeningRadius r₀ a (ℓ+i.val+1)) :
    (n:ℝ)+1 ≤ 2+|Real.log (1/2)|/Real.log a := by
  let η := screeningRadius r₀ a (ℓ+n)/R
  have ha₀ := zero_lt_one.trans ha
  have hη : 0 < η := div_pos (screeningRadius_pos hr₀ ha₀ _) hR
  have hη₁ : η ≤ 1 := (div_le_one hR).mpr hEnd
  have hSafe (j : ℕ) (hj : j ∈ Finset.range n) : 1/2 ≤ η*Real.exp (-Real.log a*(j:ℝ)) := by
    let i : Fin n := Fin.rev ⟨j,Finset.mem_range.mp hj⟩
    have h : 1/2 ≤ screeningRadius r₀ a (ℓ+i.val+1)/R := (le_div_iff₀ hR).mpr
      ((by ring : (1/2:ℝ)*R = R/2).le.trans (hScale i))
    rw [screeningRadius_suffix_reverse r₀ ha₀ hR] at h
    simpa only [i,Fin.rev_rev] using h
  have hCount : (n:ℝ) ≤ 1+|Real.log (1/2)|/Real.log a := by
    simpa only [Finset.card_range] using
      nonlinear_comparable_scale_count_le hη hη₁ (Real.log_pos ha) (Finset.range n) hSafe
  linarith only [hCount]

end FixedMass
