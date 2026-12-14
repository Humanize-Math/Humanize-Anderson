import FixedMass.PhysicalNonlinearMeshRates
import FixedMass.PhysicalNonlinearIntervalIdentity
import FixedMass.TerminalGoodEvent

/-! Actual grid sizes for each logarithmic screening interval and the
number of geometric scales above the cutoff in §5.2. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

theorem exists_nonlinear_interval_grid {r₀ a b α : ℝ} (hr₀ : 0 < r₀) (hα : 0 ≤ α) (hab : a ≤ b)
    (hLength : b-a ≤ Real.log (4/3)) (hHalf : r₀*Real.exp b ≤ 1/2)
    (hπ : 2*Real.pi*(r₀*Real.exp b) ≤ 1) (hTime : 4*(α*(r₀*Real.exp b)^2) ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ (r₀*Real.exp b)/2 ≤ 1/(N:ℝ) ∧ 1/(N:ℝ) ≤ r₀*Real.exp b ∧
      ∀ s ∈ Ioc a b, let ρ := r₀*Real.exp s;
        1/(N:ℝ) ≤ ρ ∧ ρ ≤ r₀*Real.exp b ∧ ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1 := by
  let ρa := r₀*Real.exp a
  let ρb := r₀*Real.exp b
  have ha : 0 < ρa := mul_pos hr₀ (Real.exp_pos _)
  have hMon : Monotone (fun s : ℝ ↦ r₀*Real.exp s) := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hr₀.le
  have hab' : ρa ≤ ρb := hMon hab
  have hRatio : ρb ≤ (4/3)*ρa := by
    have h := Real.exp_le_exp.mpr hLength
    rw [Real.exp_log (by norm_num : (0:ℝ) < 4/3),Real.exp_sub] at h
    have hExp := (div_le_iff₀ (Real.exp_pos a)).1 h
    exact (mul_le_mul_of_nonneg_left hExp hr₀.le).trans_eq (by dsimp only [ρa]; ring)
  let N := ⌈1/ρa⌉₊
  have hNle : 1/ρa ≤ (N:ℝ) := Nat.le_ceil _
  have hNpos : 0 < (N:ℝ) := (div_pos zero_lt_one ha).trans_le hNle
  have hN₀ : 0 < N := by exact_mod_cast hNpos
  have hNhi : 1/(N:ℝ) ≤ ρa :=
    (div_le_iff₀ hNpos).2 (by simpa only [mul_comm] using (div_le_iff₀ ha).1 hNle)
  have hNρa : (N:ℝ)*ρa ≤ 1+ρa := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ 1/ρa by positivity)).le ha.le
    rwa [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at h
  have hNρb : (N:ℝ)*ρb ≤ 2 := by
    have h₀ : ρa ≤ 1/2 := hab'.trans hHalf
    have h₁ := mul_le_mul_of_nonneg_left hRatio hNpos.le
    nlinarith only [hNρa,h₀,h₁]
  have hNlo : ρb/2 ≤ 1/(N:ℝ) := (le_div_iff₀ hNpos).2 (by nlinarith only [hNρb])
  refine ⟨N,hN₀,hNlo,hNhi.trans hab',?_⟩
  intro s hs
  have hUpper : r₀*Real.exp s ≤ ρb := hMon hs.2
  exact ⟨hNhi.trans (hMon hs.1.le),hUpper,hUpper.trans hHalf,
    (mul_le_mul_of_nonneg_left hUpper (by positivity)).trans hπ,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos hr₀ (Real.exp_pos s)).le hUpper 2) hα) (by norm_num)).trans hTime⟩

theorem nonlinear_geometric_schedule_count_le {L η δ c : ℝ} (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hδ : 0 < δ) (hc : 0 < c) (s : Finset ℕ)
    (hScale : ∀ j ∈ s, c*L^(-(20:ℝ)) ≤ η*Real.exp (-δ*(j:ℝ))) :
    (s.card:ℝ) ≤ 1+(|Real.log c|+20*Real.log L)/δ := by
  let M := (|Real.log c|+20*Real.log L)/δ
  have hM : 0 ≤ M := div_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg hL))) hδ.le
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hRange (j : ℕ) (hj : j ∈ s) : (j:ℝ) ≤ M := by
    have h := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hL₀ _)) (hScale j hj)
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hL₀ _).ne',Real.log_rpow hL₀,
      Real.log_mul hη.ne' (Real.exp_pos _).ne',Real.log_exp] at h
    refine (le_div_iff₀ hδ).2 ?_
    have hηlog := Real.log_nonpos hη.le hη₁
    linarith only [h,hηlog,neg_abs_le (Real.log c)]
  have hs : s ⊆ Finset.range (⌊M⌋₊+1) := by
    intro j hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_floor_iff hM).2 (hRange j hj)))
  calc
    _ ≤ ((Finset.range (⌊M⌋₊+1)).card:ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ = (⌊M⌋₊:ℝ)+1 := by simp
    _ ≤ _ := by linarith only [Nat.floor_le hM]

theorem nonlinear_schedule_logBudget_le {L q z c strength : ℝ} (hL : 1 ≤ L)
    (hc : 0 < c) (hg : 0 < strength) (hq : c*L^(-(20:ℝ)) ≤ q) (hq₁ : q ≤ 1)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hz : roughThreshold strength L k₀ ≤ z) (hz₁ : z ≤ 1) :
    1+|Real.log q|+|Real.log z| ≤ (1+|Real.log c|+20+|Real.log strength|+1/2)*(1+Real.log L) := by
  have hqLog := nonlinear_abs_log_le_of_lower_power hL hc (by norm_num : (0:ℝ) ≤ 20) hq hq₁
  have hzLow : strength*L^(-(1/2:ℝ)) ≤ z := by
    refine (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (n := k₀) (le_add_of_nonneg_right (Real.log_nonneg hL)))).trans ?_
    simpa only [roughThreshold,show -(1/2:ℝ) = -1/2 by ring] using hz
  have hzLog := nonlinear_abs_log_le_of_lower_power hL hg (by norm_num : (0:ℝ) ≤ 1/2) hzLow hz₁
  nlinarith only [hqLog,hzLog,Real.log_nonneg hL]

end FixedMass
