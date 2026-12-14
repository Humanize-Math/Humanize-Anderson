import FixedMass.ScreeningPeriodicGrid
import FixedMass.PhysicalTerminalRough

/-! The grid count on the spatial region affected by one translated input. -/

open Filter MeasureTheory PAM4D Set
open scoped Topology
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem exists_unitScreeningGrid_local_cover {b R : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hR : b ≤ R)
    (x : UnitTorus) :
    ∃ (N : ℕ) (J : Finset (Fin 4 → Fin N)), 0 < N ∧ 1 / (N : ℝ) ≤ b ∧ (N : ℝ) ≤ 2 / b ∧
      (∀ z ∈ Metric.closedBall x R, ∃ i ∈ J, z ∈ Metric.closedBall (unitScreeningGridCentre N i) b) ∧
      (J.card : ℝ) ≤ (11 * (R / b)) ^ 4 := by
  classical
  let N := ⌈1 / b⌉₊
  have hN₀ : 0 < N := by
    have h := (one_div_pos.mpr hb).trans_le (Nat.le_ceil (1 / b))
    exact_mod_cast h
  have hN : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have hNt : 1 / b ≤ (N : ℝ) := Nat.le_ceil _
  have hCover : 1 / (N : ℝ) ≤ b := by
    rw [div_le_iff₀ hN]
    simpa only [one_div,mul_comm b (N : ℝ),inv_mul_cancel₀ hb.ne'] using
      mul_le_mul_of_nonneg_right hNt hb.le
  have hb₀ : 1 ≤ 1 / b := (one_le_div hb).mpr hb₁
  have hCap : (N : ℝ) ≤ 2 / b := by
    have h := Nat.ceil_lt_add_one ((zero_le_one : (0 : ℝ) ≤ 1).trans hb₀)
    dsimp only [N]
    rw [show 2 / b = 1 / b + 1 / b by ring]
    linarith only [h,hb₀]
  have hR₀ : 0 ≤ R := hb.le.trans hR
  let K := ⌈(R + b) * (N : ℝ)⌉₊
  let J := Finset.univ.filter (fun i : Fin 4 → Fin N ↦ dist (unitScreeningGridCentre N i) x ≤ (K : ℝ) / (N : ℝ))
  have hReaches : R + b ≤ (K : ℝ) / (N : ℝ) := (le_div_iff₀ hN).mpr (Nat.le_ceil _)
  refine ⟨N,J,hN₀,hCover,hCap,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := unitScreeningGrid_cover hN₀ z
    have hCell := Metric.closedBall_subset_closedBall hCover hi
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hCell⟩
    have hD := Metric.mem_closedBall.mp hCell
    rw [dist_comm] at hD
    exact ((dist_triangle (unitScreeningGridCentre N i) z x).trans
      ((add_le_add hD (Metric.mem_closedBall.mp hz)).trans_eq (add_comm _ _))).trans hReaches
  · have hGrid := unitScreeningGrid_near_count hN₀ K x
    have hK : (K : ℝ) ≤ 5 * (R / b) := by
      have hCeil := (Nat.ceil_lt_add_one (mul_nonneg (add_nonneg hR₀ hb.le) hN.le)).le
      have hB : 1 ≤ R / b := (one_le_div hb).mpr hR
      calc
        _ ≤ (R + b) * (N : ℝ) + 1 := hCeil
        _ ≤ (2 * R) * (2 / b) + 1 := add_le_add_right
          (mul_le_mul (by linarith only [hR]) hCap hN.le (by positivity)) 1
        _ ≤ _ := by linarith only [hB, show 2 * R * (2 / b) = 4 * (R / b) by ring]
    have hB : 1 ≤ R / b := (one_le_div hb).mpr hR
    have hGrid' : (J.card : ℝ) ≤ (2 * (K : ℝ) + 1) ^ 4 := by exact_mod_cast hGrid
    exact hGrid'.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hK,hB]) 4)

private theorem inverse_radius_pow_le_of_microscopic {ε c r : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hr : c * ε ≤ r) (k : ℕ) : r⁻¹ ^ k ≤ c⁻¹ ^ k * Real.exp ((k : ℝ) * logCutoff ε) := by
  refine (pow_le_pow_left₀ (inv_nonneg.mpr ((mul_pos hc hε).le.trans hr))
    (inv_anti₀ (mul_pos hc hε) hr) k).trans_eq ?_
  have h : ε⁻¹ = Real.exp (logCutoff ε) := by
    calc
      _ = (Real.exp (-logCutoff ε))⁻¹ := congrArg Inv.inv (exp_neg_logCutoff hε).symm
      _ = _ := by rw [← Real.exp_neg,neg_neg]
  rw [mul_inv_rev,mul_pow,h,← Real.exp_nat_mul,mul_comm]

set_option maxHeartbeats 850000 in
theorem eventually_physicalRareCandidateWeight_budget {B c γ : ℝ} (hB : 0 < B) (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ ε in cutoffFilter, ∀ b I : ℝ, c * ε ≤ b → 2 * (1 - scaleFraction ε c b) + γ ≤ I →
      let L := logCutoff ε
      b⁻¹ ^ 2 * (((2 * (1 + 2 * B)) ^ 4 * L ^ 2) * Real.exp (-I * L) +
        Real.exp (-((B / 8) ^ 4 * L ^ 2))) ≤ c⁻¹ ^ 2 * ((2 * (1 + 2 * B)) ^ 4 + 1) := by
  let a := (B / 8) ^ 4
  have ha : 0 < a := by dsimp only [a]; positivity
  have hExp : ∀ᶠ L : ℝ in atTop, L ^ (2 : ℕ) * Real.exp (-γ * L) ≤ 1 := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 γ hγ
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast] using
      h.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hεOne,tendsto_logCutoff_atTop.eventually hExp,
    tendsto_logCutoff_atTop.eventually_ge_atTop (2/a)] with ε hε hε₁ hSmall hLarge
  intro b I hb hI L
  have hε₀ : 0 < ε := hε
  have hb₀ : 0 < b := (mul_pos hc hε₀).trans_le hb
  let C := (2 * (1 + 2 * B)) ^ 4
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 < L := logCutoff_pos hε₀ hε₁
  have hRa := scale_exponential_cost hε₀ hε₁ hc hb₀ (k := 2) (I := I) (γ := γ) (by simpa using hI)
  have hRare : b⁻¹ ^ 2 * (C * L ^ 2 * Real.exp (-I*L)) ≤ c⁻¹ ^ 2 * C := by
    calc
      _ = C * L ^ 2 * (b⁻¹ ^ 2 * Real.exp (-I*L)) := by ring
      _ ≤ C * L ^ 2 * (c⁻¹ ^ 2 * Real.exp (-γ*L)) := mul_le_mul_of_nonneg_left hRa (mul_nonneg hC (sq_nonneg _))
      _ = (c⁻¹ ^ 2 * C) * (L^2 * Real.exp (-γ*L)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hSmall
  have hAux : b⁻¹ ^ 2 * Real.exp (-(a * L ^ 2)) ≤ c⁻¹ ^ 2 := by
    have hE := inverse_radius_pow_le_of_microscopic hε₀ hc hb 2
    push_cast at hE
    calc
      _ ≤ (c⁻¹^2 * Real.exp (2*L)) * Real.exp (-(a * L^2)) :=
        mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)
      _ = c⁻¹ ^ 2 * Real.exp (2*L - a*L^2) := by rw [mul_assoc,← Real.exp_add,sub_eq_add_neg]
      _ ≤ _ := by
        apply mul_le_of_le_one_right (sq_nonneg _)
        apply Real.exp_le_one_iff.mpr
        have h := (div_le_iff₀ ha).mp hLarge
        have h' := mul_le_mul_of_nonneg_right h hL.le
        nlinarith only [h']
  change b⁻¹ ^ 2 * (C * L ^ 2 * Real.exp (-I*L) + Real.exp (-(a * L^2))) ≤ c⁻¹ ^ 2 * (C+1)
  rw [mul_add,mul_add,mul_one]
  exact add_le_add hRare hAux

theorem eventually_inverseRadius_four_mul_occupancyTail_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in cutoffFilter, ∀ b : ℝ, c * ε ≤ b →
      let L := logCutoff ε
      b⁻¹ ^ 4 * Real.exp (-(L ^ 4 * Real.log L) / 2) ≤ c⁻¹ ^ 4 * Real.exp (-(L ^ 2)) := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),tendsto_logCutoff_atTop.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_logCutoff_atTop).eventually_ge_atTop 1] with ε hε hL hLog
  intro b hb L
  change 4 ≤ L at hL
  change 1 ≤ Real.log L at hLog
  have hε₀ : 0 < ε := hε
  have hE := inverse_radius_pow_le_of_microscopic hε₀ hc hb 4
  push_cast at hE
  calc
    _ ≤ (c⁻¹ ^ 4 * Real.exp (4 * L)) * Real.exp (-(L ^ 4 * Real.log L) / 2) :=
      mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)
    _ = c⁻¹ ^ 4 * Real.exp (4 * L - L ^ 4 * Real.log L / 2) := by
      rw [mul_assoc,← Real.exp_add,neg_div,sub_eq_add_neg]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hL₀ : 0 ≤ L := by linarith only [hL]
      have h₁ := mul_le_mul_of_nonneg_right hLog (pow_nonneg hL₀ 4)
      have h₂ := mul_le_mul_of_nonneg_right hL hL₀
      have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) hL 2) (sq_nonneg L)
      nlinarith only [h₁,h₂,h₃]

end FixedMass
