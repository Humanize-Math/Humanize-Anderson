import FixedMass.RareRayleighEarlierRadius
import FixedMass.PhysicalTerminalScheduleGeometry

/-! The selected radii are actual geometric schedule times, including
the intermediate observation at the last possibly partial interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem tendsto_physicalGeometric_head_atTop {a : ℝ} (ha : 1 < a) (r₀ r : ℕ → ℝ)
    (hr₀ : ∀ n, 0 < r₀ n) (i : ℕ → ℕ)
    (hHigh : Tendsto (fun n ↦ r n/r₀ n) atTop atTop)
    (hUpper : ∀ n, r n ≤ r₀ n*a^(i n+1)) : Tendsto i atTop atTop := by
  refine tendsto_atTop.2 fun k ↦ ?_
  filter_upwards [hHigh.eventually_gt_atTop (a^k)] with n hn
  by_contra! h
  have h₁ : r n/r₀ n ≤ a^(i n+1) := (div_le_iff₀ (hr₀ n)).2
    ((hUpper n).trans_eq (mul_comm _ _))
  have h₂ : a^(i n+1) ≤ a^k := pow_le_pow_right₀ ha.le (by omega)
  exact (not_lt_of_ge (h₁.trans h₂)) hn

private theorem physicalGeometric_radius_pow_sub {a : ℝ} (ha : 0 < a) {j i : ℕ} (h : j ≤ i) :
    a^(i-j) = a^i*(a⁻¹)^j := by
  calc
    _ = (a^(i-j)*a^j)*(a^j)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ (pow_pos ha _).ne',mul_one]
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel h,inv_pow]

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
theorem exists_physicalGeometric_rareRayleighScales
    {a : ℝ} (ha : 1 < a) (r₀ r : ℕ → ℝ) (hr₀ : ∀ n, 0 < r₀ n) (hr : ∀ n, 0 < r n)
    (hrInf : Tendsto (fun n ↦ (r n)⁻¹) atTop atTop)
    (i N : ℕ → ℕ) (hiN : ∀ n, i n ≤ N n)
    (q : ∀ n, Fin (N n) → ScreeningRadius)
    (hRadius : ∀ n j, (q n j).radius = r₀ n*a^(j.val+1))
    (hHigh : Tendsto (fun n ↦ r n/r₀ n) atTop atTop)
    (hLower : ∀ n, r₀ n*a^(i n) ≤ r n)
    (hUpper : ∀ n, r n ≤ r₀ n*a^(i n+1)) :
    ∃ (θ : ℕ → ℕ) (d : RareRayleighScales) (b : ℝ)
      (step : ℕ → ∀ n, Fin (N (θ n))),
      StrictMono θ ∧ b ∈ Icc a⁻¹ 1 ∧
      (∀ n, d.L n = (r (θ n))⁻¹) ∧ (∀ n, d.τ 0 n = (r (θ n))^2) ∧
      (∀ j n, Real.sqrt (d.τ j n) = if j=0 then r (θ n) else r₀ (θ n)*a^(i (θ n)-j)) ∧
      (∀ j n, Real.sqrt (d.τ j n) ≤ r (θ n)) ∧
      (∀ j, b*(a⁻¹)^j ≤ d.η j ∧ d.η j ≤ (a⁻¹)^j) ∧
      (∀ j, d.η (j+1) ≤ d.η j ∧ d.η j ≤ a^2*d.η (j+1)) ∧
      (∀ {α : ℝ}, 0 ≤ α → α*a^4 ≤ 1 → ∀ j, α*(d.η j)^2 ≤ (d.η (j+1))^2) ∧
      (∀ j, ∀ᶠ n in atTop, i (θ n)-j = (step j n).val+1 ∧ i (θ n)-(j+1) = (step j n).val) ∧
      (∀ j, Tendsto (fun n ↦ (q (θ n) (step j n)).radius/r (θ n)) atTop (𝓝 (b*(a⁻¹)^j))) := by
  classical
  have ha₀ := zero_lt_one.trans ha
  have ha₁ : 0 < a⁻¹ := inv_pos.mpr ha₀
  have ha₂ : a⁻¹ < 1 := (inv_lt_one₀ ha₀).2 ha
  let β (n : ℕ) := (r₀ n*a^(i n))/r n
  have hβmem (n : ℕ) : β n ∈ Icc a⁻¹ 1 := by
    refine ⟨?_,(div_le_one (hr n)).2 (hLower n)⟩
    have h := hUpper n
    rw [pow_succ,← mul_assoc, mul_comm (r₀ n*a^(i n)) a] at h
    exact (le_div_iff₀ (hr n)).2 ((inv_mul_le_iff₀ ha₀).2 h)
  obtain ⟨b,hb,σ,hσ,hβ₀⟩ := isCompact_Icc.tendsto_subseq hβmem
  have hb₀ : 0 < b := ha₁.trans_le hb.1
  have hI := tendsto_physicalGeometric_head_atTop ha r₀ r hr₀ i hHigh hUpper
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((hI.comp hσ.tendsto_atTop).eventually_ge_atTop (1:ℕ))
  let p (n : ℕ) := n+s
  have hp : StrictMono p := fun _ _ hab ↦ Nat.add_lt_add_right hab _
  let θ := σ ∘ p
  have hθ : StrictMono θ := hσ.comp hp
  have hI₀ (n : ℕ) : 0 < i (θ n) := hs (p n) (Nat.le_add_left _ _)
  let ρ (j n : ℕ) := if j=0 then r (θ n) else r₀ (θ n)*a^(i (θ n)-j)
  have hρ (j n : ℕ) : 0 < ρ j n := by
    by_cases h : j=0
    · simpa only [ρ,if_pos h] using hr (θ n)
    · simpa only [ρ,if_neg h] using mul_pos (hr₀ (θ n)) (pow_pos ha₀ (i (θ n)-j))
  let η (j : ℕ) := if j=0 then 1 else b*(a⁻¹)^j
  have hηPow (j : ℕ) : 0 < b*(a⁻¹)^j := mul_pos hb₀ (pow_pos ha₁ _)
  have hηLe (j : ℕ) : b*(a⁻¹)^j ≤ (a⁻¹)^j :=
    mul_le_of_le_one_left (pow_nonneg ha₁.le _) hb.2
  have hη₀ (j : ℕ) : 0 < η j := by
    by_cases h : j=0 <;> simp only [η,h,if_true,if_false] <;> first | exact zero_lt_one | exact hηPow j
  have hηSup (j : ℕ) : η j ≤ (a⁻¹)^j := by
    by_cases h : j=0
    · simp [η,h]
    · exact (if_neg h).trans_le (hηLe j)
  have hη₁ (j : ℕ) : η j ≤ 1 :=
    (hηSup j).trans (pow_le_one₀ ha₁.le ha₂.le)
  have hηLim : Tendsto η atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ha₁.le ha₂).const_mul b
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
    exact (if_neg (by omega : j≠0)).symm
  have hβ : Tendsto (β ∘ θ) atTop (𝓝 b) := hβ₀.comp hp.tendsto_atTop
  have hRel (j : ℕ) : Tendsto (fun n ↦ ρ j n/r (θ n)) atTop (𝓝 (η j)) := by
    by_cases h : j=0
    · subst j
      simp only [η,ρ,if_true,div_self (hr _).ne']
      exact tendsto_const_nhds
    · simp only [η,if_neg h]
      refine (hβ.mul_const ((a⁻¹)^j)).congr' ?_
      filter_upwards [(hI.comp hθ.tendsto_atTop).eventually_ge_atTop j] with n hn
      change j ≤ i (θ n) at hn
      simp only [ρ,if_neg h,comp_apply,β]
      rw [physicalGeometric_radius_pow_sub ha₀ hn]
      ring
  let d : RareRayleighScales := {
    L := fun n ↦ (r (θ n))⁻¹
    τ := fun j n ↦ (ρ j n)^2
    η := η
    hL₀ := fun n ↦ ⟨inv_pos.mpr (hr (θ n))⟩
    hτ₀ := fun j n ↦ sq_pos_of_pos (hρ j n)
    hη₀ := hη₀
    hη₁ := hη₁
    hL := hrInf.comp hθ.tendsto_atTop
    hη := hηLim
    hs := fun j ↦ ((hRel j).pow 2).congr fun n ↦ by
      simp only [div_eq_mul_inv,← mul_pow,mul_comm] }
  have hPrev (n : ℕ) (j : ℕ) : (i (θ n)-j-1) < N (θ n) :=
    (show i (θ n)-j-1 < i (θ n) by have h := hI₀ n; omega).trans_le (hiN (θ n))
  let step (j n : ℕ) : Fin (N (θ n)) := ⟨i (θ n)-j-1,hPrev n j⟩
  have hRelOrder (j : ℕ) : η (j+1) ≤ η j ∧ η j ≤ a^2*η (j+1) := by
    cases j with
    | zero =>
      have hη' : η 1 = b*a⁻¹ := by simp [η]
      change η 1 ≤ 1 ∧ 1 ≤ a^2*η 1
      refine ⟨hη₁ 1,?_⟩
      rw [hη']
      calc
        _ = a^2*(a⁻¹*a⁻¹) := by field_simp [ha₀.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.1 ha₁.le) (sq_nonneg _)
    | succ j =>
      have hη' : η (j+1+1) = η (j+1)*a⁻¹ := by
        change b*(a⁻¹)^(j+1+1) = (b*(a⁻¹)^(j+1))*a⁻¹
        rw [pow_succ _ (j+1),mul_assoc]
      rw [hη']
      refine ⟨mul_le_of_le_one_right (hη₀ _).le ha₂.le,?_⟩
      calc
        _ ≤ a*η (j+1) := le_mul_of_one_le_left (hη₀ _).le ha.le
        _ = _ := by field_simp [ha₀.ne'] <;> ring
  refine ⟨θ,d,b,step,hθ,hb,fun _ ↦ rfl,fun _ ↦ rfl,?_,?_,?_,hRelOrder,?_,?_,?_⟩
  · intro j n
    exact Real.sqrt_sq (hρ j n).le
  · intro j n
    change Real.sqrt ((ρ j n)^2) ≤ r (θ n)
    rw [Real.sqrt_sq (hρ j n).le]
    by_cases h : j=0
    · exact (if_pos h).le
    · have hρ' : ρ j n = r₀ (θ n)*a^(i (θ n)-j) := if_neg h
      rw [hρ']
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (Nat.sub_le _ _)) (hr₀ _).le).trans (hLower _)
  · intro j
    refine ⟨?_,hηSup j⟩
    by_cases h : j=0
    · simpa only [h,η,if_true,pow_zero,mul_one] using hb.2
    · exact (if_neg h).symm.le
  · intro α hα hαa j
    have h := pow_le_pow_left₀ (hη₀ j).le (hRelOrder j).2 2
    refine (mul_le_mul_of_nonneg_left h hα).trans ?_
    calc
      _ = (α*a^4)*(η (j+1))^2 := by ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hαa
  · intro j
    filter_upwards [(hI.comp hθ.tendsto_atTop).eventually_ge_atTop (j+1)] with n hn
    change j+1 ≤ i (θ n) at hn
    dsimp only [step]
    omega
  · intro j
    refine (hβ.mul_const ((a⁻¹)^j)).congr' ?_
    filter_upwards [(hI.comp hθ.tendsto_atTop).eventually_ge_atTop (j+1)] with n hn
    change j+1 ≤ i (θ n) at hn
    have hStep : (step j n).val+1 = i (θ n)-j := by dsimp only [step]; omega
    rw [hRadius,hStep,physicalGeometric_radius_pow_sub ha₀ (j.le_succ.trans hn)]
    dsimp only [comp_apply,β]
    ring

end FixedMass
