import PAM4D.WilsonClock

/-!
# Uniform smallness on the physical Wilson clock

The clock and the retained degrees are controlled by the same logarithm,
so the reference coupling is chosen before the ultraviolet cutoff.
-/

open Filter Set
open scoped Topology

noncomputable section
namespace PAM4D

/-- Geometric finite-degree errors decay at least at the inverse logarithmic
rate, including the factor of the cutoff degree in the numerical Ward defect. -/
theorem wilsonCutoff_geometric_degree_rate {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 ≤ r) (hr₁ : r ≤ 1/4) :
    let N := ⌊ℓ⌋₊
    r^(N+1)/(1-r) ≤ ℓ⁻¹ ∧ (N:ℝ)*(r^(N+1)/(1-r)) ≤ ℓ⁻¹ := by
  intro N
  have hN (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih, show 0 ≤ (n:ℝ) by positivity]
  have h₄ : ((2:ℝ)^N)^2 = (4:ℝ)^N := by
    rw [← pow_mul,Nat.mul_comm N 2,pow_mul]
    norm_num
  have hQ : ((N:ℝ)+1)^2 * r^(N+1) ≤ 1/4 := by
    calc
      _ ≤ ((2:ℝ)^N)^2 * (1/4:ℝ)^(N+1) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (hN N) _) (pow_le_pow_left₀ hr hr₁ _)
          (pow_nonneg hr _) (by positivity)
      _ = 1/4 := by
        rw [h₄,pow_succ,← mul_assoc,← mul_pow]
        norm_num
  have hF : ℓ ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one ℓ).le
  have hP : 0 ≤ r^(N+1) := pow_nonneg hr _
  have hZ : 0 < 1-r := by linarith
  have hA : ℓ*r^(N+1) ≤ 1-r := by
    refine ((mul_le_mul_of_nonneg_right (hF.trans ?_) hP).trans hQ).trans ?_
    · rw [pow_two]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · linarith
  have hB : ℓ*(N:ℝ)*r^(N+1) ≤ 1-r := by
    refine ((mul_le_mul_of_nonneg_right ?_ hP).trans hQ).trans ?_
    · rw [pow_two]
      apply mul_le_mul hF (by linarith) (by positivity) (by positivity)
    · linarith
  constructor
  · rw [← one_div ℓ,le_div_iff₀ hℓ,mul_comm _ ℓ,← mul_div_assoc]
    exact (div_le_one hZ).mpr hA
  · rw [← one_div ℓ,le_div_iff₀ hℓ,mul_comm _ ℓ,← mul_assoc,← mul_div_assoc]
    exact (div_le_one hZ).mpr hB

/-- At small cutoff the log clock and both arity cutoffs are at most a
constant times the physical logarithm. -/
theorem wilsonCutoff_eventually {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    let ℓ := -Real.log ε
    let N := ⌊ℓ⌋₊
    0 < ε ∧ ε ≤ ρ ∧ ε ≤ 1 ∧ 4 ≤ ℓ ∧ 2 ≤ N ∧
    0 ≤ wilsonFullEnd ε ρ γ ∧ wilsonFullEnd ε ρ γ ≤ 2 * ℓ ∧
      (2 * N + 3 : ℝ) ≤ 3 * ℓ ∧ (4 * N + 4 : ℝ) ≤ 5 * ℓ := by
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  let a := Real.log ρ + 2 * γ * Real.exp (-ρ ^ 2 / 2)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hρ),
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    hlog.eventually_ge_atTop (max 4 a)] with ε hε hερ hε₁ hLarge
  have hε₀ : 0 < ε := hε
  have hℓ : 4 ≤ -Real.log ε := (le_max_left _ _).trans hLarge
  have hN : (⌊-Real.log ε⌋₊ : ℝ) ≤ -Real.log ε := Nat.floor_le (by linarith)
  have hN₂ : 2 ≤ ⌊-Real.log ε⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by norm_num; linarith)
  have hT : wilsonFullEnd ε ρ γ = -Real.log ε + a := by
    unfold wilsonFullEnd wilsonShortEnd a
    rw [Real.log_div hρ.ne' hε₀.ne']
    ring
  have hT₀ : 0 ≤ wilsonFullEnd ε ρ γ := by
    unfold wilsonFullEnd wilsonShortEnd
    exact add_nonneg (Real.log_nonneg ((one_le_div hε₀).2 hερ.le)) (by positivity)
  refine ⟨hε₀, hερ.le, hε₁.le, hℓ, hN₂, hT₀, ?_, ?_, ?_⟩
  · rw [hT]
    linarith [(le_max_right 4 a).trans hLarge]
  · linarith
  · linarith

/-- One choice of reference coupling enforces the smallness of the horizon
and both retained degrees as well as an arbitrary bare entry tolerance. -/
theorem wilsonCutoff_choose_reference {ρ γ η K : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hη : 0 < η) (hK : 0 < K) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ coupling : ℝ, |coupling| ≤ Λ →
      let ℓ := -Real.log ε
      let N := ⌊ℓ⌋₊
      let h := coupling ^ 2 / ℓ
      h ≤ η ∧ wilsonFullEnd ε ρ γ * h ≤ η ∧
        K * (2 * N + 3 : ℝ) * h ≤ η ∧ (4 * N + 4 : ℝ) * h ≤ η := by
  let A := 5 + 3 * K
  let Λ := Real.sqrt (η / A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hΛ : 0 < Λ := Real.sqrt_pos.2 (div_pos hη hA)
  refine ⟨Λ, hΛ, ?_⟩
  filter_upwards [wilsonCutoff_eventually hρ hγ] with ε hCut
  dsimp only at hCut
  obtain ⟨_, _, _, hℓ, _, _, hT, hQ, hM⟩ := hCut
  intro coupling hcoup
  let ℓ := -Real.log ε
  let N := ⌊ℓ⌋₊
  let h := coupling ^ 2 / ℓ
  have hℓ₀ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hh : 0 ≤ h := div_nonneg (sq_nonneg _) hℓ₀.le
  have hcoup₂ : coupling ^ 2 ≤ η / A := by
    rw [← Real.sq_sqrt (div_nonneg hη.le hA.le), ← sq_abs coupling]
    exact pow_le_pow_left₀ (abs_nonneg _) hcoup 2
  have hFactor (B : ℝ) (hB : 0 ≤ B) (hBA : B ≤ A) : B * coupling ^ 2 ≤ η := by
    refine (mul_le_mul hBA hcoup₂ (sq_nonneg _) hA.le).trans_eq ?_
    exact mul_div_cancel₀ _ hA.ne'
  have hscale {T B : ℝ} (hT : T ≤ B * ℓ) (hB : 0 ≤ B) (hBA : B ≤ A) : T * h ≤ η := by
    refine (mul_le_mul_of_nonneg_right hT hh).trans ?_
    rw [show B * ℓ * h = B * coupling ^ 2 by dsimp only [h]; field_simp [hℓ₀.ne']; ring]
    exact hFactor B hB hBA
  change h ≤ η ∧ wilsonFullEnd ε ρ γ * h ≤ η ∧
    K * (2 * N + 3 : ℝ) * h ≤ η ∧ (4 * N + 4 : ℝ) * h ≤ η
  refine ⟨by simpa using hscale (T := 1) (B := 1) (by dsimp [ℓ]; linarith) zero_le_one (by dsimp [A]; linarith),
    hscale hT (by norm_num) (by dsimp [A]; linarith), ?_,
    hscale hM (by norm_num) (by dsimp [A]; linarith)⟩
  refine hscale (B := 3 * K) ((mul_le_mul_of_nonneg_left hQ hK.le).trans_eq (by dsimp [ℓ]; ring)) (by positivity) ?_
  dsimp [A]
  linarith

/-- A fixed linear bound on the odd degree cutoff allows one reference
coupling to control the clock and the retained degrees uniformly. -/
theorem wilsonCutoff_choose_reference_growing {ρ γ η K c₀ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hη : 0 < η) (hK : 0 < K) (hc₀ : 0 < c₀) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ coupling : ℝ, |coupling| ≤ Λ → ∀ N : ℕ, (2*(N:ℝ)+1) ≤ c₀*(-Real.log ε) →
      let h := coupling^2 / (-Real.log ε)
      h ≤ η ∧ wilsonFullEnd ε ρ γ * h ≤ η ∧
        K * (N + 2 : ℝ) * h ≤ η ∧ (2 * N + 2 : ℝ) * h ≤ η := by
  let B := c₀ + 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₁ : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨Λ,hΛ,hChoice⟩ := wilsonCutoff_choose_reference hρ hγ (div_pos hη hB) hK
  refine ⟨Λ,hΛ,?_⟩
  filter_upwards [hChoice,wilsonCutoff_eventually hρ hγ] with ε hChoice hClock
  intro coupling hCoupling N hDegree h
  let ℓ := -Real.log ε
  let J := ⌊ℓ⌋₊
  have hℓ : 4 ≤ ℓ := hClock.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hh : 0 ≤ h := div_nonneg (sq_nonneg _) hℓ₀
  change 2*(N:ℝ)+1 ≤ c₀*ℓ at hDegree
  have hJ : ℓ ≤ (J:ℝ)+1 := (Nat.lt_floor_add_one ℓ).le
  have hN : (N:ℝ)+2 ≤ B*ℓ := by dsimp only [B]; linarith [show 0 ≤ (N:ℝ) from Nat.cast_nonneg N]
  have hM : 2*(N:ℝ)+2 ≤ B*ℓ := by dsimp only [B]; linarith
  obtain ⟨hhη,hTη,hJη,hLη⟩ := hChoice coupling hCoupling
  have hGrow {x y : ℝ} (hx : x ≤ B*y) (hy : y*h ≤ η/B) : x*h ≤ η := by
    calc
      _ ≤ B * (y*h) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hx hh
      _ ≤ B * (η/B) := mul_le_mul_of_nonneg_left hy hB.le
      _ = η := mul_div_cancel₀ η hB.ne'
  have hPlain : η/B ≤ η := div_le_self hη.le hB₁
  refine ⟨hhη.trans hPlain,hTη.trans hPlain,hGrow ?_ hJη,hGrow ?_ hLη⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (J:ℝ) from Nat.cast_nonneg J]) hB.le)) hK.le
  · exact hM.trans (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (J:ℝ) from Nat.cast_nonneg J]) hB.le)

theorem wilsonCutoff_default_le_five {ℓ : ℝ} (hℓ : 4 ≤ ℓ) :
    (2*((2*⌊ℓ⌋₊+1:ℕ):ℝ)+1) ≤ 5*ℓ := by
  push_cast
  linarith [Nat.floor_le (show 0 ≤ ℓ by linarith)]

/-- The two smallness factors used to put the last noise term and the
bare products into the same numerical residual envelope. -/
theorem wilsonCutoff_residual_coupling {Λ coupling ℓ : ℝ} (hΛ : 0 < Λ) (hℓ : 1 ≤ ℓ) :
    let b := |coupling| / Λ
    let g := |coupling| / Real.sqrt ℓ
    let N := ⌊ℓ⌋₊
    let D := max Λ (Λ ^ 2)
    g ^ 2 ≤ D * (g * b) ∧ (N : ℝ) * g ^ 2 ≤ D * b ^ 2 := by
  intro b g N D
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hG : 0 ≤ g := by dsimp [g]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hGabs : g ≤ |coupling| := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hℓ₀)).mpr
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hℓ
  have hEq : Λ * b = |coupling| := by dsimp [b]; field_simp
  constructor
  · calc
      g ^ 2 ≤ g * |coupling| := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hGabs hG
      _ = Λ * (g * b) := by rw [← hEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hN : (N : ℝ) ≤ ℓ := Nat.floor_le hℓ₀.le
    calc
      _ ≤ ℓ * g ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
      _ = (Λ * b) ^ 2 := by rw [hEq]; dsimp [g]; rw [div_pow, Real.sq_sqrt hℓ₀.le]; field_simp
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end PAM4D
