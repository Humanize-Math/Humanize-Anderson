import FixedMass.PhysicalSmallThresholdClocks

/-! A high-zoom sequence has a subsequence in one physical start
regime. The earlier stage of that subsequence is the actual prefix at
the chosen start time. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

private theorem exists_strictMono_nat_of_frequently_rare {p : ℕ → Prop} (hp : ∃ᶠ n in atTop,p n) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ n, p (θ n) := by
  choose a ha hpa using frequently_atTop.1 hp
  let θ (n : ℕ) := Nat.rec (motive := fun _ ↦ ℕ) (a 0) (fun _ x ↦ a (x+1)) n
  refine ⟨θ,strictMono_nat_of_lt_succ (fun n ↦ ?_),?_⟩
  · exact ha (θ n+1)
  · intro n
    cases n with
    | zero => exact hpa 0
    | succ n => exact hpa (θ n+1)

set_option maxHeartbeats 2100000 in
theorem exists_physicalRare_start_mode_subsequence {a : ℝ} (ha : 1 < a)
    (L r₀ T : ℕ → ℝ) (N : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hr₀ : ∀ n, 0 < r₀ n) (hN : ∀ n, 0 < N n)
    (hT₀ : ∀ n, (N n:ℝ)*Real.log a ≤ T n) (hT₁ : ∀ n, T n ≤ ((N n+1:ℕ):ℝ)*Real.log a) :
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
    let head (n : ℕ) := screeningClockPrefixIndex t (N n) (start n)
    ∃ (θ : ℕ → ℕ) (mode : Bool), StrictMono θ ∧
      (∀ n, 0 ≤ start (θ n) ∧ start (θ n) ≤ T (θ n) ∧ head (θ n)<N (θ n) ∧
        t (head (θ n)) ≤ start (θ n) ∧ start (θ n)<t (head (θ n)+1)) ∧
      (if mode then
        ∀ n, 0 ≤ T (θ n)-20*Real.log (L (θ n)) ∧
          start (θ n) = T (θ n)-20*Real.log (L (θ n)) ∧
          r₀ (θ n)*Real.exp (start (θ n)) =
            (L (θ n))^(-(20:ℝ))*(r₀ (θ n)*Real.exp (T (θ n)))
      else ∀ n, start (θ n)=0 ∧ head (θ n)=0) := by
  intro t start head
  have ht : Monotone t := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (Real.log_pos ha).le
  have ht₀ : t 0 = 0 := by simp only [t,Nat.cast_zero,zero_mul]
  have hClock : ∀ᶠ n in atTop, 2 ≤ L n ∧ 0 ≤ start n ∧ start n ≤ T n ∧ head n < N n ∧
      t (head n) ≤ start n ∧ start n < t (head n+1) := by
    filter_upwards [hL.eventually_ge_atTop (2:ℝ),
      (Real.tendsto_log_atTop.comp hL).eventually_gt_atTop (Real.log a/20)] with n hn hLog
    change Real.log a/20 < Real.log (L n) at hLog
    have h := physicalSmallThresholdClocks_bounds ha hn (hr₀ n) (hT₀ n) (hT₁ n)
    have hS : start n < t (N n) := by
      change max 0 (T n-20*Real.log (L n)) < (N n:ℝ)*Real.log a
      have hN₀ : 0 < (N n:ℝ) := Nat.cast_pos.mpr (hN n)
      have hT := hT₁ n
      push_cast at hT
      exact max_lt (mul_pos hN₀ (Real.log_pos ha)) (by linarith only [hT,hLog])
    have hHead : head n < N n := by
      exact lt_of_not_ge (fun hNot ↦ (not_le_of_gt hS) ((ht hNot).trans h.2.2.2.2.2.1.1))
    refine ⟨hn,h.1,h.2.1.trans h.2.2.1,hHead,h.2.2.2.2.2.1.1,?_⟩
    exact screeningClockPrefixIndex_lt_next hHead
  by_cases hMode : ∃ᶠ n in atTop, 0 ≤ T n-20*Real.log (L n)
  · obtain ⟨θ,hθ,hkeep⟩ := exists_strictMono_nat_of_frequently_rare (hMode.and_eventually hClock)
    refine ⟨θ,true,hθ,fun n ↦ (hkeep n).2.2,?_⟩
    intro n
    have hs := physicalSmallThresholdClocks_bounds ha (hkeep n).2.1 (hr₀ (θ n)) (hT₀ (θ n)) (hT₁ (θ n))
    exact ⟨(hkeep n).1,hs.2.2.2.2.2.2.2.2.1 (hkeep n).1⟩
  · have hRaw : ∀ᶠ n in atTop, T n-20*Real.log (L n) ≤ 0 :=
      (not_frequently.mp hMode).mono fun _ hn ↦ le_of_lt (lt_of_not_ge hn)
    obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 (hRaw.and hClock)
    let θ (n : ℕ) := s₀+n
    have hθ : StrictMono θ := fun _ _ hab ↦ Nat.add_lt_add_left hab s₀
    have hKeep (n : ℕ) := hs₀ (θ n) (Nat.le_add_right _ _)
    refine ⟨θ,false,hθ,fun n ↦ (hKeep n).2.2,?_⟩
    intro n
    have hs := physicalSmallThresholdClocks_bounds ha (hKeep n).2.1 (hr₀ (θ n)) (hT₀ (θ n)) (hT₁ (θ n))
    exact hs.2.2.2.2.2.2.2.2.2.1 (hKeep n).1

end FixedMass

