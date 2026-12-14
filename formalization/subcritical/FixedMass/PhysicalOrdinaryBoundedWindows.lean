import FixedMass.PhysicalOrdinaryScheduleStep
import FixedMass.RareRoughPolyChart

/-! On a bounded zoom only finitely many stages can have been reached.
If their actual additions vanish on a window, the potential there is
the original clamped potential. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem physicalOrdinarySchedule_depth_bounded_of_bounded_zoom {a s : ℝ} (ha : 1 < a) (hs : 0 < s)
    (r₀ r : ℕ → ℝ) (hr₀ : ∀ n, 0 < r₀ n) (hr : ∀ n, 0 < r n) (k : ℕ → ℕ)
    (hScale : Tendsto (fun n ↦ r₀ n/r n) atTop (𝓝 s))
    (hClock : ∀ n, r₀ n*a^(k n) ≤ r n) :
    ∃ K : ℕ, ∀ᶠ n in atTop, k n ≤ K := by
  obtain ⟨K,hK⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ha).eventually_gt_atTop (2/s))).exists
  refine ⟨K,?_⟩
  filter_upwards [hScale.eventually (Ioi_mem_nhds (half_lt_self hs))] with n hn
  by_contra! h
  have ht : a^K ≤ a^(k n) := pow_le_pow_right₀ ha.le h.le
  have h₀ : a^(k n) ≤ 2/s := by
    have h₁ : a^(k n) ≤ r n/r₀ n := (le_div_iff₀ (hr₀ n)).2
      ((mul_comm _ _).le.trans (hClock n))
    have h₂ : (s/2)*r n ≤ r₀ n := (le_div_iff₀ (hr n)).1 hn.le
    refine h₁.trans ((div_le_iff₀ (hr₀ n)).2 ?_)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2/s by positivity)
    have h₄ : (2/s)*(s/2*r n) = r n := by field_simp [hs.ne'] <;> ring
    exact h₄.symm.le.trans h₃
  exact (not_lt_of_ge (ht.trans h₀)) hK

theorem physicalScreeningOnSchedulePrefix_value_eq_initial_of_zero_steps
    {Ω : Type*} [MeasurableSpace Ω] {S : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin S → ScreeningRadius)
    (k : ℕ) (hk : k ≤ S) (p : Ω × (Fin S → UnitTorusCandidate)) (x : UnitTorus)
    (hZ : ∀ i : Fin S, i.val < k →
      physicalScreeningLastJump m hm U (q ∘ Fin.castLE i.isLt) (screeningPrefixView i.isLt p) x = 0) :
    (physicalScreeningOnSchedulePrefix m hm U q hk).value (p,x) = U.value (p.1,x) := by
  induction k with
  | zero =>
    simp only [physicalScreeningOnSchedulePrefix,physicalScreeningOnProduct,List.ofFn_zero,physicalScreeningPath]
    rfl
  | succ k ih =>
    let i : Fin S := ⟨k,hk⟩
    have hPrev (i : Fin S) (hi : i.val < k) := hZ i (hi.trans (Nat.lt_succ_self _))
    have hEq := physicalScreeningOnSchedulePrefix_value_eq_pre_sub_lastJump m hm U q i p x
    have hz := hZ i (Nat.lt_succ_self k)
    rw [hz,sub_zero] at hEq
    exact hEq.trans (ih (Nat.le_of_lt i.isLt) hPrev)

theorem eventually_physicalOrdinarySchedule_chart_eq_initial_of_zero_steps
    {Ω : Type*} [MeasurableSpace Ω] {m : ℝ} (hm : 0 < m)
    {S : ℕ → ℕ} (U₀ : ℕ → ScreeningPotentialSection Ω) (q : ∀ n, Fin (S n) → ScreeningRadius)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ S n) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (p : ∀ n, Ω × (Fin (S n) → UnitTorusCandidate))
    (hBound : ∃ K : ℕ, ∀ᶠ n in atTop, k n ≤ K)
    (hZero : ∀ j M : ℕ, ∀ᶠ n in atTop, ∀ i : Fin (S n), i.val = j → i.val < k n →
      ∀ x ∈ closedBall (0:UnitTorus) ((M:ℝ)*r n),
        physicalScreeningLastJump m hm (U₀ n) (q n ∘ Fin.castLE i.isLt) (screeningPrefixView i.isLt (p n)) x = 0) :
    ∀ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ closedBall (0:Coordinates 4) M,
      (physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (hk n)).value
        (p n,torusProjection4 1 (r n • x)) = (U₀ n).value ((p n).1,torusProjection4 1 (r n • x)) := by
  intro M
  obtain ⟨K,hK⟩ := hBound
  let M' := ⌈max 0 M⌉₊
  have hM : M ≤ (M':ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hAll := (eventually_all_finite (finite_univ : (univ : Set (Fin K)).Finite)).2
    (fun j _ ↦ hZero j.val M')
  filter_upwards [hK,hAll] with n hn hn' x hx
  have hProj : torusProjection4 1 (0:Coordinates 4) = 0 := by
    ext i
    simp [torusProjection4]
  have hD := dist_rareRoughCellProjection_le (hr n).le (0:UnitTorus) x (0:Coordinates 4)
  simp only [rareRoughCellProjection,zero_add,smul_zero,hProj,dist_zero_right] at hD
  have hX : torusProjection4 1 (r n • x) ∈ closedBall (0:UnitTorus) ((M':ℝ)*r n) := by
    rw [mem_closedBall,dist_zero_right]
    refine hD.trans ?_
    have hD' : ‖x‖ ≤ (M':ℝ) := (by simpa only [mem_closedBall,dist_zero_right] using hx : ‖x‖ ≤ M).trans hM
    exact (mul_le_mul_of_nonneg_left hD' (hr n).le).trans_eq (mul_comm _ _)
  apply physicalScreeningOnSchedulePrefix_value_eq_initial_of_zero_steps
  intro i hi
  exact hn' ⟨i.val,hi.trans_le hn⟩ (mem_univ _) i rfl hi _ hX

end FixedMass
