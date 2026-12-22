import Critical.Secant

/-!
# Held coordinates along a transport path

The lengths of the lifted pieces are initially measured in physical
units. Normalize by the length bound 4N and distribute the unused
length over the pieces. Switching costs are counted separately.
-/
noncomputable section
namespace Critical.Secant
open Filter MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def Held (x y : F) (K N κ : ℝ) : Prop :=
  ∃ (k : ℕ) (z : ℕ → F) (f : ℕ → ℝ → F) (θ : ℕ → ℝ),
    z 0 = x ∧ z k = y ∧ (k : ℝ) ≤ K*N^5 ∧
    (∑ i ∈ Finset.range k, θ i) ≤ 4*N ∧
    ∀ i < k, 0 ≤ θ i ∧ Piece (f i) 0 (θ i * (K * Real.exp (-(8*κ)*N))) ∧
      ‖z (i+1) - f i 1‖ + ‖f i 0 - z i‖ ≤ Real.exp (-(8*κ)*N)

private theorem chain_idle (x : F) {A : ℝ} (ha : 0 ≤ A) : Chain x x 0 A A := by
  refine ⟨1, fun _ => x, fun _ _ => x, fun _ => 1, fun _ => 0,
    rfl, rfl, by simp, by simpa, ?_⟩
  intro i _
  refine ⟨zero_le_one, ?_, by simp⟩
  rw [smul_zero, one_mul]
  refine ⟨continuous_const, ⟨0, (LipschitzWith.const x).lipschitzOnWith⟩,
    fun _ => 0, Eventually.of_forall (fun t => hasDerivAt_const t x), ?_⟩
  exact Eventually.of_forall (fun _ _ => by simpa)

private theorem allocate {k : ℕ} (hk : k ≠ 0) {N : ℝ} (hN : 0 < N)
    {θ : ℕ → ℝ} (ht : (∑ i ∈ Finset.range k, θ i) ≤ 4*N) :
    ∃ r : ℕ → ℝ, (∑ i ∈ Finset.range k, r i) = 1 ∧ ∀ i, θ i ≤ r i*(4*N) := by
  let a := (4*N - ∑ i ∈ Finset.range k, θ i) / k
  have hp : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hd : 0 < 4*N := by positivity
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg _)
  refine ⟨fun i => (θ i + a)/(4*N), ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, div_eq_iff hd.ne']
    dsimp [a]
    rw [mul_div_cancel₀ _ hp]
    ring
  · intro i
    rw [div_mul_cancel₀ _ hd.ne']
    exact le_add_of_nonneg_right ha

theorem held_eventually {K κ : ℝ} (hK : 1 ≤ K) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ x y : F, Held x y K (scale j) κ →
      Chain x y 0 (Real.exp (-(4*κ)*scale j)) (Real.exp (-(4*κ)*scale j)) := by
  have hK' := zero_lt_one.trans_le hK
  have hd : 4*κ < 8*κ := by linarith
  have hl := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ)
    (4*κ) (by positivity)).comp scale_tendsto).const_mul (4*K)
  rw [mul_zero] at hl
  filter_upwards [lifted_chain (F := F) hd 5 K,
    hl.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with j hc hu
  simp only [Function.comp_def, Real.rpow_one] at hu
  have hN := scale_pos j
  have hw : (4*scale j)*(K*Real.exp (-(8*κ)*scale j)) ≤ Real.exp (-(4*κ)*scale j) := by
    rw [show -(8*κ)*scale j = -(4*κ)*scale j + -(4*κ)*scale j by ring, Real.exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (Real.exp_pos _).le hu.le)
    ring
  rintro x y ⟨k,z,f,θ,rfl,rfl,hn,ht,hp⟩
  by_cases hz : k = 0
  · subst k
    exact chain_idle _ (Real.exp_pos _).le
  obtain ⟨r, hr, hθ⟩ := allocate hz hN ht
  refine hc k z f r 0 _ hn hr ?_
  intro i hi
  obtain ⟨hi₀, hi₁, hi₂⟩ := hp i hi
  have hr₀ : 0 ≤ r i := nonneg_of_mul_nonneg_left (hi₀.trans (hθ i)) (by positivity)
  have hcost : θ i * (K * Real.exp (-(8*κ)*scale j)) ≤
      r i * Real.exp (-(4*κ)*scale j) := by
    refine (mul_le_mul_of_nonneg_right (hθ i) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hr₀
  refine ⟨hr₀, ?_, hi₂⟩
  rw [smul_zero]
  obtain ⟨f', hd', hb⟩ := hi₁.diff
  refine ⟨hi₁.cont, hi₁.lip, f', hd', ?_⟩
  exact hb.mono (fun _ h t => (h t).trans hcost)

end Critical.Secant
