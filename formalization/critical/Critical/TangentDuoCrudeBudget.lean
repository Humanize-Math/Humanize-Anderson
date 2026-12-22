import Critical.AnnulusFreeShortage
import Critical.AnnulusEvenPair
import Critical.AnnulusScales
import Critical.PivotJump
import Critical.TangentFlatCells

noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology Even FreeSum

set_option maxHeartbeats 440000
variable {N A θ M ε r t d : ℝ} {β : ℝ}

structure CrudeBudget (N θ M ε : ℝ) : Prop where
  large : 1 ≤ N
  space : window N M + 1 ≤ N^θ/2
  rate : 1600 * (1+pairCost 64) * (2*(2*(window N M+1))+1)^2 * cellPrice N M ≤ N^ε

theorem crude_budget (M : ℝ) (hθ : 0 < θ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, CrudeBudget N θ M ε := by
  let D := 66 * (|M|+1)
  have hd : 0 < D := by unfold D; positivity
  have he := zero_le_one.trans (pairCost_one 64)
  have h₁ := (isLittleO_log_rpow_atTop (show 0 < ε/8 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num))
  have h₂ := (tendsto_rpow_atTop (show 0 < ε/4 by positivity)).eventually
    (eventually_ge_atTop (1600*(1+pairCost 64)*D^6))
  have h₃ := (isLittleO_log_rpow_atTop hθ).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1/D by positivity))
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with N hl hb hK hn hs
  have hN := zero_lt_one.trans_le hn
  have hlog : Real.log N ≤ N^(ε/8) := by
    simpa only [one_mul] using (div_le_iff₀ (show 0 < N^(ε/8) by positivity)).mp hl
  have hu : 2*(|M*Real.log N|+1) ≤ D*N^(ε/8) := by
    unfold D
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hs)]
    linarith only [mul_le_mul_of_nonneg_left hlog (abs_nonneg M),hlog,hs,
      mul_nonneg (abs_nonneg M) (zero_le_one.trans hs)]
  have hw : |2*(2*(window N M+1))+1| ≤ D*N^(ε/8) := by
    unfold D window
    rw [abs_le]
    constructor <;> linarith only [hlog,hs,
      mul_le_mul_of_nonneg_left hlog (abs_nonneg M),
      mul_nonneg (abs_nonneg M) (zero_le_one.trans hs),
      mul_le_mul_of_nonneg_right (le_abs_self M) (zero_le_one.trans hs),
      mul_le_mul_of_nonneg_right (neg_le_abs M) (zero_le_one.trans hs)]
  refine ⟨hn,?_,?_⟩
  · have hh := (div_le_div_iff₀ (show 0 < N^θ by positivity) hd).mp hK
    unfold D at hh
    unfold window
    linarith only [hh,hs,mul_le_mul_of_nonneg_right (le_abs_self M) (zero_le_one.trans hs),
      mul_nonneg (abs_nonneg M) (zero_le_one.trans hs)]
  calc
    _ ≤ 1600 * (1+pairCost 64) * (D*N^(ε/8))^2 * (D*N^(ε/8))^4 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity))
        (pow_le_pow_left₀ (by positivity) hu 4) (by unfold cellPrice; positivity) (by positivity)
    _ = 1600 * (1+pairCost 64) * D^6 * (N^(ε/8))^6 := by ring
    _ ≤ N^(ε/4) * (N^(ε/8))^6 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      rw [←Real.rpow_mul_natCast hN.le,←Real.rpow_add hN]
      congr 1; push_cast; ring

theorem crude_ratio {f : ℕ → ℝ} {m i j : ℕ} (hi : i ≤ m) (hj : j < i)
    (hp : ∀ i ≤ m, 0 < f i) (hR : 0 < t)
    (hr : ∀ j < m, t+1 ≤ f (j+1)/f j) : t+1 ≤ f i/f j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|h
    · subst i
      exact hr _ hi
    have hu := hp i (Nat.le_of_succ_le hi)
    have h₁ : 1 ≤ f (i+1)/f i := (le_add_of_nonneg_left hR.le).trans (hr _ hi)
    rw [le_div_iff₀ hu,one_mul] at h₁
    exact (ih (Nat.le_of_succ_le hi) h).trans (div_le_div_of_nonneg_right h₁
      (hp _ (hj.le.trans hi)).le)

theorem CrudeBudget.board (h : CrudeBudget N θ M ε) (f : Fit N A θ)
    (hR : 0 < window N M) {i j : ℕ} (hi : i ≤ count N A θ) (hj : j < i) :
    window N M + 1 ≤ radius N A θ i * (lattice N A θ i ⟨j,hj⟩:ℝ) ∧
    radius N A θ i * (lattice N A θ i ⟨j,hj⟩:ℝ) ≤ 2*(radius N A θ i/radius N A θ j) := by
  have hx := crude_ratio (f:=radius N A θ) hi hj (fun _ hk => f.pos hk) hR
    (fun _ hk => h.space.trans (f.ratio hk).1)
  change window N M + 1 ≤ radius N A θ i * (order N A θ j:ℝ) ∧
    radius N A θ i * (order N A θ j:ℝ) ≤ _
  rw [←inv_order (hj.trans_le hi),div_inv_eq_mul] at hx ⊢
  exact ⟨hx,by linarith only [hx,hR]⟩

theorem CrudeBudget.flat (h : CrudeBudget A θ M ε) (f : FlatGrid A β θ)
    (hβ : 0 < β) (hR : 0 < window A M) {i j : ℕ} (hi : i ≤ f.part.count) (hj : j < i) :
    window A M + 1 ≤ f.scale i * (f.cells ⟨j,hj.trans_le hi⟩:ℝ) ∧
    f.scale i * (f.cells ⟨j,hj.trans_le hi⟩:ℝ) ≤ 2*(f.scale i/f.scale j) := by
  have hp := zero_lt_one.trans_le h.large
  have hx := crude_ratio (f:=f.scale) hi hj (fun _ _ => Real.exp_pos _) hR
    (fun _ hk => h.space.trans ((half_le_self (by positivity : 0 ≤ A^θ)).trans (f.ratio hk).1))
  have he : 1 ≤ Real.exp (-f.atTime j) := Real.one_le_exp_iff.mpr
    (by linarith only [(f.interval j).2,mul_pos hβ hp])
  have hj₁ : (f.cells ⟨j,hj.trans_le hi⟩:ℝ) ≤ 2*Real.exp (-f.atTime j) :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (by linarith only [he])
  rw [div_eq_mul_inv,show f.scale j = Real.exp (f.atTime j) from rfl,←Real.exp_neg] at hx ⊢
  have hp' : 0 < f.scale i := Real.exp_pos _
  refine ⟨hx.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hp'.le),?_⟩
  exact (mul_le_mul_of_nonneg_left hj₁ hp'.le).trans_eq (by ring)

end Critical.Tangent.Radii
