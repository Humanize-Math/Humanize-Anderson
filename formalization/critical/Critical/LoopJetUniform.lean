import Critical.LoopJetLine

/-! A summable majorant on a fixed logarithmic neighborhood is
obtained by integrating the absolute derivative of each mode. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

theorem change_le_strength (ε : ℝ) (k : Grid 4) :
    |change m ε k| ≤ |strengthChange m ε k| := by
  rw [strengthChange,abs_mul]
  have h := covariance_nn m ε k
  exact le_mul_of_one_le_left (abs_nonneg _)
    ((show 1 ≤ 2*(2*covariance m ε k+1) by linarith only [h]).trans (le_abs_self _))

theorem summable_line :
    ∀ᶠ L : ℝ in atTop, Summable (lineBound m L⁻¹) := by
  obtain ⟨C,hC,h⟩ := strength_bound m
  obtain ⟨R,hR⟩ := eventually_atTop.1 h
  obtain ⟨B,_,hB⟩ := covariance_bound m
  have ht : Tendsto (fun L : ℝ => L * Real.exp (-1)) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.exp_pos _)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_ge_atTop R),
    ht.eventually (eventually_ge_atTop (2:ℝ)),ht.eventually (eventually_ge_atTop (4*m.radius))]
    with L hl hr h₁ h₂
  have hi := (hB h₁ h₂).1
  simp only [mul_inv,← Real.exp_neg] at hi
  let F (k : Grid 4) (t : ℝ) := |change m (L⁻¹ * Real.exp (-t)) k|
  have hc (k : Grid 4) : Continuous (F k) := (change_line m L⁻¹ k).abs
  have hb (s : Finset (Grid 4)) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ∑ k ∈ s, F k t ≤ (L * Real.exp 1)^4*C := by
    have hh : R ≤ L * Real.exp t :=
      hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.1) hl.le)
    obtain ⟨is,bs⟩ := hR _ hh
    simp only [mul_inv,← Real.exp_neg] at is bs
    refine (Finset.sum_le_sum (s := s) (fun k _ => change_le_strength m _ k)).trans
      ((is.sum_le_tsum s (fun k _ => abs_nonneg _)).trans (bs.trans ?_))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hl.le) 4) hC.le
  have hs : Summable (fun k => ∫ t in (-1:ℝ)..1, F k t) := by
    refine summable_of_sum_le (c := ∫ _ in (-1:ℝ)..1, (L * Real.exp 1)^4*C)
      (fun k => intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)) ?_
    intro s
    rw [← intervalIntegral.integral_finset_sum (fun i _ => (hc i).intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_finset_sum _ (fun k _ => hc k)).intervalIntegrable _ _)
      intervalIntegrable_const (hb s)
  exact hi.add hs

theorem uniform_change :
    ∀ᶠ L : ℝ in atTop, ∃ U : Grid 4 → ℝ, Summable U ∧
      ∀ k : Grid 4, ∀ t ∈ Icc (-1:ℝ) 1, |change m (L⁻¹ * Real.exp (-t)) k| ≤ U k := by
  obtain ⟨a,b,K,hk,he⟩ := signed m
  filter_upwards [summable_line m,summable_line a,summable_line b] with L hm ha hb
  refine ⟨fun k => K*(2*lineBound m L⁻¹ k+lineBound a L⁻¹ k+lineBound b L⁻¹ k),
    (((hm.mul_left 2).add ha).add hb).mul_left K,?_⟩
  intro k t ht
  exact (change_bound m hk he _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (line_bound m _ k ht) (by norm_num))
      (line_bound a _ k ht)) (line_bound b _ k ht)) hk.le)

end Critical.TwoLoop.Return
