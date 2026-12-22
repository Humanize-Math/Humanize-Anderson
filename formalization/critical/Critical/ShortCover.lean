import Critical.ShortWeights

/-! Section 13. A polynomial number of tests is allowed in the spatial
boxes. Activations have exponential tails. Each remaining test is divided
by its own threshold before applying the high moment estimate. -/
noncomputable section
namespace Critical.ShortTest
open MeasureTheory Filter Topology
set_option maxHeartbeats 260000

structure Cover {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℝ) where
  A : ℝ
  c : ℝ
  C : ℝ
  p : ℕ
  nonneg : 0 ≤ C
  m : ℕ
  n : ℕ
  count_active : (m:ℝ) ≤ N^A
  count_test : (n:ℝ) ≤ N^A
  active : Fin m → Set Ω
  X : Fin n → Ω → ℝ
  active_meas : ∀ i, MeasurableSet (active i)
  test_meas : ∀ i, Measurable (X i)
  activation : ∀ i, μ.real (active i) ≤ Real.exp (-c*N)
  integrable : ∀ i, Integrable (fun ω => |X i ω|^p) μ
  moment : ∀ i, (∫ ω, |X i ω|^p ∂μ) ≤ C*N^(-(p:ℝ)/20)
  price : N^A * (Real.exp (-c*N) + C*N^(-(p:ℝ)/20)) ≤ (N⁻¹)^12

namespace Cover
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℝ}

def bad (h : Cover μ N) : Set Ω :=
  (⋃ i, h.active i) ∪ ⋃ j, {ω | 1 ≤ |h.X j ω|}

theorem measurable (h : Cover μ N) : MeasurableSet h.bad :=
  (MeasurableSet.iUnion h.active_meas).union (MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (h.test_meas i).abs)

theorem good (h : Cover μ N) {ω : Ω} (ho : ω ∉ h.bad) :
    (∀ i, ω ∉ h.active i) ∧ (∀ j, |h.X j ω| < 1) := by
  constructor
  · exact fun i hi => ho (Or.inl (Set.mem_iUnion.mpr ⟨i,hi⟩))
  · exact fun j => lt_of_not_ge fun hj => ho (Or.inr (Set.mem_iUnion.mpr ⟨j,hj⟩))

private theorem tests [IsFiniteMeasure μ] {n : ℕ} (f : Fin n → Set Ω)
    {r L : ℝ} (hr : 0 ≤ r) (hn : (n:ℝ) ≤ L) (hf : ∀ i, μ.real (f i) ≤ r) :
    μ.real (⋃ i, f i) ≤ L*r := by
  refine (measureReal_iUnion_fintype_le (μ := μ) f).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (mul_le_mul_of_nonneg_right hn hr)

theorem markov [IsFiniteMeasure μ] (h : Cover μ N) (i : Fin h.n) :
    μ.real {ω | 1 ≤ |h.X i ω|} ≤ h.C*N^(-(h.p:ℝ)/20) := by
  have he := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => pow_nonneg (abs_nonneg (h.X i ω)) h.p) (h.integrable i) 1
  rw [one_mul] at he
  refine (measureReal_mono (μ := μ) ?_).trans (he.trans (h.moment i))
  intro x hx
  change 1 ≤ |h.X i x| at hx
  exact one_le_pow₀ (n := h.p) hx

theorem rare [IsProbabilityMeasure μ] (h : Cover μ N) (hn : 1 ≤ N) :
    μ.real h.bad ≤ (N⁻¹)^12 := by
  have hC := mul_nonneg h.nonneg
    (Real.rpow_nonneg (zero_le_one.trans hn) (-(h.p:ℝ)/20))
  refine (measureReal_union_le (μ := μ) _ _).trans ?_
  refine (add_le_add (tests h.active (Real.exp_pos _).le h.count_active h.activation)
    (tests (fun j => {ω | 1 ≤ |h.X j ω|}) hC h.count_test h.markov)).trans ?_
  rw [← mul_add]
  exact h.price

/-- Once p/20 exceeds the exponent of the grid size by more than 12,
the two estimates together pay the required exceptional probability. -/
theorem eventual_price (A C : ℝ) {c : ℝ} {p : ℕ} (hc : 0 < c)
    (hp : A+12 < (p:ℝ)/20) :
    ∀ᶠ N : ℝ in atTop, N^A * (Real.exp (-c*N) + C*N^(-(p:ℝ)/20)) ≤ (N⁻¹)^12 := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A+12) c hc).add
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul C)
  rw [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with N h hn
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos hn _)]
  change N^(A+12) * Real.exp (-c*N) + C*N^(-((p:ℝ)/20-(A+12))) ≤ 1 at h
  have h12 : N^(12:ℝ) = N^12 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast N 12
  rw [show -((p:ℝ)/20-(A+12)) = (A+12) + (-(p:ℝ)/20) by ring,
    Real.rpow_add hn (A+12),Real.rpow_add hn A,h12] at h
  exact le_trans (le_of_eq (by ring)) h

end Cover
end Critical.ShortTest

