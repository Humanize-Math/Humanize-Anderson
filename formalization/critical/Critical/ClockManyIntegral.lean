import Critical.ClockManyMass

/-! Mass and interpolation for nonstationary derivative tensors. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance manyIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance manyIntegralProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {n : ℕ} {κ x K B q J : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

theorem Spread.dominate_six (h : Spread κ w K C) (hk : 0 < κ) (hK : 0 ≤ K)
    (hn : n ≤ 6) (hp : 0 < n) (z : Ends (Fin n)) :
    ‖C z‖ ≤ ‖density n (κ/144) x K z‖ := by
  letI : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  let D (i : (Fin n × Bool) × (Fin n × Bool)) := dist (z i.1) (z i.2)
  obtain ⟨⟨i,j⟩,_,hh⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have he (a b) : dist (z a) (z b) ≤ dist (z i) (z j) := hh (a,b) (Finset.mem_univ _)
  have hz := extent_six hn dist_nonneg he
  rw [density,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (h z i j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (by positivity))
  have hi := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz (Real.exp_pos x).le) hk.le
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

theorem Spread.integrate_six (h : Spread κ w K C) (hk : 0 < κ) (hK : 0 ≤ K)
    (hn : n ≤ 6) (hp : 0 < n) (hj : SpatialCost (κ/144/16) J) :
    (∫ z, ‖C z‖) * w^4 / w^(2*n) ≤ K*(1+J)^11 := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  have hr := density_spread (x := x) n (by positivity : 0 < κ/144) hK
  have hd := hr.cost_six (by positivity) hK hn hp hj (density_cont _ _ _ _) (density_shift _ _ _)
  refine le_trans ?_ hd
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  have hi := (weighed_cont (κ := κ/144/4096) («w» := w) (density_cont n (κ/144) x K)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi (.of_forall ?_)
  intro z
  have he := extent_nonneg z
  exact (h.dominate_six hk hK hn hp z).trans (le_mul_of_one_le_left
    (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))

variable {N H : ℝ} {α l : ℕ}

theorem Spread.weighted_six (hK : 0 ≤ K) (hH : 0 ≤ H) (hk : 0 < κ)
    (hn : 2 ≤ n) (hu : n ≤ 6) (ha : α+5 ≤ l) (hl : l ≤ 3072) :
    ∀ᶠ N in atTop, ∀ {x : ℝ} {C : Ends (Fin n) → ℂ},
      Spread κ (Real.exp x) K C →
      (∀ z, ‖C z‖ ≤ H*tiny N^l/(Real.exp x)^(6*n)) →
      (∫ z, ‖C z‖) ≤ tiny N^α * scaling n x := by
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < κ/769/144/16)
  have hJ := hj.bound
  filter_upwards [tiny_margins ((H+K)*(1+J)^11),eventually_ge_atTop (1:ℝ)] with N hp hn'
  intro x C h hB
  have ht := tiny_pos (zero_lt_one.trans_le hn')
  have ht' := tiny_small hn'
  have hg := h.refine_bound (by positivity : 0 < tiny N^4) hB
  have he := hg.integrate_six (by positivity) (by positivity) hu (by omega) hj
  rw [← pow_mul] at he
  have h₀ : (tiny N^4)⁻¹ * (H*tiny N^l) ≤ H*tiny N^(α+1) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ H*tiny N^((α+1)+4) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hH
      _ = _ := by rw [pow_add]; ring
  have h₁ : tiny N^(4*768)*K ≤ K*tiny N^(α+1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by omega)) hK
  have hb : (∫ z, ‖C z‖) * Real.exp x ^ 4 / Real.exp x ^ (2*n) ≤ tiny N^α := by
    refine he.trans ((mul_le_mul_of_nonneg_right (add_le_add h₀ h₁) (by positivity)).trans ?_)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le α),pow_nonneg ht.le α]
  rw [show 2*n = (2*n-4)+4 by omega,pow_add,
    mul_div_mul_right _ _ (pow_ne_zero _ (Real.exp_pos _).ne')] at hb
  exact (div_le_iff₀ (by positivity : 0 < (Real.exp x)^(2*n-4))).mp hb

end Critical.Shield.Alarm.Mass.Force


