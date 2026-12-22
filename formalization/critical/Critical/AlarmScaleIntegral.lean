import Critical.AlarmEndCluster

/-! A stationary integrable majorant for arbitrary slot arrays.
No simultaneous stationarity assumption on the array is required. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleIntegralFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance scaleIntegralProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {n : ℕ} {κ x K B q J : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

def density (n : ℕ) (κ x K : ℝ) (z : Ends (Fin n)) : ℂ :=
  ((K/(Real.exp x)^(6*n) * Real.exp (-(κ*(extent z/Real.exp x))) : ℝ) : ℂ)

theorem density_cont (n : ℕ) (κ x K : ℝ) : Continuous (density n κ x K) := by
  unfold density extent
  fun_prop

theorem density_shift (κ x K : ℝ) (a : UnitTorus) (z : Ends (Fin n)) :
    density n κ x K (fun i => z i+a) = density n κ x K z := by
  simp only [density,extent,dist_add_right]

theorem density_spread (n : ℕ) (hk : 0 < κ) (hK : 0 ≤ K) :
    Spread κ w K (density n κ x K) := by
  intro z i j
  rw [density,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (extent_dist z i j)
      (Real.exp_pos _).le) hk.le))) (by positivity)

theorem Spread.estimate (h : Spread κ w K C) (hk : 0 < κ) (hK : 0 ≤ K)
    (hn : n ≤ 4) (hp : 0 < n) (z : Ends (Fin n)) :
    ‖C z‖ ≤ ‖density n (κ/64) x K z‖ := by
  letI : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  let D (i : (Fin n × Bool) × (Fin n × Bool)) := dist (z i.1) (z i.2)
  obtain ⟨⟨i,j⟩,_,hh⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have he (a b) : dist (z a) (z b) ≤ dist (z i) (z j) := hh (a,b) (Finset.mem_univ _)
  have hz := extent_le hn dist_nonneg he
  rw [density,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (h z i j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (by positivity))
  have hi := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz (Real.exp_pos x).le) hk.le
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

theorem Spread.integrate (h : Spread κ w K C) (hk : 0 < κ) (hK : 0 ≤ K)
    (hn : n ≤ 4) (hp : 0 < n) (hj : SpatialCost (κ/64/16) J) :
    (∫ z, ‖C z‖) * w^4 / w^(2*n) ≤ K*(1+J)^7 := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  have hr := density_spread (x := x) n (by positivity : 0 < κ/64) hK
  have hd := hr.cost_bound (by positivity) hK hn hp hj (density_cont _ _ _ _) (density_shift _ _ _)
  refine le_trans ?_ hd
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  have hi := (weighed_cont (κ := κ/64/1024) («w» := w) (density_cont n (κ/64) x K)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi (.of_forall ?_)
  intro z
  have he := extent_nonneg z
  exact (h.estimate hk hK hn hp z).trans (le_mul_of_one_le_left
    (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))

theorem Spread.refine_bound (h : Spread κ w K C)
    (hq : 0 < q) (hb : ∀ z, ‖C z‖ ≤ B/w^(6*n)) :
    Spread (κ/769) w (q⁻¹*B+q^768*K) C := by
  intro z i j
  let y := κ/769 * (dist (z i) (z j)/w)
  have he : Real.exp y ≤ q⁻¹ + q^768 * Real.exp (769*y) := by
    by_cases h : Real.exp y ≤ q⁻¹
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hh : 1 ≤ q * Real.exp y := by
      rw [← div_le_iff₀' hq,one_div]
      exact (not_le.mp h).le
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have he : Real.exp (769*y) = Real.exp y ^ 768 * Real.exp y := by
      rw [← Real.exp_nat_mul,← Real.exp_add]
      norm_num
      ring_nf
    rw [he,← mul_assoc,← mul_pow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hh)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  rw [show 769*y = κ*(dist (z i) (z j)/w) by unfold y; ring] at he
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg (C z))).trans ?_
  rw [mul_add,add_div,mul_comm _ q⁻¹,mul_div_assoc,mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (hb z) (by positivity)) ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha := h z i j
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at ha
  exact ha

end Critical.Shield.Alarm.Mass.Force
