import Critical.AlarmEndCluster

/-! The diagonal heat profile obeys a cluster estimate at the
same rate as the connected two-point function. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endSmearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance endSmearProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

variable {κ x J A : ℝ}
local notation "w" => Real.exp x

theorem HeatBound.diagonal (h : HeatBound x κ A) (hj : SpatialCost κ J)
    (z : Ends (Fin 2)) (i j : Fin 2 × Bool) (u : UnitTorus) :
    ‖common x z u‖ ≤ (A/w^4)^4 * Real.exp (-(κ*(dist (z i) (z j)/w))) *
      radial κ w (u-z i) := by
  have hA := zero_le_one.trans h.large
  rw [common,norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun k _ => h.bound (z k) u)).trans ?_
  rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum,← Finset.sum_div,
    Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    mul_assoc,radial,dist_zero_right,← dist_eq_norm,dist_comm u,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have he (k : Fin 2 × Bool) : dist (z k) u ≤ ∑ l, dist (z l) u :=
    Finset.single_le_sum (f := fun l => dist (z l) u) (fun _ _ => dist_nonneg)
      (Finset.mem_univ _)
  have ht := dist_triangle_right (z i) (z j) u
  have hw : 0 < w := Real.exp_pos _
  have h₀ : dist (z i) (z j)+dist (z i) u ≤ 9 * ∑ l, dist (z l) u := by
    linarith only [he i,he j,ht,dist_nonneg (x := z i) (y := u)]
  have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₀ hw.le) hj.positive.le
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

theorem HeatBound.spread_smear (h : HeatBound x κ A) (hj : SpatialCost κ J) :
    Spread (n := 2) κ w (A^4*J) (smear x) := by
  intro z i j
  have hw : 0 < w := Real.exp_pos _
  have hi : Integrable (fun u : UnitTorus => radial κ w (u-z i)) volume :=
    ((radial_cont _ _).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hi.const_mul _)
    (.of_forall (h.diagonal hj z i j))).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hj.shift hw (z i)) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem smear_mass (x : ℝ) : (∫ z, smear (I := Fin 2) x z) = 1 := by
  simpa [testing,glued,test,leg] using
    tested_smear x (fun _ : Fin 2 => (none,none))

theorem pair_cost_zero (C : Ends (Fin 2) → ℂ) : cost 0 x C = ∫ z, ‖C z‖ := by
  simp only [cost,weighed,mul_zero,zero_mul,Real.exp_zero,one_mul]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 4 (Real.exp_pos _).ne')

end Critical.Shield.Alarm.Mass.Force
