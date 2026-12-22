import Critical.AnnulusEvenPair

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 480000

variable {α H : Type} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure α} {k : ℕ} {Y N : α → ℝ} {a : H} {U : α → H} {D : ℝ}


local notation "γ" => gaussianReal 0 1

private theorem standard_mgf (x : ℝ) :
    Integrable (fun t : ℝ => Real.exp (x*t)) γ ∧
      (∫ t : ℝ, Real.exp (x*t) ∂γ) = Real.exp (x^2/2) := by
  have he : (∫ t : ℝ, Real.exp (x*t) ∂γ) = Real.exp (x^2/2) := by
    have hz : Measure.map (id : ℝ → ℝ) γ = gaussianReal 0 1 := Measure.map_id
    simpa only [mgf,id_eq,zero_mul,zero_add,NNReal.coe_one,one_mul] using
      mgf_gaussianReal hz x
  exact ⟨by
    by_contra h
    exact (Real.exp_pos _).ne' (he.symm.trans (integral_undef h)),he⟩

private theorem polynomial_power (n : ℕ) (hn : n ≠ 0) :
    (∫ t : ℝ, ‖t‖^n ∂γ) ≤ ((n:ℝ)*(2*Real.exp (1/2)))^n := by
  have h₁ := standard_mgf 1
  have h₂ := standard_mgf (-1)
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h : ∀ t : ℝ, ‖t‖^n ≤ (n:ℝ)^n*(Real.exp (1*t)+Real.exp (-1*t)) := by
    intro t
    have hu : ‖t‖ ≤ (n:ℝ)*Real.exp (‖t‖/n) := by
      exact (div_le_iff₀' hp).mp (by linarith only [Real.add_one_le_exp (‖t‖/n)])
    refine (pow_le_pow_left₀ (norm_nonneg _) hu n).trans ?_
    rw [mul_pow,←Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne',Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le n)
    rw [one_mul,neg_mul,one_mul]
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos ht]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hu := (Cylindrical.Channel.standard_moments n).integrable_norm_pow hn
  refine (integral_mono hu ((h₁.1.add h₂.1).const_mul ((n:ℝ)^n)) h).trans ?_
  simp only [Pi.add_apply, integral_const_mul, integral_add h₁.1 h₂.1, h₁.2,h₂.2,
    one_pow,neg_sq,mul_pow,←two_mul]
  rw [←mul_pow 2]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (show (1:ℝ) ≤ 2*Real.exp (1/2) by
    linarith only [Real.add_one_le_exp (1/2)]) hn) (pow_nonneg hp.le _)

/-- The Gaussian price is taken after extracting the root of the moment. -/
def linearPair (k : ℕ) := 1 + Turn.stop * (((2*k:ℕ):ℝ)*(2*Real.exp (1/2)))

theorem linearPair_one (k : ℕ) : 1 ≤ linearPair k := by
  have := Turn.stop_nonneg
  exact le_add_of_nonneg_right (by positivity)

theorem gaussian_linear {k : ℕ} (hk : k ≠ 0) : Region.gaussianCost k ≤ linearPair k ^ (2*k) := by
  have := Turn.stop_nonneg
  unfold Region.gaussianCost linearPair
  refine (mul_le_mul_of_nonneg_left (polynomial_power _ (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk))
    (pow_nonneg Turn.stop_nonneg _)).trans ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _

theorem linear_primitive (hk : k ≠ 0) (b : Region μ Y N U) (hr : b.Regular)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) (hY : Bound μ (2*k) Y D) :
    Bound μ (2*k) (fun z => N z • U z) (linearPair k * D) := by
  have hp := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk
  have hy : (fun z => Y z ^ (2*k)) = (fun z => ‖Y z‖ ^ (2*k)) := by
    funext z
    rw [Real.norm_eq_abs,pow_mul,pow_mul,sq_abs]
  have hc : Integrable (fun z => Y z ^ (2*k)) μ := hy.symm ▸ hY.mem.integrable_norm_pow hp
  obtain ⟨hu,hb⟩ := b.primitive_even hk hr hi hc
  have ha := ((hr.2.1.aestronglyMeasurable (μ:=μ)).smul hr.2.2.1)
  have he : (fun z => ‖N z • U z‖ ^ (2*k)) =
      (fun z => ‖N z‖ ^ (2*k) * ‖U z‖ ^ (2*k)) := by
    funext z; rw [norm_smul,mul_pow]
  have hh := linearPair_one k
  refine Bound.of_moment hp (mul_nonneg (zero_le_one.trans hh) hY.pos) ha ?_ ?_
  · rw [he]; exact hu
  rw [he,mul_pow]
  refine hb.trans (mul_le_mul ?_ ?_ ?_ (pow_nonneg (zero_le_one.trans hh) _))
  · exact gaussian_linear hk
  · rw [hy]; exact hY.moment hp
  rw [hy]; exact integral_nonneg fun _ => by positivity

theorem linear_pair (hk : k ≠ 0) (b : Region μ Y N U) (hr : b.Regular)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) (hY : Bound μ (2*k) Y D)
    (ha : ‖a‖ = 1) (c : ℝ) :
    Bound μ (2*k) (fun z => c • (Y z • a - N z • U z)) (‖c‖ * (D + linearPair k * D)) := by
  have hu := linear_primitive hk b hr hi hY
  have hf : Bound μ (2*k) (fun z => Y z • a) D := by
    refine hY.major (hY.measured.smul aestronglyMeasurable_const) ?_
    exact .of_forall fun z => by rw [norm_smul,ha,mul_one]
  exact (hf.sub hu (mul_ne_zero (by decide) hk)).scale c

end Critical.Tangent.Even


