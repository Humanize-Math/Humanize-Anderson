import Critical.AlarmColumnSampling

/-! Initial fourth moment of the smoothed column at any spatial
point. Two deterministic convolutions have uniformly bounded sum,
one from the resolvent and one from the point reading. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance colFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}



variable {Z I : Type} [MeasurableSpace Z] {μ : Measure Z} [Fintype I]

private theorem col_square (c f : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i*f i)^2 ≤ (∑ i, c i)*(∑ i, c i*(f i)^2) := by
  calc
    _ ≤ ∑ i, ∑ j, (c i*(f i)^2 * c j + c i*(c j*(f j)^2))/2 := by
      rw [sq,Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      linarith only [mul_nonneg (mul_nonneg (hc i) (hc j)) (sq_nonneg (f i-f j))]
    _ = _ := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      ring


theorem col_fourth {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) (hd : ∑ i, c i ≤ C)
    {Y : I → Z → ℝ} (hm : 0 ≤ M)
    (hi : ∀ i, Integrable (fun z => (Y i z)^4) μ)
    (he : ∀ i, (∫ z, (Y i z)^4 ∂μ) ≤ M)
    {F : Z → ℝ} (hb : ∀ z, 0 ≤ F z) (hu : ∀ z, F z ≤ ∑ j, c j*Y j z) :
    (∫ z, (F z)^4 ∂μ) ≤ C^4*M := by
  by_cases hf : Integrable (fun z => (F z)^4) μ
  · let d := ∑ i, c i
    have hh : 0 ≤ d := Finset.sum_nonneg fun j _ => hc j
    have ht (z) : (F z)^4 ≤ d^3 * ∑ j, c j * (Y j z)^4 := by
      have h₁ := col_square c (fun j => Y j z) hc
      have h₂ := col_square c (fun j => Y j z ^ 2) hc
      simp only [← pow_mul,show (2:ℕ)*2 = 4 from rfl] at h₂
      refine (pow_le_pow_left₀ (hb z) (hu z) 4).trans ?_
      nth_rw 1 [show (4:ℕ) = 2*2 from rfl,pow_mul]
      refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg d)).trans_eq (by unfold d; ring)
    have h₀ (i : I) (_ : i ∈ Finset.univ) := (hi i).const_mul (c i)
    have hv := integral_mono hf ((integrable_finset_sum _ h₀).const_mul (d^3)) ht
    rw [integral_const_mul,integral_finset_sum _ h₀] at hv
    simp_rw [integral_const_mul] at hv
    have hi' := Finset.sum_le_sum (s := Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (he j) (hc j)
    rw [← Finset.sum_mul] at hi'
    refine hv.trans ((mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ d^3)).trans ?_)
    exact (show d^3*(d*M) = d^4*M by ring).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hd _) hm)
  · rw [integral_undef hf]
    positivity

theorem sample_fourth (hw : 0 < w) (hd : 0 < δ) (hk : 0 < κ)
    (b : Cover w) (p : Z → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (ht : ∀ z, (p z).Transfer w κ) (h : Located (sampleDual hw hG x) x w C γ)
    (hM : 0 ≤ M)
    (hi : ∀ j, Integrable (fun z => ‖slice b j ((p z).U unitVector)‖^4) μ)
    (h₄ : ∀ j, (∫ z, ‖slice b j ((p z).U unitVector)‖^4 ∂μ) ≤ M) :
    (∫ z, ‖unitHeat (show 0 < w^2/8 by positivity) ((p z).effective unitVector) x‖^4 ∂μ) ≤
      (sampleCost C γ * greenCost δ κ 1 / w^2)^4*M := by
  let f := sampleDual hw hG x
  let e (i j) := Real.exp (-(2*κ/3)*(dist (b.center i) (b.center j)/w))
  let c (a : Fin b.n × Fin b.n) := ‖slice b a.1 f‖ * (w^2 * localGreen δ κ 1 * e a.1 a.2)
  let Y (a : Fin b.n × Fin b.n) (z : Z) := ‖slice b a.2 ((p z).U unitVector)‖
  have hh := green_nonneg hd κ 1
  have hc : ∑ i, c i ≤ sampleCost C γ*greenCost δ κ 1 / w^2 := by
    rw [Fintype.sum_prod_type]
    unfold c
    simp_rw [← Finset.mul_sum]
    exact h.bounded b (greenCost_nonneg hd _ _) _ fun i =>
      (mul_le_mul_of_nonneg_left (decay_sum b hw h.unit (by positivity : 0 < 2*κ/3) (b.center i))
        (by positivity : 0 ≤ w^2*localGreen δ κ 1)).trans_eq (by unfold greenCost; ring)
  refine col_fourth (Y := Y) (F := fun z => ‖unitHeat (show 0 < w^2/8 by positivity)
      ((p z).effective unitVector) x‖) (fun i => by unfold c e; positivity) hc hM
    (fun a => hi a.2) (fun a => h₄ a.2) (fun z => norm_nonneg _) ?_
  intro z
  dsimp only
  rw [sample_formula hw,Medium.state,sub_right_comm,sub_self,zero_sub,inner_neg_right,norm_neg,
    Fintype.sum_prod_type]
  refine (slice_pair b _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hb := ball_sum hw h.unit hd hk (ht z) b ((p z).U unitVector) (b.center i) 1
  rw [one_mul] at hb
  refine (mul_le_mul_of_nonneg_left ((slice_ball b i _).trans hb) (norm_nonneg _)).trans_eq ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold c e Y; ring

end Critical.Shield.Alarm.Mass
