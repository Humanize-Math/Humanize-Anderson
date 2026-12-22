import Critical.AlarmColumnSampling
import Critical.AlarmMassSparse

/-! A localized response to sparse insertions. The positive convolution
majorant is deterministic apart from the individual active labels.
No probabilistic independence of adjacent labels is needed. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance colFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}



variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

theorem local_dose (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    {p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ}
    (ht : q.Transfer w κ) (b : Cover w) (i : Fin b.n)
    (hm : 0 ≤ M) (hΔ : ‖p.U-q.U‖ ≤ M/w^2)
    (ha : ∀ u, Inside u (b.center i) w → Inside ((p.U-q.U) u) (b.center i) (2*w)) :
    ‖slice b i ((q.U-p.U) (q.state unitVector))‖ ≤ M*stateCost δ κ := by
  let v := (q.U-p.U) (q.state unitVector)
  let u := slice b i v
  have he : ‖u‖^2 = ‖⟪(p.U-q.U) u,q.state unitVector⟫_ℂ‖ := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_left,p.symm,q.symm,← inner_sub_right,
      ← ContinuousLinearMap.sub_apply,← neg_sub q.U p.U,ContinuousLinearMap.neg_apply,
      inner_neg_right,norm_neg]
    change ‖u‖^2 = ‖⟪slice b i v,v⟫_ℂ‖
    rw [← slice_inner b i v,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  have hc : ballNorm (b.center i) (2*w) (q.state unitVector) ≤ w^2*stateCost δ κ := by
    refine (state_local hw hu hd hk ht b (b.center i) 2).trans ?_
    unfold stateCost
    linarith only [mul_nonneg (sq_nonneg w) (greenCost_nonneg hd κ 1)]
  change ‖u‖ ≤ _
  rcases (norm_nonneg u).eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg hm (stateCost_nonneg hd _)
  apply le_of_mul_le_mul_left _ hz
  rw [← sq,he]
  refine (inside_inner (ha u (slice_inside b i _))).trans ((mul_le_mul
    (((p.U-q.U).le_opNorm _).trans (mul_le_mul_of_nonneg_right hΔ hz.le))
    hc (by unfold ballNorm; positivity) (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem absent_dose (p q : Medium a d (w^2) δ) (b : Cover w) (i : Fin b.n)
    (ha : ∀ u, Inside u (b.center i) w → (p.U-q.U) u = 0) :
    slice b i ((q.U-p.U) (q.state unitVector)) = 0 := by
  let v := (q.U-p.U) (q.state unitVector)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [slice_inner b i v]
  have he := ha _ (slice_inside b i v)
  rw [ContinuousLinearMap.sub_apply,sub_eq_zero] at he
  change ⟪slice b i v,(q.U-p.U) (q.state unitVector)⟫_ℂ = 0
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,← q.symm,← p.symm,he,sub_self]

theorem rare_cover (b : Cover w) (hw : 0 < w) (hu : w ≤ 1)
    (hM : 0 ≤ M) (hJ : 0 ≤ J) (A : Fin b.n → Set Z)
    (hm : ∀ j, MeasurableSet (A j)) (ha : ∀ j, μ.real (A j) ≤ J) :
    ∃ Y : Fin b.n → Z → ℝ, (∀ i, Integrable (Y i) μ) ∧
      (∀ i, (∫ z, Y i z ∂μ) ≤ M*(2*4+1)^4*J) ∧
      (∀ i z (u : UnitTorusL2), ‖u‖ ≤ M → ((∀ j ∈ neighborhood b i 4, z ∉ A j) → u = 0) →
        ‖u‖ ≤ Y i z) := by
  let s (i) := neighborhood b i 4
  let G (j) := (A j).indicator (fun _ => M)
  have hg (j) : Integrable (G j) μ := (integrable_const _).indicator (hm j)
  have he (j) : (∫ z, G j z ∂μ) ≤ M*J := by
    unfold G
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (ha j) hM
  refine ⟨fun i z => ∑ j ∈ s i, G j z,fun i => integrable_finset_sum _ (fun j _ => hg j),?_,?_⟩
  · intro i
    rw [integral_finset_sum _ (fun j _ => hg j)]
    refine (Finset.sum_le_sum (s := s i) fun j _ => he j).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (nearby b i hw hu (by norm_num : (0:ℝ) < 4))
      (mul_nonneg hM hJ)).trans_eq (by ring)
  · intro i z u hb hn
    have h₀ (j) (_ : j ∈ s i) : 0 ≤ G j z := indicator_nonneg (fun _ _ => hM) _
    by_cases hz : ∀ j ∈ s i, z ∉ A j
    · rw [hn hz,norm_zero]
      exact Finset.sum_nonneg h₀
    push_neg at hz
    obtain ⟨j,hj,hz⟩ := hz
    refine hb.trans (le_trans ?_ (Finset.single_le_sum h₀ hj))
    unfold G
    rw [indicator_of_mem hz]

def sampleRow (δ κ : ℝ) (b : Cover w) (i : Fin b.n) (Y : Fin b.n → Z → ℝ) (z : Z) :=
  w^2 * localGreen δ κ 1 *
    ∑ j, Real.exp (-(2*κ/3)*(dist (b.center i) (b.center j)/w)) * Y j z

omit [IsProbabilityMeasure μ] in
theorem row_estimate (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (b : Cover w) (i : Fin b.n) {Y : Fin b.n → Z → ℝ}
    (hy : ∀ j, Integrable (Y j) μ) (hM : 0 ≤ M)
    (hb : ∀ j, (∫ z, Y j z ∂μ) ≤ M) :
    Integrable (sampleRow δ κ b i Y) μ ∧ (∫ z, sampleRow δ κ b i Y z ∂μ) ≤ w^2*(greenCost δ κ 1*M) := by
  let c (j) := Real.exp (-(2*κ/3)*(dist (b.center i) (b.center j)/w))
  have hi (j) (_ : j ∈ Finset.univ) := (hy j).const_mul (c j)
  refine ⟨(integrable_finset_sum _ hi).const_mul _,?_⟩
  unfold sampleRow
  rw [integral_const_mul,integral_finset_sum _ hi]
  simp_rw [integral_const_mul]
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hb j) (show 0 ≤ c j from (Real.exp_pos _).le)
  rw [← Finset.sum_mul] at he
  have hk' := green_nonneg hd κ 1
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
    (decay_sum b hw hu (by positivity) (b.center i)) hM)) (by positivity :
      0 ≤ w^2 * localGreen δ κ 1)).trans_eq ?_
  unfold greenCost
  ring

end Critical.Shield.Alarm.Mass
