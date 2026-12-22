import Critical.AlarmColumnCrossing
import Critical.AlarmFluxConstantBound

noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance transitBalanceDoseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}



variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]




def doseBill (δ κ M : ℝ) := δ⁻¹^2 * ((M * stateCost δ κ)^2 * (2*4+1)^4)

theorem doseBill_nonneg (δ κ M : ℝ) : 0 ≤ doseBill δ κ M := by
  unfold doseBill
  positivity

theorem dose_l2 (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (b : Cover w) (p q : Z → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (ht : ∀ z, (q z).Transfer w κ) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (A : Fin b.n → Set Z) (hm : ∀ j, MeasurableSet (A j)) (ha : ∀ j, μ.real (A j) ≤ J)
    (hΔ : ∀ z, ‖(p z).U-(q z).U‖ ≤ M/w^2)
    (hl : ∀ z i u, Inside u (b.center i) w →
      Inside (((p z).U-(q z).U) u) (b.center i) (2*w) ∧
      ((∀ j ∈ neighborhood b i 4, z ∉ A j) → ((p z).U-(q z).U) u = 0)) :
    ∃ Y : Z → ℝ, Integrable Y μ ∧ (∫ z, Y z ∂μ) ≤ doseBill δ κ M * J ∧
      ∀ z, ‖(p z).state unitVector-(q z).state unitVector‖^2 ≤ Y z := by
  let c := M * stateCost δ κ
  have hc : 0 ≤ c := mul_nonneg hM (stateCost_nonneg hd κ)
  obtain ⟨Y,hy,hb,hs⟩ := rare_cover b hw hu hc hJ A hm ha
  have h₀ := integrable_finset_sum Finset.univ (fun j _ => hy j)
  refine ⟨fun z => (w^2/δ)^2 * (c * ∑ j, Y j z), (h₀.const_mul c).const_mul _,?_,?_⟩
  · rw [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun j _ => hy j)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)) hc) (sq_nonneg _)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn := mul_le_mul_of_nonneg_right (b.number hw hu)
      (mul_nonneg (doseBill_nonneg δ κ M) hJ)
    rw [one_mul] at hn
    refine le_trans (le_of_eq ?_) hn
    unfold c doseBill
    ring
  · intro z
    let V := ((q z).U-(p z).U) ((q z).state unitVector)
    have he : (p z).state unitVector-(q z).state unitVector = (p z).step.R V := by
      have hh := (q z).perturb (p z) (Stay.wave 0)
      exact sub_eq_iff_eq_add.mpr ((eq_sub_iff_add_eq.mp hh).symm.trans (add_comm _ _))
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (((p z).step.R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((p z).R_norm hd) (norm_nonneg V))) 2).trans ?_
    dsimp only
    rw [mul_pow,Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hh := slice_pair b V V
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
    refine hh.trans (Finset.sum_le_sum (fun i _ => ?_))
    have hh' : ‖slice b i V‖ ≤ c := local_dose hw hu hd hk (ht z) b i hM (hΔ z)
      (fun u hu => (hl z i u hu).1)
    exact mul_le_mul hh' (hs i z _ hh' (fun hz => absent_dose _ _ b i
      (fun u hu => (hl z i u hu).2 hz))) (norm_nonneg _) hc

theorem dose_squares {Y : Z → ℝ}
    (p q : Z → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hr : 0 < R)
    (hy : Integrable Y μ) (hc : (∫ z, Y z ∂μ) ≤ C * R^2)
    (hh : ∀ z, ‖(p z).state unitVector-(q z).state unitVector‖^2 ≤ Y z) :
    |∫ z, (‖(p z).state unitVector‖^2 - ‖(q z).state unitVector‖^2) ∂μ| ≤
      (1+4*C/δ^2)*R := by
  have hu' := pow_le_one₀ hw.le hu (n := 2)
  let a := (4/δ^2)/R
  have h₁ : 0 < a := by unfold a; positivity
  have hi := (integrable_const R (μ := μ)).add (hy.const_mul a)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (.of_forall fun z => ?_)).trans ?_
  swap
  · simp only [Pi.add_apply,integral_add (integrable_const R) (hy.const_mul a),integral_const,
      measureReal_univ_eq_one,one_smul,integral_const_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc h₁.le)).trans_eq ?_
    unfold a
    field_simp
    ring
  let x := (p z).state unitVector
  let y := (q z).state unitVector
  have hx : ‖x‖ ≤ 2/δ := OffBall.Source.Mark.state_constant _ hw hu' hd (hG := hG) rfl rfl
  have hy : ‖y‖ ≤ 2/δ := OffBall.Source.Mark.state_constant _ hw hu' hd (hG := hG) rfl rfl
  change ‖‖x‖^2 - ‖y‖^2‖ ≤ R+a*Y z
  rw [Real.norm_eq_abs,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul ((add_le_add hx hy).trans_eq (by ring) : ‖x‖+‖y‖ ≤ 4/δ)
    (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hh z) h₁.le))
  change 4/δ * ‖x-y‖ ≤ R+a*‖x-y‖^2
  unfold a
  field_simp
  rw [div_le_div_iff₀ hd (by positivity)]
  linarith only [mul_nonneg hd.le (sq_nonneg (R*δ-2*‖x-y‖))]

end Critical.Shield.Alarm.Mass

