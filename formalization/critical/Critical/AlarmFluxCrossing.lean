import Critical.AlarmFluxLocal
import Critical.JointOffJumpWeight

/-! A weighted marked crossing is exponentially small off a
neighborhood of active sites. The proof uses the incoming gap
and the outgoing gap at the very same radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Decay Collar

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ D H c : ℝ} {ht : 0 < t}
  {x y z : UnitTorus} {j : ℕ}


private theorem combine {A w b R F : ℝ} (hb : 0 < b) (hw : 0 < w) (hA : 0 ≤ A)
    {x y : UnitTorus} (h : w^6*|F| ≤ A*edge b w x y)
    (h' : w^6*|F| ≤ A*Real.exp (-(b*R))) :
    |w^6*(1+dist x y/w)^16*F| ≤ A*loss (b/2)*Real.exp (-(b/2*R)) := by
  let d := dist x y/w
  have hh : w^6*|F| ≤ A*(edge (b/2) w x y*Real.exp (-(b/2*R))) := by
    unfold edge at *
    rw [← Real.exp_add]
    rcases le_total R d with hr|hr
    · exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by unfold d at hr; linarith only [mul_le_mul_of_nonneg_left hr hb.le])) hA)
    · exact h'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by unfold d at hr; linarith only [mul_le_mul_of_nonneg_left hr hb.le])) hA)
  have he := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (edge_polynomial (half_pos hb) hw x y) (Real.exp_nonneg _)) hA)
  have hd : 0 < (1+dist x y/w)^16 := by positivity
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ w^6*(1+dist x y/w)^16),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right he hd.le).trans_eq ?_
  unfold physicalNonlinearWeight
  field_simp [hd.ne']
  ac_rfl

private theorem gram_difference {u v u' v' : UnitTorusL2} {A B : ℝ}
    (hu : ‖u‖ ≤ A) (hv' : ‖v'‖ ≤ A) (h : ‖u-u'‖ ≤ B) (h' : ‖v-v'‖ ≤ B) :
    |(⟪u,v⟫_ℂ).re - (⟪u',v'⟫_ℂ).re| ≤ 2*B*A := by
  rw [← Complex.sub_re,show ⟪u,v⟫_ℂ - ⟪u',v'⟫_ℂ = ⟪u,v-v'⟫_ℂ + ⟪u-u',v'⟫_ℂ by
    rw [inner_sub_left,inner_sub_right]; abel]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul hu h' (norm_nonneg _) ((norm_nonneg _).trans hu)))
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul h hv' (norm_nonneg _) ((norm_nonneg _).trans h)))).trans_eq ?_
  ring

theorem crossing_cost {δ : ℝ} (hd : 0 < δ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {t : ℝ} (ht : 0 < t), t = w^2/8 →
    ∀ {d : Kinetic} {a : RealAxis.HeatSymbol} {G : KineticMatrix}
      (hG : matrixCube G (1/8)), d = matrixKinetic G hG → a = matrixHeat G hG →
    ∀ (p q : Medium a d (w^2) δ), Decay.Prepared p.U w heatCost → Decay.Prepared q.U w heatCost →
    ∀ (x y : UnitTorus),
      let Y := w^6*(1+dist x y/w)^16*(slot ht p (x,y) - slot ht q (x,y))
      |Y| ≤ B ∧ ∀ R : ℝ, 0 < R →
        (∀ f, Inside f x (48*(R*w)) → p.U f = q.U f) → |Y| ≤ B*Real.exp (-(b*R)) := by
  have ha : 0 < (1:ℝ)/8 := by norm_num
  have ht₀ : DiagonalTail (1/8) (1/8) := diagonal_tail ha _
  obtain ⟨C,γ,hC,hγ,hb⟩ := ht₀.sources ha
  obtain ⟨κ,hκ,hloc⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  let b := min κ γ/256
  let A := max (2*farCost δ C κ) (6*slopeCost δ C κ 0*(C/δ))
  have hp : 0 < b := by unfold b; positivity
  have hA : 0 ≤ A := by unfold A farCost tip; positivity
  refine ⟨A*loss (b/2),b/2,mul_nonneg hA (loss_nonneg _),half_pos hp,?_⟩
  intro w hw hu hπ t ht he d a G hG hd' ha' p q hp' hq' x y Y
  subst d a
  have hs : 1/8*w^2 = t := by rw [he]; ring
  have ht' : 4*t ≤ 1 := by rw [he]; linarith only [pow_le_one₀ hw.le hu (n := 2)]
  have hsrc := hb hw hu hπ ht hs.le hs.ge ht' hG
  have hl := hloc hw hu hπ hG p hp'
  have hr := hloc hw hu hπ hG q hq'
  have hh : w^6*|slot ht p (x,y)-slot ht q (x,y)| ≤ A*edge b w x y := by
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (far hsrc hw hu hd hκ p hl x y) (far hsrc hw hu hd hκ q hr x y))) (pow_nonneg hw.le 6)).trans ?_
    have h₀ : b ≤ min κ γ/128 := div_le_div_of_nonneg_left (le_min hκ.le hγ.le)
      (by norm_num) (by norm_num)
    have h₁ : 2*farCost δ C κ ≤ A := le_max_left _ _
    unfold edge
    rw [neg_mul]
    refine le_trans ?_ (mul_le_mul h₁ (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right h₀ (div_nonneg (dist_nonneg (x := x) (y := y)) hw.le))))
      (Real.exp_pos _).le hA)
    exact le_of_eq (by field_simp; ring)
  constructor
  · have hh' := combine (R := 0) hp hw hA hh (by
      rw [mul_zero,neg_zero,Real.exp_zero,mul_one]
      exact hh.trans (mul_le_of_le_one_right hA (edge_le_one hp hw x y)))
    simpa only [mul_zero,neg_zero,Real.exp_zero,mul_one] using hh'
  intro R hR heq
  have hf : FormError (ham p) (ham q) (w^2) 0 (testing (48*(R*w)) x) := by
    intro f h
    have hu : ham p f = ham q f := by
      change (matrixKinetic G hG).D f + p.U f = (matrixKinetic G hG).D f + q.U f
      rw [heq _ h]
    rw [Screen.form,Screen.form,hu,sub_self,abs_zero,mul_zero,zero_mul]
  apply combine hp hw hA hh
  by_cases hxy : R*w ≤ dist x y
  · exact hh.trans (mul_le_mul_of_nonneg_left (by
      unfold edge
      rw [neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hw).mpr hxy) hp.le))) hA)
  let r := 192*(R*w)
  have he' : R*w ≤ r/(32*Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (show 32*Real.pi ≤ 192 by linarith only [Real.pi_le_four])
      (mul_pos hR hw).le).trans_eq (mul_comm _ _)
  have hf' : FormError (ham p) (ham q) (w^2) (0*Real.exp (-(2*b*(r/w)))) (testing (r/4) x) := by
    rw [show r/4 = 48*(R*w) by unfold r; ring,zero_mul]
    exact hf
  have hh' (z) (hz : dist z x ≤ R*w) :=
    vector_change hsrc hw hu hd hκ p q hl hr le_rfl (by unfold r; positivity : 0 < r)
      (hz.trans he') hf'
  have h₁ := hh' x ((dist_self _).trans_le (mul_pos hR hw).le)
  have h₂ := hh' y ((dist_comm _ _).trans_le (le_of_not_ge hxy))
  rw [slot_eq,slot_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (w^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (gram_difference (vector_norm hsrc hw hd p x) (vector_norm hsrc hw hd q y) h₁ h₂)
      (by positivity)) (by positivity)).trans ?_
  have h₃ : 6*slopeCost δ C κ 0*(C/δ) ≤ A := le_max_right _ _
  have h₄ : rate κ γ (2*b) = b := by
    rw [rate,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_self _
  rw [h₄,show r/w = 192*R by unfold r; field_simp; ring]
  have h₅ : Real.exp (-(b*(192*R))) ≤ Real.exp (-(b*R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hR]) hp.le))
  refine le_trans ?_ (mul_le_mul h₃ h₅ (Real.exp_pos _).le hA)
  exact le_of_eq (by field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

