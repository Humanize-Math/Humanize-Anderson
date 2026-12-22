import Critical.JointOffJumpWeight
import PaperAlignment.PrefixWidth

/-! The off-diagonal polynomial weight and event decay at a short heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace
local instance thinWeightedCross1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

private theorem combine_σ {A w b R F : ℝ} (hb : 0 < b) (hw : 0 < w) (hA : 0 ≤ A)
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

theorem crossing_cost_σ {δ : ℝ} (hd : 0 < δ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {t : ℝ} (ht : 0 < t), t = σₕ*w^2 →
    ∀ {d : Kinetic} {a : RealAxis.HeatSymbol} {G : KineticMatrix}
      (hG : matrixCube G (1 / (8:ℝ))), d = matrixKinetic G hG → a = matrixHeat G hG →
    ∀ (p q : Medium a d (w^2) δ), Decay.Prepared p.U w heatCost → Decay.Prepared q.U w heatCost →
    ∀ (x y : UnitTorus),
      let Y := w^6*(1+dist x y/w)^16*(heat ht p (x,y) - heat ht q (x,y))
      |Y| ≤ B ∧ ∀ R : ℝ, 0 < R →
        (∀ f, Inside f x (48*(R*w)) → p.U f = q.U f) → |Y| ≤ B*Real.exp (-(b*R)) := by
  have ha := ζ₀.pos
  have ht₀ : DiagonalTail (σₕ) (σₕ) := diagonal_tail ha _
  obtain ⟨C,γ,_,hγ,hb⟩ := ht₀.sources ha
  obtain ⟨κ,hκ,hloc⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  let A := 2*entryCost δ C κ
  let b := min κ γ/64
  have hp : 0 < b := by unfold b; positivity
  have hA : 0 ≤ A := by unfold A entryCost; positivity
  refine ⟨A*loss (b/2),b/2,mul_nonneg hA (loss_nonneg _),half_pos hp,?_⟩
  intro w hw hu hπ t ht he d a G hG hd' ha' p q hp' hq' x y Y
  subst d a
  have hs : σₕ*w^2 = t := by rw [he]
  have ht' : 4*t ≤ 1 := by rw [he]; linarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ hw.le hu (n := 2)) ha.le,ζ₀.bound]
  have hsrc := hb hw hu hπ ht hs.le hs.ge ht' hG
  have hl := hloc hw hu hπ hG p hp'
  have hr := hloc hw hu hπ hG q hq'
  have hh : w^6*|heat ht p (x,y)-heat ht q (x,y)| ≤ A*edge b w x y := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hw.le 6)).trans ?_
    rw [mul_add]
    refine (add_le_add (off_diagonal hsrc hw hu hd hκ p hl x y)
      (off_diagonal hsrc hw hu hd hκ q hr x y)).trans_eq ?_
    unfold A edge b
    rw [neg_mul]
    ring
  constructor
  · have hh' := combine_σ (R := 0) hp hw hA hh (by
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
  apply combine_σ hp hw hA hh
  have hh' := difference (y := y) hsrc hw hu hd hκ p q hl hr hR le_rfl hf
  rw [mul_zero,add_zero] at hh'
  exact hh'.trans_eq (by unfold A b; ring_nf)

end Critical.Shield.Alarm.OffBall.Source
