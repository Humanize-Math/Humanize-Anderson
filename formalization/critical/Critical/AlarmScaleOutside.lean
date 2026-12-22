import Critical.AlarmScalePoints
import Critical.AlarmEndTape
import FixedMass.CumulantRarePerturbation

/-! A changed region can affect a heat slot only over a distance of
order its radius, with an exponentially small remainder. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance scaleOutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem peeled_crossing {δ : ℝ} (hd : 0 < δ) :
    ∃ B b : ℝ, 0 ≤ B ∧ 0 < b ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {t : ℝ} (ht : 0 < t), t = w^2/16 →
    ∀ {d : Kinetic} {a : RealAxis.HeatSymbol} {G : KineticMatrix}
      (hG : matrixCube G (1/8)), d = matrixKinetic G hG → a = matrixHeat G hG →
    ∀ (p q : Medium a d (w^2) δ), Decay.Prepared p.U w heatCost → Decay.Prepared q.U w heatCost →
    ∀ (x y : UnitTorus),
      let Y := heat ht p (x,y) - heat ht q (x,y)
      w^6*|Y| ≤ B ∧ ∀ R : ℝ, 0 < R →
        (∀ f, Inside f x (48*(R*w)) → p.U f = q.U f) → w^6*|Y| ≤ B*Real.exp (-(b*R)) := by
  have ha : 0 < (1:ℝ)/16 := by norm_num
  have ht₀ : DiagonalTail (1/16) (1/16) := diagonal_tail ha _
  obtain ⟨C,γ,_,hγ,hb⟩ := ht₀.sources ha
  obtain ⟨κ,hκ,hloc⟩ := matrix_localize hd (by unfold heatCost; positivity : 0 ≤ heatCost)
  let A := 2*entryCost δ C κ
  let b := min κ γ/64
  have hp : 0 < b := by unfold b; positivity
  have hA : 0 ≤ A := by unfold A entryCost; positivity
  refine ⟨A,b,hA,hp,?_⟩
  intro w hw hu hπ t ht he d a G hG hd' ha' p q hp' hq' x y Y
  subst d a
  have hs : 1/16*w^2 = t := by rw [he]; ring
  have ht' : 4*t ≤ 1 := by rw [he]; linarith only [pow_le_one₀ hw.le hu (n := 2)]
  have hsrc := hb hw hu hπ ht hs.le hs.ge ht' hG
  have hl := hloc hw hu hπ hG p hp'
  have hr := hloc hw hu hπ hG q hq'
  constructor
  · refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hw.le 6)).trans ?_
    rw [mul_add]
    refine (add_le_add (off_diagonal hsrc hw hu hd hκ p hl x y)
      (off_diagonal hsrc hw hu hd hκ q hr x y)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right hA (edge_le_one hp hw x y))
    unfold A edge b
    rw [neg_mul]
    ring
  intro R hR heq
  have hf : FormError (ham p) (ham q) (w^2) 0 (testing (48*(R*w)) x) := by
    intro f h
    have hu : ham p f = ham q f := by
      change (matrixKinetic G hG).D f + p.U f = (matrixKinetic G hG).D f + q.U f
      rw [heq _ h]
    rw [Screen.form,Screen.form,hu,sub_self,abs_zero,mul_zero,zero_mul]
  have hh' := difference (y := y) hsrc hw hu hd hκ p q hl hr hR le_rfl hf
  rw [mul_zero,add_zero] at hh'
  exact hh'.trans_eq (by unfold A b; ring_nf)

theorem reduce_exponential {a B : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℝ in atTop, B*Real.exp (-(a*N)) ≤ N^(-6:ℝ) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℝ) a ha).const_mul B
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)]
    with N he hn
  rw [Real.rpow_neg hn.le,← one_div,le_div_iff₀ (by positivity)]
  rw [← neg_mul]
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

theorem changes_of_rare {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {A c x N : ℝ} (ha : 0 ≤ A) (hc : 0 < c) (hn : 0 < N)
    (he : 2*A*Real.exp (-(c/4*N)) ≤ N^(-6:ℝ)) {E : Set Z} (hE : μ.real E ≤ Real.exp (-(c*N)))
    {U : Z → ℂ} (hm : Measurable U) (hu : ∀ z, (Real.exp x)^6*‖U z‖ ≤ A)
    (hv : ∀ z, z ∉ E → (Real.exp x)^6*‖U z‖ ≤ A*Real.exp (-(c*N)))
    {n : ℕ} (h₁ : 0 < n) (h₂ : n ≤ 4) :
    eLpNorm U n μ ≤ ENNReal.ofReal (N^(-6:ℝ)/(Real.exp x)^6) := by
  let F := {z | A*Real.exp (-(c*N)) < (Real.exp x)^6*‖U z‖}
  have hf : MeasurableSet F := measurableSet_lt measurable_const (hm.norm.const_mul _)
  have hprob : μ F ≤ ENNReal.ofReal (Real.exp (-(c*N))) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono
      (show F ⊆ E from fun z hz => Classical.byContradiction fun h => (not_lt_of_ge (hv _ h)) hz)).trans hE)
  have hi := eLpNorm_le_of_small_exception (X := U) hf
    (by positivity : 0 ≤ A/(Real.exp x)^6)
    (by positivity : 0 ≤ A*Real.exp (-(c*N))/(Real.exp x)^6)
    (by positivity) hprob h₁ (.of_forall fun z => (le_div_iff₀' (by positivity)).mpr (hu z))
    (.of_forall fun z hz => (le_div_iff₀' (by positivity)).mpr (not_lt.mp hz))
  have hs : (1:ℝ)/4 ≤ 1/(n:ℝ) := one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast h₂)
  have hg : Real.exp (-(c*N)) ^ (1/(n:ℝ)) ≤ Real.exp (-(c/4*N)) := by
    rw [← Real.exp_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hc hn).le]
  have hd : Real.exp (-(c*N)) ≤ Real.exp (-(c/4*N)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_pos hc hn])
  refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_mul_eq_mul_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left hd ha,mul_le_mul_of_nonneg_left hg ha]

end Critical.Shield.Alarm.OffBall.Source
