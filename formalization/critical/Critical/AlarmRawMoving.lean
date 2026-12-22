import Critical.AlarmRawSelected
import Critical.AlarmMaskDirect
import Critical.AlarmByMasks

/-! The bounded-history branch of the activation proof. No limit of
a potential applied to an unknown vector is assumed. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Direct
variable {J : ℕ}

private def η (j : ℕ) := (2⁻¹:ℝ)^j
private theorem ηpos (j : ℕ) : 0 < η j := by unfold η; positivity

def cleanScale {w : ℕ → Window} (hp : Tendsto (fun n => (w n).L) atTop atTop) :
    TestingScale w where
  period := hp
  α := 0
  nonnegative := le_rfl
  τ p := η p.1*(w p.2).t
  positive p := mul_pos (ηpos _) (w p.2).pos
  small := by
    refine tendsto_rareIteratedLimit_of_fixed_limits (b := η)
      (fun j => tendsto_const_nhds.congr' (.of_forall fun n => ?_))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num))
    exact (mul_div_cancel_right₀ _ (w n).pos.ne').symm

theorem cleanScale_frozen {w : ℕ → Window} (hp : Tendsto (fun n => (w n).L) atTop atTop) :
    (cleanScale hp).frozen :=
  .of_forall fun j => ⟨η j,ηpos j,tendsto_const_nhds.congr' (.of_forall fun n =>
    (mul_div_cancel_right₀ _ (w n).pos.ne').symm)⟩

theorem cleanScale_test {w : ℕ → Window} (hp : Tendsto (fun n => (w n).L) atTop atTop)
    (p : ℕ × ℕ) (u : UnitTorusL2) : (cleanScale hp).S p u = u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [TestingScale.S,terminalSmoothing_repr]
  simp only [cleanScale,zero_mul,neg_zero,mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul]

private theorem pair_loss (w : Window) (V : UnitTorusOperator) {K : ℝ} (hb : w.t*‖V‖ ≤ K)
    (k y : EuclideanRealL2) (u : UnitTorusL2) :
    |w.t*(⟪w.view.adjoint k,-V (w.view.adjoint y)⟫_ℂ).re -
      w.t*(⟪w.view.adjoint k,-V u⟫_ℂ).re| ≤ K*‖k‖*‖u-w.view.adjoint y‖ := by
  rw [← mul_sub,← Complex.sub_re,← inner_sub_right,neg_sub_neg,← map_sub,abs_mul,abs_of_pos w.pos]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) w.pos.le).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (w.lift_norm k) (V.le_opNorm _) (norm_nonneg _) (norm_nonneg _)) w.pos.le).trans ?_
  rw [mul_left_comm ‖k‖,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)

namespace Profile
variable (a : Profile W φ L B v z h J) (hg : Matrices v)

include a hg

theorem potential (x : Series v z) (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.bulk d f (cleanScale a.period) true k) rareIteratedLimit
      (𝓝 (charge h k (x.R d f))) := by
  let s := cleanScale a.period
  have ht := (x.raw_strong a.origin a.bounded hg s d f (cleanScale_frozen a.period)).norm.const_mul
    (price q J*‖k.asLp‖)
  rw [norm_zero,mul_zero] at ht
  refine ((a.field k (x.R d f)).comp iterated_second).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  have he : ∀ᶠ p in rareIteratedLimit, J ≤ p.1 :=
    Filter.eventually_curry_iff.mpr ((eventually_ge_atTop J).mono fun _ hj => .of_forall fun _ => hj)
  filter_upwards [he,iterated_second.eventually a.bounded₀,iterated_second.eventually a.bounded]
    with p hj hp hb
  have hl : (v p.2).j-(d+p.1) = 0 := Nat.sub_eq_zero_of_le
    (hb.trans (hj.trans (Nat.le_add_left _ _)))
  let w := windows v z p.2
  let u := ((x.track p.2).u d f:UnitTorusL2)
  let V := ((v p.2).p.pre 0).V (z p.2)
  have hm : (x.track p.2).field d p.1 true f = -V u := by
    change -((v p.2).p.pre ((v p.2).j-(d+p.1))).V (z p.2) u = _
    rw [hl]
  have hw : x.distorted d s true p (x.R d f) = w.view.adjoint (x.R d f) :=
    cleanScale_test _ _ _
  rw [Real.dist_eq,Series.bulk,hm,TestingScale.test,cleanScale_test,hw]
  exact pair_loss w V hp k.asLp (x.R d f) u

theorem moved (b : Sparse W v z) (x : Series v z) (d : ℕ) (f : EuclideanRealL2) :
    x.Moved d f h :=
  ⟨id,strictMono_id,cleanScale a.period,true,⟨x.direct a.origin a.bounded hg b d f h
    (cleanScale a.period) (cleanScale_frozen a.period) (a.potential hg x d f)⟩⟩

end Profile
end Direct
end Critical.Shield.Alarm
