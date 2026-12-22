import PaperAlignment.KineticReserve
import Critical.AlarmRawBranch

/-! The earlier resolvent and its frozen-time reserve with moving principal part. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingMasksRawBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (hF : F.det ≠ 0) (x : Series v z)


section
variable (hr : ∀ n, (v n).p.Origin W φ L B)
    {K : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ K)

include hF hr hj
theorem raw_strong (hg : CubeMatrices F v) (a : TestingScale (windows v z))
    (d : ℕ) (f : EuclideanRealL2) (hs : a.frozen) :
    Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) - x.distorted d a true p (x.R d f))
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨C,hC⟩ := x.bounded_graph hr hj d f
  let y (p : ℕ × ℕ) := a.τ p • Screen.corr (v p.2).p.a (a.τ p) ((x.track p.2).u d f)
  have hh : Tendsto (fun p => y p-((x.track p.2).u d f:UnitTorusL2))
      rareIteratedLimit (𝓝 0) := by
    have ht := a.small.mul_const (2*C)
    rw [zero_mul] at ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) ((iterated_second.eventually hC).mono fun p hp => ?_) ht)
    let u := (x.track p.2).u d f
    let c := Screen.corr (v p.2).p.a (a.τ p)
    have ht' : 0 < (v p.2).time := (windows v z p.2).pos
    have hs' := a.positive p
    have he := mul_le_mul_of_nonneg_left hp (div_nonneg hs'.le ht'.le)
    rw [← mul_assoc,div_mul_cancel₀ _ ht'.ne'] at he
    have hm := norm_smul (a.τ p) (c u - (a.τ p)⁻¹ • (u:UnitTorusL2))
    rw [smul_sub,smul_inv_smul₀ hs'.ne',Real.norm_of_nonneg hs'.le] at hm
    change ‖a.τ p • c u - (u:UnitTorusL2)‖ ≤ a.τ p/(v p.2).time*(2*C)
    rw [hm]
    exact (mul_le_mul_of_nonneg_left (HalfMask.corr_error hs' _ _) hs'.le).trans
      (by linarith only [he])
  have ht := ((reserve hF x hr hg a d f hs).sub hh).sub (a.remove_all (x.R d f))
  rw [sub_zero,sub_zero] at ht
  refine ht.congr' (.of_forall fun p => ?_)
  dsimp only [y]
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right]
  rfl


end

def direct (hF : F.det ≠ 0) (hr : ∀ n, (v n).p.Origin W φ L B)
    {J : ℕ} (hj : ∀ᶠ n in atTop, (v n).j ≤ J) (hg : CubeMatrices F v) (b : Sparse W v z) (d : ℕ) (f h : EuclideanRealL2)
    (a : TestingScale (windows v z)) (hs : a.frozen)
    (hp : ∀ k, Tendsto (x.bulk d f a true k) rareIteratedLimit
      (𝓝 (∫ y, h y*k.value y*(x.R d f) y))) :
    x.Moving d f a true h where
  toMobile := x.rawMobile d a
  strong := raw_strong hF x hr hj hg a d f hs
  potential := hp
  defect := by
    intro k
    refine tendsto_const_nhds.congr' (.of_forall fun p => ?_)
    dsimp only
    simp only [loss,moved,Track.adjusted,if_true,sub_self,inner_zero_left,Complex.zero_re]
  bound := x.finite_cost hr hj b d f a


open Shield.Alarm.Direct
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

variable {K : ℕ} {h : H}
variable (a : Shield.Alarm.Direct.Profile W φ L B v z h K) (hg : CubeMatrices F v)

include hF a hg

theorem potential_raw (x : Series v z) (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.bulk d f (cleanScale a.period) true k) rareIteratedLimit
      (𝓝 (charge h k (x.R d f))) := by
  let s := cleanScale a.period
  have ht := (raw_strong hF x a.origin a.bounded hg s d f (cleanScale_frozen a.period)).norm.const_mul
    (price q K*‖k.asLp‖)
  rw [norm_zero,mul_zero] at ht
  refine ((a.field k (x.R d f)).comp iterated_second).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  have he : ∀ᶠ p in rareIteratedLimit, K ≤ p.1 :=
    Filter.eventually_curry_iff.mpr ((eventually_ge_atTop K).mono fun _ hj => .of_forall fun _ => hj)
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

theorem moved_raw (b : Sparse W v z) (x : Series v z) (d : ℕ) (f : EuclideanRealL2) :
    x.Moved d f h :=
  ⟨id,strictMono_id,cleanScale a.period,true,⟨direct x hF a.origin a.bounded hg b d f h
    (cleanScale a.period) (cleanScale_frozen a.period) (potential_raw hF a hg x d f)⟩⟩


end Critical.Modes.Anisotropic
