import PaperAlignment.KineticReserve
import Critical.AlarmMaskEvidence

/-! The earlier resolvent and its frozen-time reserve with moving principal part. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingMaskStrongBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) {x : Series v z} {f : H} {d : ℕ} {a : TestingScale (windows v z)}
include h



theorem aligned_strong (b : x.Aligned d a)
    (hr : ∀ n, (v n).p.Origin W φ L B) (hg : CubeMatrices F v)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hc : x.Charges d f) :
    Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) - x.distorted d a false p (x.R d f))
      rareIteratedLimit (𝓝 0) := by
  let D := 10*q.setup.δ
  have hm := (((a.small.mul_const ((1+D⁻¹)*‖f‖)).add (hc.vanish b)).add
    (reserve h x hr hg a d f (b.frozen hj)).norm).const_mul D⁻¹
  rw [zero_mul,zero_add,norm_zero,zero_add,mul_zero] at hm
  have ht : Tendsto (fun p => ((x.track p.2).u d f:UnitTorusL2) -
      x.inverseLift d p (x.R d f)) rareIteratedLimit (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun _ => norm_nonneg _) (fun p => ?_) hm)
    rw [b.time p]
    exact (x.track p.2).normalized_loss (hr p.2) d p.1 f _
  have hh := ht.sub (b.approx hr (x.R d f))
  rw [sub_zero] at hh
  exact hh.congr' (.of_forall fun p => sub_sub_sub_cancel_right _ _ _)


omit h in
private theorem weak_pair {w : ℕ → Window} {u y : ℕ × ℕ → UnitTorusL2}
    {K : ℝ} (hK : 0 ≤ K) (hu : ∀ᶠ p in rareIteratedLimit, ‖u p‖ ≤ K)
    (ht : ∀ g : RareWeakPDETest, Tendsto (fun p => ⟪u p,(w p.2).view.adjoint g.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 0)) {f : EuclideanRealL2}
    (hy : Tendsto (fun p => y p-(w p.2).view.adjoint f) rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => ⟪u p,y p⟫_ℝ) rareIteratedLimit (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/3/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f hd
  rw [dist_eq_norm] at hk
  filter_upwards [hu,Metric.tendsto_nhds.mp hy δ hd,
    Metric.tendsto_nhds.mp (ht k) (ε/3) (by positivity)] with p hp h' h''
  rw [dist_zero_right] at h' h'' ⊢
  let V := (w p.2).view.adjoint
  have he : y p = (y p - V f) + V (f-k.asLp) + V k.asLp := by
    rw [map_sub]
    abel
  have h₀ : ‖V (f-k.asLp)‖ < δ := ((w p.2).lift_norm _).trans_lt hk
  rw [he,inner_add_right,inner_add_right]
  refine (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  have ha := (norm_inner_le_norm (𝕜 := ℝ) (u p) (y p - V f)).trans
    (mul_le_mul hp h'.le (norm_nonneg _) hK)
  have hb := (norm_inner_le_norm (𝕜 := ℝ) (u p) (V (f-k.asLp))).trans
    (mul_le_mul hp h₀.le (norm_nonneg _) hK)
  have hc : δ*(K+1) = ε/3 := div_mul_cancel₀ _ (by positivity)
  change ‖⟪u p,V k.asLp⟫_ℝ‖ < ε/3 at h''
  linarith only [ha,hb,h'',hd,hc]

variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
include b hr

theorem loss_zero (hs : x.Vanishes d a)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : CubeMatrices F v)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.loss d f a false k) rareIteratedLimit (𝓝 0) := by
  have ht : ∃ σ : ℝ, 0 < σ ∧ Tendsto
      (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ) := by
    cases d with
    | zero => exact ⟨1,zero_lt_one,x.current⟩
    | succ i => exact ⟨x.scale i,x.positive i,x.ratio hj i⟩
  obtain ⟨σ,hσ,hτ⟩ := ht
  obtain ⟨K,hK,hb⟩ := b.drift_bound hr k
  let G := correction h hσ (x.R d f)
  let Y (p : ℕ × ℕ) := (windows v z p.2).view.adjoint f -
    ((v p.2).time:ℂ) • (x.track p.2).l d f
  have hc := (compact_series h x hr hg a d f (fun n => ((x.track n).level d).stage.pos)
    hσ hτ).comp iterated_second
  have hy : Tendsto (fun p => Y p-(windows v z p.2).view.adjoint (f-G))
      rareIteratedLimit (𝓝 0) := by
    have ht := hc.neg
    rw [neg_zero] at ht
    refine ht.congr' (.of_forall fun p => ?_)
    dsimp only [Function.comp_def,Y,G,Track.l]
    rw [map_sub,sub_sub_sub_cancel_left,Complex.coe_smul,neg_sub]
  exact (weak_pair hK hb (b.weak_drift hr hs k) hy).congr' (.of_forall fun p =>
    real_pair (x.drift d a k p) (Y p))


end Critical.Modes.Anisotropic
