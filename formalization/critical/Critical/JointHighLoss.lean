import Critical.JointHighDrift
import Critical.AlarmMaskCompact

/-! Compactness of the regular screened correction and vanishing
of the forcing paired with the displacement of the test. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω) {R : Point.High.Inverse}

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



include a in
theorem compact (hl : Limits v ω R) (f : EuclideanRealL2) :
    Tendsto (fun n => radiusTime (v n).x • Screen.corr (v n).a.a (radiusTime (v n).x)
      ((v n).solution (ω n) f) - ((v n).window (ω n)).view.adjoint
        (rareEuclideanCorrection zero_lt_one (R f))) atTop (𝓝 0) := by
  let w n := (v n).window (ω n)
  let t n := radiusTime (v n).x
  let u n := (v n).solution (ω n) f
  have hs (n) : 0 < t n := Mass.pos _
  have ht : Tendsto (fun n => t n/(w n).t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (div_self (hs n).ne').symm
  have hb (n) : ‖u n‖ ≤ β⁻¹*‖f‖ := (a.valid n).bound (ω n) f
  have hn := Window.free_compact (w := w) (a.testing ω).period hs zero_lt_one ht
    (fun n => (a.valid n).response_real (ω n) f) hb (hl.response a.valid f)
    (fun _ => tight a.valid a.large ω f)
  obtain ⟨G,hG,hg,ha⟩ := matrices a.valid a.large
  let D n := Screen.corr (matrixHeat (G n) (hG n)) (t n) -
    freeCorrection 1 (t n) zero_lt_one (hs n)
  have hm : Tendsto (fun n => t n * ‖D n‖ * (β⁻¹*‖f‖)) atTop (𝓝 0) := by
    simpa only [D,zero_mul] using (scaled_corr hG hg hs hs zero_lt_one ht).mul_const (β⁻¹*‖f‖)
  refine hn.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  change dist (t n • freeCorrection 1 (t n) zero_lt_one (hs n) (u n) - _)
    (t n • Screen.corr (v n).a.a (t n) (u n) - _) ≤ _
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right,← smul_sub,
    ← ContinuousLinearMap.sub_apply,norm_smul,Real.norm_of_nonneg (hs n).le,ha,mul_assoc]
  refine mul_le_mul_of_nonneg_left (((D n).le_opNorm _).trans ?_) (hs n).le
  exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)

theorem loss_zero (hl : Limits v ω R) (hs : a.Vanishes ω)
    (k : RareWeakPDETest) (f : EuclideanRealL2) :
    Tendsto (a.loss ω k f) rareIteratedLimit (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := a.drift_bound ω k
  let w n := (v n).window (ω n)
  let G := rareEuclideanCorrection zero_lt_one (R f)
  let Y (p : ℕ × ℕ) := forcing (v p.2) (ω p.2) f
  have hc := (a.compact ω hl f).comp iterated_second
  have hy : Tendsto (fun p => Y p-(w p.2).view.adjoint (f-G)) rareIteratedLimit (𝓝 0) := by
    have ht := hc.neg
    rw [neg_zero] at ht
    refine ht.congr' (.of_forall fun p => ?_)
    dsimp only [Function.comp_def,Y,G,forcing,w]
    rw [map_sub,sub_sub_sub_cancel_left,Complex.coe_smul,neg_sub]
  exact weak_pair (w := w) hC hb (a.weak_drift ω hs k) hy

end Journey
end PointCut.Look
end Critical.Shield.Method
