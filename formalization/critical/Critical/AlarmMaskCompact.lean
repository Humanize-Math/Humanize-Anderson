import Critical.AlarmMaskReal
import Critical.AlarmKernelStrong

/-! Compactness at positive relative time for the response itself,
including the anisotropic principal part of the recorded operator. -/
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


namespace Window
variable {w : ℕ → Window} {s : ℕ → ℝ} {σ : ℝ} {u : ℕ → UnitTorusL2}

theorem free_compact (hper : Tendsto (fun n => (w n).L) atTop atTop)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ))
    (hr : ∀ n, unitTorusL2Conjugation (u n) = u n)
    {C : ℝ} (hb : ∀ n, ‖u n‖ ≤ C)
    (hw : ∀ k, Tendsto (fun n => ⟪k,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪k,f⟫_ℝ))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, (∫ y in (Metric.closedBall 0 R)ᶜ,
      ((w n).view (u n) y)^2) < ε^2) :
    Tendsto (fun n => (w n).t • freeCorrection 1 (s n) zero_lt_one (hs n) (u n) -
      (w n).view.adjoint (rareEuclideanCorrection hp f)) atTop (𝓝 0) := by
  let L n := (w n).L
  let hL : ∀ n, Fact (0 < L n) := fun n => ⟨(w n).lpos⟩
  have hm (n) : 0 < 1 / L n ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (w n).lpos)
  have hc' (n) : 0 < L n ^ 2 * s n := mul_pos (sq_pos_of_pos (w n).lpos) (hs n)
  have hy : Tendsto (fun n => 1 / L n ^ 2) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp hper).inv_tendsto_atTop
  have hh : Tendsto (fun n => L n ^ 2 * s n) atTop (𝓝 σ) := by
    refine ht.congr' (.of_forall fun n => ?_)
    rw [div_eq_mul_inv,← (w n).inv_sq,inv_inv,mul_comm]
  have hn (n) : ‖(w n).view (u n)‖ ≤ C :=
    (@chart_le (w n).z (L n) (hL n) _).trans (hb n)
  have h := tendsto_rareCenteredCorrection_of_tight_weak L _ _ hL hm hc' hp hper hy hh
    (fun n => (w n).view (u n)) f ((norm_nonneg _).trans (hb 0)) hn hw hc
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [(w n).corr_lift (hs n) (hr n),← map_sub]
  exact (w n).lift_norm _

end Window

namespace Series
variable (x : Series v z) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hg : Matrices v) (a : TestingScale (windows v z))

include hr hg a

theorem compact (d : ℕ) (f : EuclideanRealL2) {s : ℕ → ℝ} {σ : ℝ}
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(v n).time) atTop (𝓝 σ)) :
    Tendsto (fun n => (v n).time • Screen.corr (v n).p.a (s n) ((x.track n).u d f) -
      (windows v z n).view.adjoint (rareEuclideanCorrection hp (x.R d f))) atTop (𝓝 0) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hb (n) : ‖((x.track n).u d f:UnitTorusL2)‖ ≤ (10*q.setup.δ)⁻¹*‖f‖ :=
    ((x.track n).level d).output.le_of_opNorm_le
      (((x.track n).level d).output_bound hd ((x.track n).prior d)) f
  have hn := Window.free_compact a.period hs hp ht (fun n => (x.track n).u_real (hr n) d f)
    hb (fun k => (x.limits d).weak k f) (fun _ => x.tight hr (small_radius a) f d)
  obtain ⟨G,hG,hg,ha⟩ := hg
  let D n := Screen.corr (matrixHeat (G n) (hG n)) (s n) -
    freeCorrection 1 (s n) zero_lt_one (hs n)
  have hm : Tendsto (fun n => (v n).time * ‖D n‖ * ((10*q.setup.δ)⁻¹*‖f‖)) atTop (𝓝 0) := by
    simpa only [D,zero_mul] using (scaled_corr hG hg hs
      (fun n => (windows v z n).pos) hp ht).mul_const ((10*q.setup.δ)⁻¹*‖f‖)
  refine hn.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  have h : (windows v z n).t = (v n).time := rfl
  have hp' : 0 < (v n).time := (windows v z n).pos
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right,h,← smul_sub,
    ← ContinuousLinearMap.sub_apply,norm_smul,Real.norm_of_nonneg hp'.le,ha,mul_assoc]
  refine mul_le_mul_of_nonneg_left (((D n).le_opNorm _).trans ?_) hp'.le
  exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)

end Series
end Critical.Shield.Alarm
