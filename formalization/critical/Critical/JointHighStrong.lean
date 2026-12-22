import Critical.JointHighTight
import Critical.GapComparison

/-! Compactness criterion on expanding charts. Use a single fixed
relative smoothing time after choosing a smooth approximation to the
limit. The time depends only on the requested precision and the
graph bounds. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Window

set_option maxHeartbeats 150000 in
private theorem close_graph {s t σ C : ℝ} (hσ : 0 < σ)
    (hs : 0 < s) (he : s = σ*t) (u : UnitTorusDomain)
    (hu : t*‖bareDomainOperator 1 u‖ ≤ C) :
    ‖σ • t • freeCorrection 1 s zero_lt_one hs u - (u:UnitTorusL2)‖ ≤ σ*(2*C) := by
  have hw := HalfMask.corr_error hs Screen.iso u
  have hm := norm_smul s (Screen.corr Screen.iso s u - s⁻¹ • (u:UnitTorusL2))
  rw [smul_sub,smul_inv_smul₀ hs.ne',Real.norm_of_nonneg hs.le] at hm
  have hh : ‖s • Screen.corr Screen.iso s u - (u:UnitTorusL2)‖ ≤ σ*(2*C) := by
    refine hm.le.trans ((mul_le_mul_of_nonneg_left hw hs.le).trans ?_)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hu hσ.le]
  rw [Screen.corr_iso hs] at hh
  rw [smul_smul,← he]
  exact hh

theorem strong_of_graph {w : ℕ → Window} {u : ℕ → UnitTorusDomain} {f : EuclideanRealL2}
    (hper : Tendsto (fun n => (w n).L) atTop atTop)
    (hr : ∀ n, unitTorusL2Conjugation (u n) = (u n:UnitTorusL2))
    {C : ℝ} (hb : ∀ n, ‖(u n:UnitTorusL2)‖ ≤ C)
    (hw : ∀ k, Tendsto (fun n => ⟪k,(w n).view (u n)⟫_ℝ) atTop (𝓝 ⟪k,f⟫_ℝ))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, (∫ y in (Metric.closedBall 0 R)ᶜ,
      ((w n).view (u n) y)^2) < ε^2)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (w n).t*‖bareDomainOperator 1 (u n)‖ ≤ A) :
    Tendsto (fun n => (u n:UnitTorusL2) - (w n).view.adjoint f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/6 := by positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f hd
  rw [dist_eq_norm] at hk
  let B := TestingScale.energy k
  have hB : 0 ≤ B := by unfold B TestingScale.energy; positivity
  let σ := (ε/6)/(2*|A|+2*B+1)
  have hp : 0 < σ := by unfold σ; positivity
  have hcut : σ*(2*A) + σ*(2*B) ≤ ε/6 := by
    have hu : σ*(2*|A|+2*B+1) = ε/6 := div_mul_cancel₀ _ (by positivity)
    linarith only [hu,hp,mul_le_mul_of_nonneg_left (le_abs_self A) hp.le]
  let s n := σ*(w n).t
  have hs (n : ℕ) : 0 < s n := mul_pos hp (w n).pos
  have ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_right₀ _ (w n).pos.ne').symm)
  let T n := freeCorrection 1 (s n) zero_lt_one (hs n)
  let F n := (w n).view.adjoint
  let G := rareEuclideanCorrection hp
  have hg (y : EuclideanRealL2) : σ*‖G y‖ ≤ ‖y‖ :=
    (mul_le_mul_of_nonneg_left (G.le_of_opNorm_le (rareEuclideanCorrection_norm_le hp) y)
      hp.le).trans_eq (mul_inv_cancel_left₀ hp.ne' _)
  have hu := free_compact (u := fun n => (u n:UnitTorusL2)) hper hs hp ht hr hb hw hc
  have hh := free_strong hper hs hp ht k
  have hsub := (hu.sub hh).const_smul σ
  rw [sub_zero,smul_zero] at hsub
  let d := Direct.cleanScale hper
  filter_upwards [hA,d.ready k,(Metric.tendsto_nhds.mp hsub _ hd)] with n ha hn he
  obtain ⟨y,hy,_,_,hy'⟩ := hn
  let x := (u n:UnitTorusL2)
  let z := F n k.asLp
  let S (v : UnitTorusL2) := σ • (w n).t • T n v
  have he' : ‖(S x - S z) - σ • F n (G (f-k.asLp))‖ < ε/6 := by
    rw [dist_zero_right] at he
    rw [map_sub,map_sub,smul_sub]
    rw [sub_sub_sub_comm]
    simpa only [smul_sub] using he
  have he'' : ‖S x - S z‖ ≤ ε/6 + ‖f-k.asLp‖ := by
    have hz : ‖σ • F n (G (f-k.asLp))‖ ≤ ‖f-k.asLp‖ := by
      rw [norm_smul,Real.norm_of_nonneg hp.le]
      exact (mul_le_mul_of_nonneg_left ((w n).lift_norm _) hp.le).trans (hg _)
    let t := σ • F n (G (f-k.asLp))
    have hh : ‖S x-S z‖ = ‖S x-S z - t + t‖ := by rw [sub_add_cancel]
    exact hh.le.trans ((norm_add_le _ _).trans (add_le_add he'.le hz))
  have hx : ‖x - S x‖ ≤ σ*(2*A) := by
    rw [norm_sub_rev]
    exact close_graph hp (hs n) rfl _ ha
  have hz : ‖S z - z‖ ≤ σ*(2*B) := by
    change ‖S ((w n).view.adjoint k.asLp) - (w n).view.adjoint k.asLp‖ ≤ _
    rw [← hy]
    exact close_graph hp (hs n) rfl _ hy'
  have hy'' : ‖z-F n f‖ ≤ ‖f-k.asLp‖ := by
    dsimp only [z]
    rw [norm_sub_rev,← map_sub]
    exact (w n).lift_norm _
  rw [dist_zero_right]
  change ‖x-F n f‖ < _
  linarith only [norm_sub_le_norm_sub_add_norm_sub x (S x) (F n f),
    norm_sub_le_norm_sub_add_norm_sub (S x) (S z) (F n f),
    norm_sub_le_norm_sub_add_norm_sub (S z) z (F n f),
    hcut,he'',hx,hz,hy'',hk,hε]

end Window
end Critical.Shield.Alarm
