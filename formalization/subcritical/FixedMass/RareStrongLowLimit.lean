import FixedMass.RareLowLimit

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

theorem rareTorusCutoffGreen_norm_le {L m s : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (hs : 0 < s) : ‖rareTorusCutoffGreen L m s hm hs‖ ≤ s := by
  rw [rareTorusCutoffGreen_eq_profile]
  let A := rareTorusHeatProfile (L := L) rareCutoffGreenContinuous m s hm.le hs.le
  have hA : ‖A‖ ≤ 1 := (rareTorusHeatProfile_norm_le rareCutoffGreenContinuous m s hm.le hs.le).trans
    rareCutoffGreenContinuous_norm_le
  refine ContinuousLinearMap.opNorm_le_bound _ hs.le fun f ↦ ?_
  change ‖(((s:ℂ) • A) : PhysicalTorusOperator L) f‖ ≤ s*‖f‖
  rw [ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left ((A.le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))) hs.le

set_option maxHeartbeats 1300000 in
theorem rare_heatBand_bound_of_strong_screened_limits
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n)
    (hs₀ : ∀ n, 0 < s n) {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (u a r : ℕ → EuclideanRealL2) (f g : EuclideanRealL2) {B d : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeakU : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTightU : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2)
    (hStrongA : Tendsto a atTop (𝓝 g))
    (hR : ∀ ε > 0, ∀ᶠ n in atTop, ‖r n‖ ≤ d + ε)
    (hEq : ∀ᶠ n in atTop,
      @rareCenteredRealize (L n) (hL₀ n) (@rareTorusHeatBand (L n) (m n) α (s n) (hL₀ n) hα.le (hs₀ n).le) (u n) =
        @rareCenteredRealize (L n) (hL₀ n)
          (@rareTorusCutoffGreen (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (a n) + r n) :
    ‖rareEuclideanHeatAtTime (α*t) f-rareEuclideanHeatAtTime ((1+α)*t) f‖ ≤ t*‖g‖ + d := by
  let T (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusHeatBand (L n) (m n) α (s n) (hL₀ n) hα.le (hs₀ n).le) (u n)
  let K (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusCutoffGreen (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n))
  let y := rareEuclideanHeatAtTime (α*t) f-rareEuclideanHeatAtTime ((1+α)*t) f
  obtain ⟨G,_,hG⟩ := exists_rareEuclideanFreeOperators ht
  have hKn (n : ℕ) : ‖K n‖ ≤ s n := by
    letI : Fact (0 < L n) := hL₀ n
    exact (rareCenteredRealize_norm_le _).trans (rareTorusCutoffGreen_norm_le (hm₀ n) (hs₀ n))
  have hKg : Tendsto (fun n ↦ K n g) atTop (𝓝 (G g)) := (hG L m s hL₀ hm₀ hs₀ hL hm hs g).1
  have hGg : ‖G g‖ ≤ t*‖g‖ := le_of_tendsto_of_tendsto hKg.norm (hs.mul_const ‖g‖)
    (.of_forall fun n ↦ ((K n).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hKn n) (norm_nonneg _)))
  have hDiff : Tendsto (fun n ↦ K n (a n - g)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hg := (hStrongA.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ g) atTop (𝓝 g))).norm
    rw [sub_self,norm_zero] at hg
    have hs' := hs.mul hg
    rw [mul_zero] at hs'
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ((K n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hKn n) (norm_nonneg _))) hs'
  have hK : Tendsto (fun n ↦ K n (a n)) atTop (𝓝 (G g)) := by
    have hh := hDiff.add hKg
    rw [zero_add] at hh
    refine hh.congr fun n ↦ ?_
    change K n (a n - g) + K n g = K n (a n)
    rw [← map_add,sub_add_cancel]
  have hT : Tendsto T atTop (𝓝 y) :=
    tendsto_rareCenteredHeatBand_of_tight_weak L m s hL₀ hs₀ ht hα hL hm hs u f hB hU hWeakU hTightU
  have hrLim : Tendsto r atTop (𝓝 (y-G g)) := by
    refine (hT.sub hK).congr' (hEq.mono fun n hn ↦ ?_)
    change T n = K n (a n) + r n at hn
    change T n - K n (a n) = r n
    rw [hn,add_sub_cancel_left]
  have hErr : ‖y-G g‖ ≤ d :=
    le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hrLim.norm (hR ε hε)
  calc
    ‖y‖ = ‖(y-G g)+G g‖ := by rw [sub_add_cancel]
    _ ≤ ‖y-G g‖+‖G g‖ := norm_add_le _ _
    _ ≤ t*‖g‖+d := by linarith only [hErr,hGg]

end FixedMass
