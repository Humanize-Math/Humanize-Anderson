import FixedMass.RarePhysicalHeatBand
import FixedMass.RareHeatRate

/-! Passing the smoothed low-frequency equation to the limit at a
fixed positive relative radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem rare_heatBand_bound_of_screened_limits
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n)
    (hs₀ : ∀ n, 0 < s n) {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (u a r : ℕ → EuclideanRealL2) (f g : EuclideanRealL2) {B A d : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hU : ∀ n, ‖u n‖ ≤ B) (hA' : ∀ n, ‖a n‖ ≤ A)
    (hWeakU : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hWeakA : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,a n⟫_ℝ) atTop (𝓝 ⟪q,g⟫_ℝ))
    (hTightU : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2)
    (hTightA : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, a n x ^ (2 : ℕ)) < ε ^ 2)
    (hR : ∀ ε > 0, ∀ᶠ n in atTop, ‖r n‖ ≤ d + ε)
    (hEq : ∀ᶠ n in atTop,
      @rareCenteredRealize (L n) (hL₀ n) (@rareTorusHeatBand (L n) (m n) α (s n) (hL₀ n) hα.le (hs₀ n).le) (u n) =
        @rareCenteredRealize (L n) (hL₀ n)
          (@rareTorusCutoffGreen (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (a n) + r n) :
    ‖rareEuclideanHeatAtTime (α*t) f-rareEuclideanHeatAtTime ((1+α)*t) f‖ ≤ t*‖g‖ + d := by
  let T (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusHeatBand (L n) (m n) α (s n) (hL₀ n) hα.le (hs₀ n).le) (u n)
  let K (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusCutoffGreen (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (a n)
  let y := rareEuclideanHeatAtTime (α*t) f-rareEuclideanHeatAtTime ((1+α)*t) f
  obtain ⟨G,_,hG,_,hFree⟩ := exists_rareEuclideanFreeOperators_with_norm_of_tight_weak ht
  have hT : Tendsto T atTop (𝓝 y) :=
    tendsto_rareCenteredHeatBand_of_tight_weak L m s hL₀ hs₀ ht hα hL hm hs
      u f hB hU hWeakU hTightU
  have hK : Tendsto K atTop (𝓝 (G g)) :=
    (hFree L m s hL₀ hm₀ hs₀ hL hm hs a g A hA hA' hWeakA hTightA).1
  have hrLim : Tendsto r atTop (𝓝 (y-G g)) := by
    refine (hT.sub hK).congr' (hEq.mono fun n hn => ?_)
    change T n = K n + r n at hn
    change T n - K n = r n
    rw [hn,add_sub_cancel_left]
  have hErr : ‖y-G g‖ ≤ d := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto hrLim.norm (hR ε hε)
  have hGn : ‖G g‖ ≤ t*‖g‖ :=
    (G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  calc
    ‖y‖ = ‖(y-G g)+G g‖ := by rw [sub_add_cancel]
    _ ≤ ‖y-G g‖+‖G g‖ := norm_add_le _ _
    _ ≤ t*‖g‖+d := by linarith only [hErr,hGn]

end FixedMass
