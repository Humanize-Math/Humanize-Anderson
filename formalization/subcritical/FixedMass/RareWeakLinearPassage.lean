import FixedMass.RareProfilePhysicalPassage
import FixedMass.RareTightFreeOperators
import FixedMass.RareHeatContinuity

/-! The three linear terms of the rare tested equation converge under the
same weak compactness and physical tail control. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

def rareCenteredSmoothing (L : ℝ) [Fact (0 < L)] (s : ℝ) (hs : 0 ≤ s) :
    EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  centeredTorusOperator (rareTorusRealHeat (L := L) s hs)

theorem exists_rareWeakLinearPassage
    (L m sB : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n)
    (hsB₀ : ∀ n, 0 < sB n) {b : ℝ} (hb : 0 < b)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hsB : Tendsto sB atTop (𝓝 b))
    (s : ℕ → ℕ → ℝ) (hs₀ : ∀ j n, 0 < s j n) (t : ℕ → ℝ) (ht₀ : ∀ j, 0 < t j)
    (hs : ∀ j, Tendsto (s j) atTop (𝓝 (t j))) (ht : Tendsto t atTop (𝓝 0))
    (u : ℕ → EuclideanRealL2) (f w : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,w⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2)
    (k : RareWeakPDETest) :
    ∃ C : EuclideanRealL2 →L[ℝ] EuclideanRealL2, ‖C‖ ≤ b⁻¹ ∧
      let S (j n : ℕ) := @rareCenteredSmoothing (L n) (hL₀ n) (s j n) (hs₀ j n).le
      let c (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
        (@rareTorusCorrection (L n) (m n) (sB n) (hL₀ n) (hm₀ n) (hsB₀ n)) (u n)
      let fL (n : ℕ) := @centeredTorusL2Embedding (L n) (hL₀ n)
        (@rareCenteredTorusRestriction (L n) (hL₀ n) f)
      Tendsto c atTop (𝓝 (C w)) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.asLp,c p.2⟫_ℝ)
        rareIteratedLimit (𝓝 ⟪k.asLp,C w⟫_ℝ) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.asLp,fL p.2⟫_ℝ)
        rareIteratedLimit (𝓝 ⟪k.asLp,f⟫_ℝ) ∧
      Tendsto (fun p : ℕ × ℕ => ⟪S p.1 p.2 k.negativeLaplacianAsLp,u p.2⟫_ℝ +
        m p.2*⟪S p.1 p.2 k.asLp,u p.2⟫_ℝ) rareIteratedLimit
        (𝓝 ⟪k.negativeLaplacianAsLp,w⟫_ℝ) := by
  obtain ⟨_,C,_,hC,hC'⟩ := exists_rareEuclideanFreeOperators_with_norm_of_tight_weak hb
  let S (j n : ℕ) := @rareCenteredSmoothing (L n) (hL₀ n) (s j n) (hs₀ j n).le
  let c (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusCorrection (L n) (m n) (sB n) (hL₀ n) (hm₀ n) (hsB₀ n)) (u n)
  let fL (n : ℕ) := @centeredTorusL2Embedding (L n) (hL₀ n)
    (@rareCenteredTorusRestriction (L n) (hL₀ n) f)
  let H (j : ℕ) := rareEuclideanHeatAtTime (t j)
  have hLimC : Tendsto c atTop (𝓝 (C w)) :=
    (hC' L m sB hL₀ hm₀ hsB₀ hL hm hsB u w B hB hu hWeak hTight).2
  have hLimF : Tendsto fL atTop (𝓝 f) := tendsto_centeredTorusL2Embedding_restriction L hL₀ hL f
  have hS (j : ℕ) (g : EuclideanRealL2) :
      Tendsto (fun n => S j n g) atTop (𝓝 (H j g)) := by
    change Tendsto _ atTop (𝓝 (rareEuclideanHeatAtTime (t j) g))
    rw [rareEuclideanHeatAtTime,dif_pos (ht₀ j)]
    exact tendsto_rareCenteredHeat_strong L (s j) hL₀ (hs₀ j) (ht₀ j) hL (hs j) g
  have hH (g : EuclideanRealL2) : Tendsto (fun j => H j g) atTop (𝓝 g) :=
    (tendsto_rareEuclideanHeatAtTime_zero g).comp ht
  let A (j n : ℕ) := ⟪S j n k.asLp,c n⟫_ℝ
  let F (j n : ℕ) := ⟪S j n k.asLp,fL n⟫_ℝ
  let D (j n : ℕ) := ⟪S j n k.negativeLaplacianAsLp,u n⟫_ℝ + m n*⟪S j n k.asLp,u n⟫_ℝ
  refine ⟨C,hC,hLimC,?_,?_,?_⟩
  · refine tendsto_rareIterated_of_two_limits (a := A) (b := fun j => ⟪H j k.asLp,C w⟫_ℝ) ?_ ?_
    · intro j
      exact (hS j k.asLp).inner hLimC
    · exact (hH k.asLp).inner tendsto_const_nhds
  · refine tendsto_rareIterated_of_two_limits (a := F) (b := fun j => ⟪H j k.asLp,f⟫_ℝ) ?_ ?_
    · intro j
      exact (hS j k.asLp).inner hLimF
    · exact (hH k.asLp).inner tendsto_const_nhds
  · refine tendsto_rareIterated_of_two_limits (a := D) (b := fun j => ⟪H j k.negativeLaplacianAsLp,w⟫_ℝ)
      ?_ ?_
    · intro j
      have hA := tendsto_inner_of_strong_left_weak_right (𝕜 := ℝ) hB (.of_forall hu)
        (hS j k.negativeLaplacianAsLp) hWeak
      have hD := tendsto_inner_of_strong_left_weak_right (𝕜 := ℝ) hB (.of_forall hu)
        (hS j k.asLp) hWeak
      simpa only [zero_mul,add_zero] using hA.add (hm.mul hD)
    · exact (hH k.negativeLaplacianAsLp).inner tendsto_const_nhds

end FixedMass
