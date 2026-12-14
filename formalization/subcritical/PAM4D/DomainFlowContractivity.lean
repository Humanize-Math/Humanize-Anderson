import PAM4D.DomainFlowPrimitive
import PAM4D.PositiveGeneratorEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The time-domain operator is contractive if its common-domain
generator is positive and its large-mass Laplace transforms are the
exact inverses. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Interval InnerProductSpace Topology

noncomputable section

namespace PAM4D

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 650000 in
theorem causalFlow_operatorNorm_le_one {D : Submodule ℂ H} (A : D →ₗ[ℂ] H)
    (hDense : Dense (D : Set H)) (hA : ∀ u : D, 0 ≤ (⟪(u : H), A u⟫_ℂ).re)
    (T : ℝ → H →L[ℂ] H) (a : ℝ) (ha : 0 < a)
    (hTI : ∀ m : ℂ, a ≤ m.re → IntegrableOn (fun s : ℝ => Complex.exp (-m*s) • T s) (Ioi 0))
    (hSm : StronglyMeasurable T) (hTc : ∀ {t : ℝ}, 0 < t → ContinuousAt T t)
    (hLocal : ∀ f : H, ∀ b c : ℝ, IntervalIntegrable (fun s => T s f) volume b c)
    (hInv : ∀ m : ℂ, a ≤ m.re →
      ∃ R : H →ₗ[ℂ] D,
        (∀ f, (R f : H) = operatorLaplace m T f) ∧
        (∀ f, shiftedDomainOperator A m (R f) = f) ∧
        (∀ u, R (shiftedDomainOperator A m u) = u))
    {t : ℝ} (ht : 0 < t) : ‖T t‖ ≤ 1 := by
  have haR : a ≤ (a : ℂ).re := by simp
  obtain ⟨R,hR,hRight,hLeft⟩ := hInv (a : ℂ) haR
  let Rb := operatorLaplace (a : ℂ) T
  have hTD (u : D) (s : ℝ) (hs : 0 < s) :
      ∃ v : D, (v : H) = T s (u : H) ∧ A v = T s (A u) := by
    let f := shiftedDomainOperator A (a : ℂ) u
    let v := R (T s f)
    have hC := causalFlow_commutes_with_shiftedInverse A T a hTI hTc hInv hs
    have huv : Rb f = (u : H) := (hR f).symm.trans (congrArg Subtype.val (hLeft u))
    have he : (v : H) = T s (u : H) := by
      calc
        _ = Rb (T s f) := hR _
        _ = T s (Rb f) := congrArg (fun S : H →L[ℂ] H => S f) hC.symm
        _ = _ := congrArg (T s) huv
    refine ⟨v, he, ?_⟩
    have hr := hRight (T s f)
    change A v + (a : ℂ) • (v : H) = T s (A u + (a : ℂ) • (u : H)) at hr
    rw [he, map_add, map_smul] at hr
    exact add_right_cancel hr
  have hPrim (u : D) (s : ℝ) (hs : 0 < s) :
      T s (u : H) = (u : H) - ∫ r in (0)..s, T r (A u) :=
    causalFlow_domain_primitive A T a ha hTI hTc hLocal
      (fun m hm => by
        obtain ⟨R',hR',_,hL'⟩ := hInv m hm
        exact ⟨R',hR',hL'⟩) u hs
  have hDom (u : D) : ‖T t (u : H)‖ ≤ ‖(u : H)‖ := by
    let v (s : ℝ) := if hs : 0 < s then Classical.choose (hTD u s hs) else u
    let G (s : ℝ) := (u : H) - ∫ r in (0)..s, T r (A u)
    have hV (s : ℝ) (hs : 0 < s) : (v s : H) = T s (u : H) ∧ A (v s) = T s (A u) := by
      simpa only [v, dif_pos hs] using Classical.choose_spec (hTD u s hs)
    have hEq (s : ℝ) (hs : 0 ≤ s) : (v s : H) = G s := by
      by_cases hp : 0 < s
      · exact (hV s hp).1.trans (hPrim u s hp)
      · have : s = 0 := le_antisymm (not_lt.mp hp) hs
        subst s
        simp [v, G]
    have hG : Continuous G := continuous_const.sub (intervalIntegral.continuous_primitive (hLocal (A u)) 0)
    refine ((hV t ht).1 ▸ positiveGenerator_trajectory_norm_le A hA v ht.le
      (hG.continuousOn.congr (fun s hs => hEq s hs.1)) ?_).trans_eq ?_
    · intro s hs
      have hFSm : StronglyMeasurable (fun r => T r (A u)) :=
        (ContinuousLinearMap.apply ℂ H (A u)).continuous.comp_stronglyMeasurable hSm
      have hFC : ContinuousAt (fun r => T r (A u)) s :=
        (ContinuousLinearMap.apply ℂ H (A u)).continuous.continuousAt.comp (hTc hs.1)
      have hd := intervalIntegral.integral_hasDerivAt_right (hLocal (A u) 0 s)
        hFSm.stronglyMeasurableAtFilter hFC
      have hdG : HasDerivAt G (-(T s (A u))) s := by
        simpa only [G, zero_sub] using (hasDerivAt_const s (u : H)).sub hd
      rw [← (hV s hs.1).2] at hdG
      apply hdG.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      exact hEq r (show 0 ≤ r from le_of_lt hr)
    · rw [hEq 0 le_rfl]
      simp [G]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  let C := {f : H | ‖T t f‖ ≤ ‖f‖}
  have hClosed : IsClosed C := isClosed_le (continuous_norm.comp (T t).continuous) continuous_norm
  have hSub : (D : Set H) ⊆ C := fun f hf => hDom ⟨f,hf⟩
  have hAll := closure_minimal hSub hClosed
  rw [hDense.closure_eq] at hAll
  exact hAll (mem_univ f)

end PAM4D
