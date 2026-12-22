import Critical.AnnulusFrozenCompare

noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance annulusFrozenRayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

theorem low_ray (a b : HeatSymbol) (hd : 0 < δ) (ht : 0 < t)
    (hc : ‖Screen.corr b t - Screen.corr a t‖ ≤ δ/8/t)
    {F : Screen.Form} {S : Set UnitTorus}
    (h : Screen.rayleigh a F t S < 5*δ) :
    Screen.rayleigh b F t S ≤ 5*δ+δ/8 := by
  let V (d : HeatSymbol) : Set ℝ := {y | ∃ u, Screen.Supported u S ∧ 0 < Screen.mass u ∧
    y = t * Screen.level d F t u / Screen.mass u}
  change sInf (V a) < 5*δ at h
  change sInf (V b) ≤ 5*δ+δ/8
  by_contra! h'
  have hn : (V b).Nonempty := by
    by_contra h₀
    rw [Set.not_nonempty_iff_eq_empty.mp h₀,Real.sInf_empty] at h'
    linarith only [hd,h']
  have hb : BddBelow (V b) := by
    by_contra h₀
    rw [Real.sInf_of_not_bddBelow h₀] at h'
    linarith only [hd,h']
  obtain ⟨_,u,hs,hm,rfl⟩ := hn
  refine not_le_of_gt h (le_csInf ⟨_,u,hs,hm,rfl⟩ ?_)
  rintro _ ⟨v,hv,hv',rfl⟩
  have hh := h'.trans_le (csInf_le hb ⟨_,hv,hv',rfl⟩)
  rw [lt_div_iff₀ hv'] at hh
  have hg := mul_le_mul_of_nonneg_left (difference _ _ F hc v) ht.le
  rw [← mul_assoc, mul_div_cancel₀ _ ht.ne'] at hg
  rw [le_div_iff₀ hv']
  linarith only [hh,hg]

end Critical.Shield.Frozen

