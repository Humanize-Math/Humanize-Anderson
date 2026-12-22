import Critical.TransitLevelIntegrate
import Critical.TransitResetSample

/-! A scalar bound almost everywhere along a Lipschitz graph controls
every subinterval, including the two endpoints of the graph. -/
noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Set Topology
open scoped NNReal FixedMass Interval
local instance transitJointMeasureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {N C r V : ℝ}

def Along (F : ℝ → ℝ) (V : ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzOnWith K F (Icc 0 1)) ∧
  ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → |deriv F t| ≤ V

theorem Along.slow {F : ℝ → ℝ} (h : Along F V) :
    Trajectory.Slow (fun t => F (1-t)) 0 1 V := by
  obtain ⟨⟨K,hK⟩,hd⟩ := h
  let f := fun t => F (Secant.Mass.clamp 0 1 t)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = F t := by
    rw [show f t = F (Secant.Mass.clamp 0 1 t) from rfl,Secant.Mass.clamp_id ht]
  have hf : LipschitzWith K f := Secant.Mass.clamp_lip zero_le_one hK
  have ha := hf.ae_differentiableAt_real.mono (fun _ h => h.hasDerivAt)
  have hi {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  refine ⟨hK.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hx => hi hx),?_⟩
  intro t ht v hv
  filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu
  have htu : 1-u ≤ 1-t := sub_le_sub_left hu.1.le _
  have hb : ∀ᵐ x : ℝ, x ∈ Ι (1-u) (1-t) → ‖deriv f x‖ ≤ V := by
    have hne : ∀ᵐ x : ℝ, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hd,hne] with x hx hn
    intro hx'
    rw [uIoc_of_le htu] at hx'
    have hm : x ∈ Ioo (0:ℝ) 1 :=
      ⟨(sub_nonneg.mpr hu.2.le).trans_lt hx'.1,
        (hx'.2.trans (sub_le_self _ ht.1)).lt_of_ne hn⟩
    have heq : f =ᶠ[𝓝 x] F := by
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with y hy
      exact he _ (Ioo_subset_Icc_self hy)
    rw [Real.norm_eq_abs,heq.deriv_eq]
    exact hx hm
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae (f:=deriv f) hb
  rw [FixedMass.interval_integral_eq_sub_of_ae_deriv_lipschitz htu hf.continuous
      hf.lipschitzOnWith ha,he _ (hi ⟨ht.1,ht.2.le⟩),he _ (hi ⟨ht.1.trans hu.1.le,hu.2.le⟩),
      sub_sub_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr hu.1.le)] at hh
  rw [dist_comm,dist_eq_norm]
  exact hh.trans (mul_le_mul_of_nonneg_right hv.le (sub_nonneg.mpr hu.1.le))

theorem LawSteps.measured (μ : ℝ → Law) (F : (Fourier → ℝ) → ℝ → ℝ)
    (hN : 1 ≤ N) (hv : 0 ≤ V)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∃ d : Anchor φ W, d.law = μ t ∧ d.sized N C r ∧
      ∀ f, Controlled N f → d.average f = F f t)
    (hl : ∀ f : Fourier → ℝ, Controlled N f → Along (F f) V)
    (hcost : V ≤ C*Real.exp (-5*r*N)) :
    LawSteps φ W (μ 0) (μ 1) N C r 1 := by
  have h := LawSteps.sampled (W:=W) (φ:=φ) (N:=N) (C:=C) (r:=r)
    (fun t => μ (1-t)) (fun f t => F f (1-t)) zero_le_one hN hv
    (fun t ht => hs _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
    (fun f hf => (hl f hf).slow) (by simpa only [sub_zero,mul_one] using hcost)
  simpa only [sub_self,sub_zero] using h

end Critical.RealAxis
