import Critical.ClockFrozenDeriv

/-! Uniform domination of the difference quotients suffices to differentiate both moments. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Quadrature Trajectory.Body LinearFlow.Meter
variable {d : Modes.Sample Z} {b v : Trajectory.Body} {M t : ℝ}
local notation "πₖ" => Trajectory.Body.kinetic

variable {F H : ℝ → Z → ℝ} {Y : Z → ℝ}

def BoundedChange (F : ℝ → Z → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in 𝓝 0, Measurable (F u) ∧
    ∀ z, |F u z| ≤ K ∧ |F u z - F 0 z| ≤ K * |u|

theorem local_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : E} (h : HasDerivAt f g 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u : ℝ in 𝓝 0, ‖f u‖ ≤ C ∧ ‖f u - f 0‖ ≤ C*|u| := by
  let C := ‖f 0‖ + ‖g‖ + 1
  have hf : ‖f 0‖ < C := by unfold C; linarith only [norm_nonneg g]
  have hg : ‖g‖ < C := by unfold C; linarith only [norm_nonneg (f 0)]
  have he := (hasDerivAt_iff_tendsto_slope.mp h).norm.eventually (gt_mem_nhds hg)
  refine ⟨C,(norm_nonneg _).trans hf.le,?_⟩
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [h.continuousAt.norm.eventually (gt_mem_nhds hf),he] with u hu hv
  refine ⟨hu.le,?_⟩
  by_cases h₀ : u = 0
  · simp [h₀]
  have hs := hv h₀
  rw [slope_def_module,norm_smul,sub_zero,Real.norm_eq_abs,abs_inv,inv_mul_eq_div,
    div_lt_iff₀ (abs_pos.mpr h₀)] at hs
  exact hs.le

namespace BoundedChange

theorem scalar {f : ℝ → ℝ} {g : ℝ} (h : HasDerivAt f g 0) :
    BoundedChange (fun u (_ : Z) => f u) := by
  obtain ⟨C,hC,hc⟩ := local_change h
  exact ⟨C,hC,hc.mono fun _ hu => ⟨measurable_const,fun _ => hu⟩⟩

theorem sub (hf : BoundedChange F) (hh : BoundedChange H) :
    BoundedChange (fun u z => F u z-H u z) := by
  obtain ⟨C,hC,hc⟩ := hf
  obtain ⟨D,hD,hd⟩ := hh
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd] with u hu hv
  refine ⟨hu.1.sub hv.1,fun z => ⟨(abs_sub _ _).trans
    (add_le_add (hu.2 z).1 (hv.2 z).1),?_⟩⟩
  rw [show F u z-H u z-(F 0 z-H 0 z) = (F u z-F 0 z)-(H u z-H 0 z) by ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hu.2 z).2 (hv.2 z).2)

theorem mul (hf : BoundedChange F) (hh : BoundedChange H) :
    BoundedChange (fun u z => F u z*H u z) := by
  obtain ⟨C,hC,hc⟩ := hf
  obtain ⟨D,hD,hd⟩ := hh
  have he := hc.self_of_nhds
  refine ⟨2*(C*D),by positivity,?_⟩
  filter_upwards [hc,hd] with u hu hv
  refine ⟨hu.1.mul hv.1,fun z => ⟨?_,?_⟩⟩
  · rw [abs_mul]
    exact (mul_le_mul (hu.2 z).1 (hv.2 z).1 (abs_nonneg _) hC).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)
  rw [show F u z*H u z-F 0 z*H 0 z =
      (F u z-F 0 z)*H u z + F 0 z*(H u z-H 0 z) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hu.2 z).2 (hv.2 z).1 (abs_nonneg _) (by positivity))
    (mul_le_mul (he.2 z).1 (hv.2 z).2 (abs_nonneg _) hC)).trans_eq (by ring)

theorem moment (hf : BoundedChange F) (μ : Measure Z) [IsProbabilityMeasure μ] :
    ∀ᶠ u in 𝓝 0, MemLp (F u) 2 μ := by
  obtain ⟨C,_,hc⟩ := hf
  filter_upwards [hc] with u hu
  exact MemLp.of_bound hu.1.aestronglyMeasurable C (.of_forall fun z => (hu.2 z).1)

theorem average (hf : BoundedChange F) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hd : ∀ z, HasDerivAt (fun u => F u z) (Y z) 0) :
    Integrable Y μ ∧ HasDerivAt (fun u => ∫ z, F u z ∂μ) (∫ z, Y z ∂μ) 0 := by
  have hm := hf.moment μ
  have hi := hm.self_of_nhds.integrable (by norm_num)
  obtain ⟨K,_,hk⟩ := hf
  have hk' := hk.filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  let X (u : ℝ) (z : Z) := slope (fun a => F a z) 0 u
  have h₁ : ∀ᶠ u in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (X u) μ := by
    refine hk'.mono fun u hu => ?_
    simp only [X,slope_def_module]
    exact (measurable_const.smul (hu.1.sub hk.self_of_nhds.1)).aestronglyMeasurable
  have h₂ : ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂μ, ‖X u z‖ ≤ K := by
    filter_upwards [hk',self_mem_nhdsWithin] with u hu hn
    have hu' : u ≠ 0 := hn
    filter_upwards with z
    dsimp only [X]
    rw [slope_def_module,norm_smul,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_inv,inv_mul_eq_div,div_le_iff₀ (abs_pos.mpr hu')]
    exact (hu.2 z).2
  have h₃ : ∀ᵐ z ∂μ, Tendsto (fun u => X u z) (𝓝[≠] (0:ℝ)) (𝓝 (Y z)) :=
    .of_forall fun z => hasDerivAt_iff_tendsto_slope.mp (hd z)
  have h₄ : AEStronglyMeasurable Y μ := by
    let R (u : ℝ) := if AEStronglyMeasurable (X u) μ then X u else 0
    refine aestronglyMeasurable_of_tendsto_ae (f:=R) (𝓝[≠] (0:ℝ)) ?_ ?_
    · intro u
      unfold R
      split
      · assumption
      · exact aestronglyMeasurable_zero
    filter_upwards [h₃] with z hz
    exact hz.congr' (h₁.mono fun u hu => by simp [R,hu])
  refine ⟨(integrable_const K).mono' h₄ ?_, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  · exact .of_forall fun z => le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (hd z)).norm
      (by filter_upwards [hk',self_mem_nhdsWithin] with u hu hn
          rw [slope_def_module,norm_smul,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
            abs_inv,inv_mul_eq_div,div_le_iff₀ (abs_pos.mpr (show u ≠ 0 from hn))]
          exact (hu.2 z).2)
  · refine (tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      h₁ h₂ (integrable_const _) h₃).congr' ?_
    filter_upwards [hm.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))] with u hu
    simp only [X,slope_def_module,integral_smul,integral_sub (hu.integrable (by norm_num)) hi]

end BoundedChange
end Critical.TwoLoop.Physical.Frozen
