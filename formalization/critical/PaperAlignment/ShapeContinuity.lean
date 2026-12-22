import Critical.KernelFamily

/-! Continuity jointly in the two finite parameters, including arbitrary
deterministic errors. The cutoff parameter and displacement are combined
before taking neighborhoods. No uniformity of a comparison constant is needed. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

private def coord (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Cutoff × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1.ε, Cutoff.error 0 p.1), displacement φ W p.1 p.2)

private theorem eqfilter (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u m : ℝ) :
    window φ W u (𝓝 m) = comap (coord φ W) (𝓝 ((0,u),m)) := by
  have he (i : Cutoff) : Cutoff.error u i = Cutoff.error 0 i - u := by
    unfold Cutoff.error
    ring
  apply le_antisymm
  · apply tendsto_iff_comap.mp
    have h := (window_spec φ W).mp (tendsto_id (α := Cutoff × ℝ) (x := window φ W u (𝓝 m)))
    obtain ⟨hc,hu⟩ := Cutoff.tendsto_iff.mp h.1
    have ht := hu.add_const u
    simp only [he,sub_add_cancel,zero_add] at ht
    exact (hc.prodMk_nhds ht).prodMk_nhds h.2
  · apply tendsto_id'.mp
    apply (window_spec φ W).mpr
    have h : Tendsto (coord φ W) (comap (coord φ W) (𝓝 ((0,u),m))) (𝓝 ((0,u),m)) :=
      tendsto_comap
    have h1 := (continuous_fst.tendsto _).comp h
    have hu := ((continuous_snd.tendsto _).comp h1).sub_const u
    refine ⟨Cutoff.tendsto_iff.mpr ⟨(continuous_fst.tendsto _).comp h1,?_⟩,
      (continuous_snd.tendsto _).comp h⟩
    simp only [he]
    simpa only [Function.comp_def,coord,sub_self] using hu

theorem joint_weak {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    {f : Cutoff × ℝ → Y} {ν : ℝ → ℝ → Y}
    (h : ∀ u m, Tendsto f (window φ W u (𝓝 m)) (𝓝 (ν u m))) :
    Continuous (fun p : ℝ × ℝ => ν p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine tendsto_def.mpr ?_
  intro s hs
  obtain ⟨t,ht,htc,hts⟩ := exists_mem_nhds_isClosed_subset hs
  have hh := (h p.1 p.2) ht
  rw [eqfilter,mem_map,mem_comap] at hh
  obtain ⟨a,ha,has⟩ := hh
  let L : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((0,q.1),q.2)
  have hc : Continuous L := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  filter_upwards [hc.continuousAt (x := p) (IsOpen.mem_nhds isOpen_interior
    (mem_interior_iff_mem_nhds.mpr ha))] with q hq
  apply hts
  apply htc.mem_of_tendsto (h q.1 q.2)
  change f ⁻¹' t ∈ window φ W q.1 (𝓝 q.2)
  rw [eqfilter,mem_comap]
  exact ⟨a,mem_interior_iff_mem_nhds.mp hq,has⟩

theorem joint_law {ν : ℝ → ℝ → Law} (h : ∀ u, KernelFamily φ W u (ν u)) :
    Continuous (fun p : ℝ × ℝ => ν p.1 p.2) :=
  by
  let e := lawHomeo
  have hc : Continuous (fun p : ℝ × ℝ => e.symm (ν p.1 p.2)) :=
    joint_weak (f := e.symm ∘ actual φ W) (ν := fun u m => e.symm (ν u m))
      (fun u m => (e.symm.continuous.tendsto _).comp ((h u).windowLimit.weak m))
  simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using e.continuous.comp hc

theorem calibration {ν : ℝ → ℝ → Law} (h : ∀ u, KernelFamily φ W u (ν u))
    (C : ℝ) (J : Fourier → ℝ) (hJ : Continuous J)
    {B : ℝ} (hb : ∀ x, ‖J x‖ ≤ B) :
    Continuous (fun t => ∫ x, J x ∂(ν (t-C) 0 : Measure Fourier)) := by
  have hc : Continuous (fun t : ℝ => ν (t-C) 0) :=
    (joint_law h).comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup J hJ B hb)).comp hc

end Critical.Shape
