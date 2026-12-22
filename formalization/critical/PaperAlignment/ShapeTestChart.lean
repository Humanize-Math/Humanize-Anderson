import PaperAlignment.ShapeTestBound
import PaperAlignment.BoundedLocal

/-! A diagonal limit of the actual centered data is a representation,
even if the uncentered reference coordinates required further extraction. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {U : Type*} [MeasurableSpace U] {Q : ProbabilityMeasure U} {u : ℝ}
  {K : Type*} [TopologicalSpace K] [CompactSpace K] [FirstCountableTopology K]
  {S : Scheme Cutoff K (Paper.BL.Laws Fourier)}

def centeredData (S : Scheme Cutoff K (Paper.BL.Laws Fourier))
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (m : ℝ)
    (i : Cutoff) :=
  S.data i ((atMass φ W i m - S.base i)/S.width i)

theorem extracted_data (h : LocalEstimates φ W Paper.BL.homeo S u Q)
    {ν : ℝ → Law} (hw : WindowLimit φ W u ν) (m : ℝ)
    (i : ℕ → Cutoff) (hi : Tendsto i atTop (Cutoff.approach u))
    {p : ℕ → K} (hp : Tendsto (centeredData S φ W m ∘ i) atTop (𝓝 p)) :
    S.Represents p (Paper.BL.homeo.symm (ν m)) := by
  letI := levyProkhorov_complete Fourier
  let e := Paper.BL.homeo (Z:=Fourier)
  have he := physical_estimates φ W e S h
  have ha := he.finite.approximation
  have hd := PhysicalEstimates.detection φ W e S he
  have hi' : Tendsto i atTop S.cutoff := by rw [h.cutoff]; exact hi
  obtain ⟨σ,r,ρ,hσ,hf⟩ := S.subfamily ha (S.rigidity ha he.finite.comparison) hi'
  let j := i ∘ σ
  let a := fun n => (atMass φ W (j n) m - S.base (j n))/S.width (j n)
  have hx : Tendsto a atTop (𝓝 (m + center ((score ∘ e) ∘ ρ))) := by
    refine (tendsto_const_nhds.add (S.offset_limit _ hd hf).2).congr ?_
    intro n
    change m + S.offset (score ∘ e) (j n) = _
    have hl := location_exact φ W e S he (j n) (atMass φ W (j n) m)
    rw [offset] at hl
    unfold Scheme.location at hl
    unfold a Scheme.offset
    nth_rw 1 [← hl]
    rw [← add_div,sub_add_sub_cancel]
  obtain ⟨μ,hμ,hlim⟩ := S.law_limit ha hf.terminal hx (hp.comp hσ.tendsto_atTop)
  have ht : Tendsto (fun n => (j n,atMass φ W (j n) m)) atTop (window φ W u (𝓝 m)) := by
    refine (window_spec φ W).mpr ⟨hi.comp hσ.tendsto_atTop,?_⟩
    simp only [offset]
    exact tendsto_const_nhds
  have ha' (n) : e (S.displaced (j n) (a n)) = physicalLaw φ W (j n) (atMass φ W (j n) m) := by
    rw [Scheme.displaced,h.law]
    dsimp only [a]
    congr 1
    have hl := (S.width_pos (j n)).ne'
    field_simp
  have hlim' := (e.continuous.tendsto _).comp hlim
  change Tendsto (fun n => e (S.displaced (j n) (a n))) atTop (𝓝 (e μ)) at hlim'
  simp only [ha'] at hlim'
  have eq : ν m = e μ := tendsto_nhds_unique ((hw.weak m).comp ht) hlim'
  change S.Represents p (e.symm (ν m))
  rwa [eq,Homeomorph.symm_apply_apply]

end Critical.Shape
end
