import Critical.WardDominated

/-! Removing spectral truncation from both microscopic moment
estimates. The tolerance only enters after the full operator has
been paired with the physical test. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return FirstContact PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {C : ℝ} {i : Cutoff} {Z : KineticMatrix}

open FirstContact.Outer
local notation "μ" => (P : Measure Ω)

structure CenterComparison (P : ProbabilityMeasure Ω) (e : Endpoint) (K N δ : ℝ)
    (F A : Ω → ℂ) : Prop where
  integrable : Integrable F (P : Measure Ω)
  moment : Integrable (fun z => ‖centeredRead P F z‖^2) (P : Measure Ω)
  measured : (∫ z, ‖centeredRead P F z‖^2 ∂(P : Measure Ω)) = e.b₀
  backward : |e.microscopicSquare*(∫ z, F z ∂(P : Measure Ω)).re+e.D/8*e.b₀| ≤
    e.q*(K*N^(-δ))/6144
  scalar : |e.microscopicSquare*((∫ z, F z ∂(P : Measure Ω)).re-
    (∫ z, A z ∂(P : Measure Ω)).re)| < e.q*(K*N^(-δ))/6144
  error : (∫ z, ‖centeredRead P F z - centeredRead P A z‖^2 ∂(P : Measure Ω)) <
    e.q*(e.q*N^(-δ)/16384)^2

theorem CenterComparison.finite {F : Ω → ℂ} {h : matrixCube Q (1/8)}
    (hc : CenterComparison P e K N δ F
      (diagValue m W i h e.microscopicSquare x.2.1 e.q x.1 0)) :
    CenterEstimate m W i e Q x K N δ F := by
  refine ⟨hc.integrable,hc.moment,hc.measured,hc.backward,?_⟩
  have hh := raw_dominated m W i h (show 0 < e.microscopicSquare from Real.exp_pos _)
    x.2.1 e.q x.1
  have ht := Complex.continuous_re.continuousAt.tendsto.comp hh.mean
  have hs := ((ht.const_sub (∫ z, F z ∂μ).re).const_mul e.microscopicSquare).abs
  have hu : Integrable (centeredRead P F) μ := hc.integrable.sub (integrable_const _)
  obtain ⟨hi,hv⟩ := hh.distance hu hc.moment
  filter_upwards [hs.eventually (ge_mem_nhds hc.scalar),
    hv.eventually (ge_mem_nhds hc.error)] with s h₁ h₂
  exact ⟨h₁,hi s,h₂⟩

end Critical.Trajectory
