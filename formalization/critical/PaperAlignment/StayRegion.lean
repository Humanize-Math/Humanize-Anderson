import PaperAlignment.StayOuter

/-! The first assertion of T:stay for real C¹⁶ tests on every sufficiently
late strip. No asymptotic tuning or a priori mass bound is assumed. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1300000
open private rate from Critical.StayOuter

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- The factor-two corridor is wider than the small working range of §12. -/
theorem wide_corridor (i : Cutoff) {x₀ : ℝ} (hx : x₀ ≤ 1/2)
    (hi : |((2 * Real.pi ^ 2)⁻¹ * i.length * (coupling i.strength i.ε)^2)⁻¹ - 1| ≤ x₀) :
    Record.Corridor i.length i := by
  let g := coupling i.strength i.ε
  have he : i.y = ((2 * Real.pi^2)⁻¹*i.length*g^2)⁻¹ * i.length := by
    have hl := i.length_pos
    rw [i.reciprocal, inv_pow, mul_inv, mul_inv, inv_inv, ← inv_pow]
    have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr hl)
    field_simp [hl.ne', hg.ne']
    ring
  have hy : |((2 * Real.pi^2)⁻¹*i.length*g^2)⁻¹ - 1| ≤ 1/2 := hi.trans hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  refine ⟨rfl,?_,?_⟩
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_right h₁ i.length_pos.le]
  · rw [he]
    linarith only [mul_le_mul_of_nonneg_right h₂ i.length_pos.le,i.length_pos]

/-- At every cutoff in the corridor the outer residual tends to zero
uniformly over the two large-mass half-lines. -/
theorem mass_corridor {f : UnitTorusL2} (hf : StayProbe f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, Record.Corridor N i → ∀ c : ℝ,
      δ ≤ 1 - M P (realEntry (inverse φ W i c) f) →
       |c-1| < (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 := by
  obtain ⟨b⟩ := PaperAlignment.StayOuter.probe_three hf
  obtain ⟨K,_,hk⟩ := uniform_cost_three φ W f hf
  filter_upwards [hk, rate f K hδ] with N hcost hr
  intro i hi c hc
  by_contra! hm
  let a := scalar φ W i
  let I := a.contraction (P : Measure Ω)
  have hg := a.positive
  have he := i.positive
  have h : a.Estimates b (P : Measure Ω) (threshold φ) K := hcost i hi 1 a.cube b
  have hout : InitialResidual φ W i c f δ := by
    refine ⟨a.g^(5/4:ℝ),c-1-a.g^2*I,a.g^2/(2*i.ε^2),a.costE (64*K),a.costD (64*K),
      a.trial b I,Real.rpow_pos_of_pos hg _,by positivity,h.gap hm,h.corrector,?_,hr i hi⟩
    simp only [a,scalar_residual]
    exact ⟨(h.residual c).integrable,(h.residual c).bound⟩
  exact not_le.mpr hout.exit.smallLift.small hc

def testVector (F : C(UnitTorus, ℝ)) : UnitTorusL2 :=
  ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure UnitTorus) ℂ
    ⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩

theorem testVector_ae (F : C(UnitTorus, ℝ)) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), testVector F x = (F x : ℂ) :=
  ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) (volume : Measure UnitTorus)
    (⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp F.continuous⟩ : C(UnitTorus, ℂ))

/-- T:nonzero implies the strict outer mass margin. The same constant
works for every test, threshold and parameter in the indicated strips. -/
theorem T_stay_mass :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧ ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ x₀ : ℝ, x₀ ≤ 1/2 →
      |((2 * Real.pi ^ 2)⁻¹*i.length*(coupling i.strength i.ε)^2)⁻¹-1| ≤ x₀ →
      ∀ c : ℝ, δ ≤ 1 - M P (realEntry (inverse φ W i c) (testVector F)) →
         |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 := by
  refine ⟨2*(threshold φ+1),by linarith [threshold_nonneg φ],?_⟩
  intro F hs δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (mass_corridor φ W (StayProbe.of_C16 hs (testVector_ae F)) hδ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn
  intro i hi x₀ hx hxi c hc
  refine (hN i.length (le_trans hn hi.1) i (wide_corridor i hx hxi) c hc).trans_eq ?_
  rw [inv_pow, div_eq_mul_inv]
  ring

end Critical.Trajectory.FirstContact.Outer

