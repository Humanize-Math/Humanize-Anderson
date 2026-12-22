import Critical.JointReading
import Critical.TensorEndpoints

/-!
# Exact physical normalization at the last layer

The (0,0) entry has neither scalar nor heat damping. Its correction
is the isotropic one even if the insertion mesh was generated using a
different matrix. The division in (calM) is at the physical radius d.
-/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 190000

namespace Readout.Schedule
variable {c : ℝ} (s : Schedule c) (j : ℕ) {Z : Type} [MeasurableSpace Z]

def physicalOrigin (A : Hamiltonian) :=
  A + (freeCorrection 1 ((s.d j)^2) zero_lt_one
    (sq_pos_of_pos (s.hd j))).toLinearMap.comp UnitTorusDomain.subtype

theorem physical_grid (A : Hamiltonian) :
    grid (s.data j) (s.scalar j) A 0 0 = s.physicalOrigin j A :=
  LinearMap.ext (s.grid_origin j _ A)

theorem K_formula : (s.data j).K = 1 - Real.exp (-((s.d j)^2)) := by
  change cutoffGreenSymbol ((s.d j)^2) 1 = _
  simp only [cutoffGreenSymbol,freeHeatSymbol,mul_one,div_one]

omit [MeasurableSpace Z] in
theorem physical_observation (A : Z → Hamiltonian) (z : Z) {R : Operator}
    (h : IsDomainInverse (s.physicalOrigin j (A z)) R) :
    observation s j A 0 0 z = (⟪zeroMode,R zeroMode⟫_ℂ).re := by
  have hi : ∃ T, IsDomainInverse (s.physicalOrigin j (A z)) T := ⟨R,h⟩
  rw [observation,nodes,s.physical_grid,resolved,dif_pos hi,hi.choose_spec.unique h]
  rfl

theorem physical_resolvent (b : Sample Z) {δ : ℝ} (hd : 0 < δ)
    (hh : ∀ z, s.TerminalGap j (b.A z) δ) :
    ∃ R : Z → Operator, Measurable R ∧
      ∀ z, IsDomainInverse (s.physicalOrigin j (b.A z)) (R z) ∧
        ‖R z‖ ≤ (s.d j)^2/(δ/2) := by
  have h (z : Z) : ∃ R, IsDomainInverse (s.physicalOrigin j (b.A z)) R ∧
      ‖R‖ ≤ (s.d j)^2/(δ/2) := by
    apply b.solve z (s.cap j) (div_pos (sq_pos_of_pos (s.hd j)) (half_pos hd))
    intro u
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hd),mul_comm _ (δ/2)]
    exact hh z u
  choose R hR hb using h
  exact ⟨R,b.inverse_measurable (s.cap j) hR,fun z => ⟨hR z,hb z⟩⟩

def physicalMean (μ : Measure Z) (R : Z → Operator) : ℝ :=
  let k := 1 - Real.exp (-((s.d j)^2))
  (k⁻¹)^2 * ((∫ z, (⟪zeroMode,R z zeroMode⟫_ℂ).re ∂μ) - k)

theorem entry_integrable (μ : Measure Z) [IsProbabilityMeasure μ]
    {R : Z → Operator} (hR : Measurable R) {L : ℝ} (hb : ∀ z, ‖R z‖ ≤ L) :
    Integrable (fun z => (⟪zeroMode,R z zeroMode⟫_ℂ).re) μ := by
  have hm : Measurable (fun z => (⟪zeroMode,R z zeroMode⟫_ℂ).re) :=
    Complex.continuous_re.measurable.comp
      ((innerSL ℂ zeroMode).measurable.comp (hR.apply_continuousLinearMap zeroMode))
  refine (integrable_const L).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (entry_le zeroMode_unit (R z)).trans (hb z)

end Readout.Schedule

namespace Shield.Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)
  {c₀ : ℝ} (e : Schedule c₀) (j : ℕ)

theorem rawReading_eq (R : Space Ω → Operator)
    (hr : ∀ ω, IsDomainInverse (e.physicalOrigin j
      ((m.live W φ i r B c d a hn r.k).start.A ω)) (R ω)) :
    m.rawReading W φ i r B c d a hn e j =
      -((e.β*scale j)^(1/4:ℝ))*e.physicalMean j (supply P) R := by
  have h : m.rawMean W φ i r B c d a hn e j =
      ∫ ω, (⟪zeroMode,R ω zeroMode⟫_ℂ).re ∂(supply P) :=
    integral_congr_ae (ae_of_all _ fun ω => e.physical_observation j _ ω (hr ω))
  rw [rawReading,h,e.K_formula]
  rfl

end Shield.Method
end Critical
