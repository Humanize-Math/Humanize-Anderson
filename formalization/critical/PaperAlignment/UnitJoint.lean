import PaperAlignment.UnitConjugate
import PaperAlignment.UnitScalar

noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {b c : Sample Ω} {ω : Ω}
  {P E W : UnitTorusOperator} {σ a t C K g x r v : ℝ}
  {M H : Hamiltonian} {χ : Cut}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (U : UnitTorusL2 ≃ₗᵢ[ℂ] F)

def measuredSize (E W : UnitTorusOperator) (t : ℝ) (u f : F) :=
  Real.sqrt (‖conjugate U E u‖^2 + t^2*(‖conjugate U E f‖^2 +
      ‖conjugate U E (conjugate U W u)‖^2))

theorem collar_in_units (b c : Sample Ω) (ω : Ω) (hr : 0 < r) (htr : t ≤ r)
    (hs : 0 < σ) (hW : Dissipative W σ) (hw : RealShift W)
    (ht : 0 < t) (hg : 0 < g) (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : ‖P‖ ≤ 1) (hm : ‖W‖ ≤ 3)
    (ha : 0 ≤ a) (hu : t*a ≤ 1)
    (hM : ∀ u, M (unitTorusDomainConjugation u) = unitTorusL2Conjugation (M u))
    (hE : ∀ u, E (unitTorusL2Conjugation u) = unitTorusL2Conjugation (E u))
    (s : Zone M P t C)
    (d : Zone (pencil b ω P (g/t) 0 x) P t C)
    (d' : Zone (pencil c ω P (g/t) 0 x) P t C)
    (h : Frame d s H χ a K E) (h' : Frame d' s H χ a K E)
    {f k : UnitTorusL2} (hreal : unitTorusL2Conjugation k = k)
    (u z : UnitTorusDomain) (hf : add ((r:ℂ) • M) W u = f) (hz : add ((r:ℂ) • M) W z = k) :
    ‖⟪U k,(conjugate U (scaled c ω P g t r W x) - conjugate U (scaled b ω P g t r W x)) (U f)⟫_ℂ‖ ≤
      (120*(C+2)^2 * Frame.cost C K ^ 2) * (t/r)⁻¹ *
        measuredSize U E W (t/r) (U u) (U f) * measuredSize U E W (t/r) (U z) (U k) *
        ((1+‖conjugate U W‖/σ) ^ 3 + ‖conjugate U (localQ c ω P g t r W x)‖ + ‖conjugate U (localQ b ω P g t r W x)‖) := by
  rw [conjugate_pair,measuredSize,measuredSize,conjugate_amplitude,conjugate_amplitude,
    conjugate_norm,conjugate_norm,conjugate_norm]
  exact paired b c ω hr htr hs hW hw ht hg hc hk hp hm ha hu hM hE s d d' h h' hreal u z hf hz

#print axioms collar_in_units
end Critical.Collar.Units
