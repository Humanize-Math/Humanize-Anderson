import PaperAlignment.AmplitudeMatrix
import PaperAlignment.PaperParameters
import Critical.PivotCoefficient

/-! Working coordinates including the independent scalar multiplying A.
Both the centered norm and the clock are exact identities. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

variable {d c g q : ℝ}
open Trajectory Trajectory.Body Lifts Shield.Prescribed Shield.Method.Vary
open Trajectory.Chart (entries)

/-- The generator of the line of scalar matrices in the centered chart. -/
def scalarLine : MatrixData := entries (principal 2)

theorem scalar_entries (d : ℝ) : entries (principal d) = (d-1) • scalarLine := by
  funext k
  simp only [scalarLine,entries,principal,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

def state (c q d : ℝ) : Body :=
  (d*c,d*Real.sqrt q,(d-1) • scalarLine)

theorem state_center (i : Cutoff) (c : ℝ) (hd : 0 < d) :
    state c ((coupling i.strength i.ε)^2) d = Shield.Prescribed.center (cutoff i hd) (d*c) (principal d) := by
  have hn : 0 ≤ coupling i.strength i.ε := div_nonneg i.coupling_pos.le (Real.sqrt_nonneg _)
  change state c ((coupling i.strength i.ε)^2) d =
    (d*c,coupling (cutoff i hd).strength (cutoff i hd).ε, entries (principal d))
  rw [state,Real.sqrt_sq hn,scalar_entries,cutoff_coupling]

theorem state_matrix (c q d : ℝ) : G (state c q d) = principal d := by
  let i : Cutoff := ⟨1/2,1,by norm_num,by norm_num,by norm_num⟩
  have h := center_matrix (i:=i) (c:=d*c) (principal_symm d)
  rw [← h]
  ext l k
  change (1:KineticMatrix) l k + ((d-1) • scalarLine) (Trajectory.Body.index l k) =
    (1:KineticMatrix) l k + entries (principal d) (Trajectory.Body.index l k)
  rw [scalar_entries]

theorem centered_norm (c q d : ℝ) : ‖kinetic (state c q d)‖ = |d-1| := by
  apply le_antisymm
  · rw [kinetic_cube_iff,state_matrix,cube_iff]
  · rw [← cube_iff,← state_matrix c q,← kinetic_cube_iff]

theorem scalar_norm (v : ℝ) : ‖v • scalarLine‖ = |v| := by
  have h := centered_norm 0 0 (v+1)
  change ‖(v+1-1) • scalarLine‖ = _ at h
  rwa [add_sub_cancel_right] at h

theorem root_det (d : ℝ) : Real.sqrt (principal d).det = d^2 := by
  rw [principal,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,
    show d^4 = (d^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

theorem scalar_clock (hd : 0 < d) (hq : 0 ≤ q) (c : ℝ) :
    clock (state c q d) = ((2*Real.pi^2)⁻¹*q)⁻¹ := by
  rw [clock_formula,state_matrix,yPaper,dPaper,root_det]
  change ((2*Real.pi^2)⁻¹ / d^2 * (d*Real.sqrt q)^2)⁻¹ = _
  rw [mul_pow,Real.sq_sqrt hq,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]

theorem scalar_leading (d c q : ℝ) :
    Gauge.leading (state c q d) = (2*Real.pi^2)⁻¹ / d^2 := by
  rw [Gauge.leading,state_matrix,root_det,div_eq_mul_inv,mul_inv]

#print axioms scalar_clock
#print axioms centered_norm
end Critical.Amplitude
