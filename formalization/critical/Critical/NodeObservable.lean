import Critical.NodeMeasure
import Critical.NodeEntry
import Critical.SeedWeight

/-! Measurability and bounds for physical and normalized node
observations, before any choice of mask or probability law. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {Z : Type} [MeasurableSpace Z] {p a : ℕ} {φ : UnitTorusMollifier}
  {ε M D δ n w r R₀ h g : ℝ} {z : UnitTorus} {E : Set UnitTorus}
  {hε : 0 < ε} {G : KineticMatrix}
  (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p) (v ω : Z)
  {c : ℝ} (s : Schedule c) (m j k : ℕ)

variable (b : Sample Z)

theorem measured_obs :
    Measurable (observation s m b.A (j+1) (k+1)) := by
  let e := (s.data m).e
  have he : Continuous (fun x : Operator => (⟪e,x e⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner (continuous_id.clm_apply continuous_const))
  exact he.measurable.comp (measured b s m j (k+1) (Nat.succ_pos k))

theorem measured_res :
    Measurable (resolvent s m j k b) := by
  have he : Continuous (fun x : Operator => reduced (s.d m) x) :=
    continuous_const.smul continuous_id
  exact he.measurable.comp (measured b s m j (k+1) (Nat.succ_pos k))

theorem norm_res :
    ‖resolvent s m j k b ω‖ ≤ ((s.z m)^2)⁻¹ := by
  have hz := s.hz m
  have hd := s.hd m
  have hh : s.scalar m ≤ damping s m (k+1) :=
    le_mul_of_one_le_left (s.scalar_pos m).le (by exact_mod_cast Nat.succ_pos k)
  have he := (actual_inverse b ω s m j (k+1) (Nat.succ_pos k)).2
  rw [resolvent,reduced]
  refine (norm_smul_le (((s.d m)^2:ℝ):ℂ)⁻¹ (nodes (s.data m) (s.scalar m) b.A (j+1) (k+1) ω)).trans ?_
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (he.trans (inv_anti₀ (s.scalar_pos m) hh))
    (by positivity)).trans_eq ?_
  rw [Schedule.scalar]
  field_simp

theorem measured_mass (f : UnitTorusL2) (W : Operator) (r : ℝ)
    (hE : MeasurableSet E) :
    Measurable (fun ω => ExtraLift.localSq E f W (resolvent s m j k b ω) r) := by
  have h := (Trajectory.FirstContact.Cell.mass_continuous hE).measurable
  have hf := (show Continuous (fun x : Operator => x f) from
    continuous_id.clm_apply continuous_const).measurable.comp (measured_res s m j k b)
  exact (h.comp hf).add ((measurable_const.add (h.comp (W.continuous.measurable.comp hf))).const_mul _)

end Critical.Collar.Node
