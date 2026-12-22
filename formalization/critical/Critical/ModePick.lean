import Critical.PowerLimit
import Critical.TopMode

/-! A measurable choice inside the top eigenspace. Powers of a positive
contraction converge on every vector. Search a fixed countable dense
sequence for the first nonzero projected vector, then normalize it.
No simplicity of the eigenvalues is required. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass MeasureTheory Readout Filter Topology TopologicalSpace
open scoped InnerProductSpace FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 850000

structure Good (T : Operator) : Prop where
  positive : T.IsPositive
  compact : IsCompactOperator T
  ne : T ≠ 0

def scaleOp (T : Operator) : Operator := ((‖T‖:ℂ)⁻¹) • T

variable {T : Operator}
namespace Good
variable (h : Good T)
include h

theorem firm : Firm (scaleOp T) := by
  have hp := norm_pos_iff.mpr h.ne
  constructor
  · intro u v
    have hh := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h.positive.isSelfAdjoint
    rw [scaleOp,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,hh.apply_clm u v]
  · intro u
    rw [scaleOp,ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hp.le,inner_smul_left,map_inv₀,Complex.conj_ofReal,
      ← Complex.ofReal_inv,Complex.re_ofReal_mul,inv_mul_eq_div,inv_mul_eq_div,div_pow,
      div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    exact (mul_le_mul_of_nonneg_right (square_bound h.positive u) hp.le).trans_eq (by ring)

theorem some_projection :
    ∃ j : ℕ, projection (scaleOp T) (denseSeq UnitTorusL2 j) ≠ 0 := by
  obtain ⟨v,hv,he⟩ := top_mode h.positive h.compact h.ne
  have hh : scaleOp T v = v := by
    rw [scaleOp,ContinuousLinearMap.smul_apply,he,inv_smul_smul₀
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h.ne))]
  obtain ⟨j,hj⟩ := (denseRange_denseSeq UnitTorusL2).exists_dist_lt v zero_lt_one
  refine ⟨j,fun hj' => ?_⟩
  have ha := h.firm.approx (denseSeq UnitTorusL2 j) hh
  rw [hj',zero_sub,norm_neg,hv,← dist_eq_norm,dist_comm] at ha
  exact not_lt.mpr ha hj

end Good

open Classical in
def first (T : Operator) :=
  if h : ∃ j : ℕ, projection (scaleOp T) (denseSeq UnitTorusL2 j) ≠ 0 then Nat.find h else 0

def raw (T : Operator) := projection (scaleOp T) (denseSeq UnitTorusL2 (first T))
def pick (T : Operator) : UnitTorusL2 := (‖raw T‖:ℂ)⁻¹ • raw T

theorem Good.raw_ne (h : Good T) : raw T ≠ 0 := by
  classical
  rw [raw,first,dif_pos h.some_projection]
  exact Nat.find_spec h.some_projection

theorem Good.unit (h : Good T) : ‖pick T‖ = 1 := by
  rw [pick,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h.raw_ne)]

theorem Good.eigen (h : Good T) : T (pick T) = (‖T‖:ℂ) • pick T := by
  have he : T (raw T) = (‖T‖:ℂ) • raw T :=
    (inv_smul_eq_iff₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h.ne))).mp
      (h.firm.fixed (denseSeq UnitTorusL2 (first T)))
  rw [pick,map_smul,he,smul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Operator}

set_option synthInstance.maxHeartbeats 120000 in
theorem measurable_scale (ha : Measurable A) : Measurable (fun ω => scaleOp (A ω)) := by
  have hc : Continuous (fun p : ℂ × Operator => p.1 • p.2) :=
    continuous_fst.smul continuous_snd
  exact hc.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp ha.norm).inv.prodMk ha)

theorem measurable_iterate (ha : Measurable A) (v : UnitTorusL2) (n : ℕ) :
    Measurable (fun ω => iterate (A ω) v n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hc : Continuous (fun p : Operator × UnitTorusL2 => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp (ha.prodMk ih)

theorem measurable_projection (ha : Measurable A) (h : ∀ ω, Good (A ω)) (v : UnitTorusL2) :
    Measurable (fun ω => projection (scaleOp (A ω)) v) :=
  measurable_of_tendsto_metrizable (measurable_iterate (measurable_scale ha) v)
    (tendsto_pi_nhds.mpr fun ω => (h ω).firm.limit v)

theorem measurable_pick (ha : Measurable A) (h : ∀ ω, Good (A ω)) :
    Measurable (fun ω => pick (A ω)) := by
  classical
  let f (n : ℕ) (ω : Ω) := projection (scaleOp (A ω)) (denseSeq UnitTorusL2 n)
  have hf (n : ℕ) : Measurable (f n) := measurable_projection ha h _
  have hr : Measurable (fun ω => raw (A ω)) := by
    unfold raw first
    simp_rw [dif_pos (h _).some_projection]
    exact Measurable.find (p := fun j ω => f j ω ≠ 0) hf
      (fun j => (measurableSet_eq_fun (hf j) measurable_const).compl)
      (fun ω => (h ω).some_projection)
  exact (Complex.continuous_ofReal.measurable.comp hr.norm).inv.smul hr

end Critical.Modes
