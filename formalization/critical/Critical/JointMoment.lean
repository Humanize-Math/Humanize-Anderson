import Critical.JointYoung

/-! A layerwise second-moment bound on the mask increment and fourth
moments of the two test vectors. A common deterministic majorant for
the sum is unnecessary. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Filter Readout Shield Modes
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
  (Φ : Operator) (a b : Z → C(UnitTorus,ℝ)) (f g : Z → UnitTorusL2) (D H : ℝ)

structure LayerMoment : Prop where
  increment : 0 < D
  response : 0 < H
  first : ∀ᵐ z ∂μ, Integrable (fun x => ‖Φ (f z) x‖^4) (volume : Measure UnitTorus)
  second : ∀ᵐ z ∂μ, Integrable (fun x => ‖Φ (g z) x‖^4) (volume : Measure UnitTorus)
  intMask : Integrable (fun z => maskEnergy (a z) (b z)) μ
  intFirst : Integrable (fun z => fourth (Φ (f z))) μ
  intSecond : Integrable (fun z => fourth (Φ (g z))) μ
  energy : (∫ z, maskEnergy (a z) (b z) ∂μ) ≤ D^2
  high : (∫ z, fourth (Φ (f z)) ∂μ) ≤ H^2
  high' : (∫ z, fourth (Φ (g z)) ∂μ) ≤ H^2

def insertMajorant (M t : ℝ) (z : Z) := |M/t| *
  (H/D * maskEnergy (a z) (b z) + D/H * (fourth (Φ (f z)) + fourth (Φ (g z))))

variable {μ Φ a b f g D H} (h : LayerMoment μ Φ a b f g D H) (M t : ℝ)
include h

theorem LayerMoment.pairing :
    ∀ᵐ z ∂μ, |(⟪f z,(Screen.correction M t Φ (Screen.multiplication (a z)) -
      Screen.correction M t Φ (Screen.multiplication (b z))) (g z)⟫_ℂ).re| ≤
      insertMajorant Φ a b f g D H M t z := by
  filter_upwards [h.first,h.second] with z hf hg
  exact insert_pair_bound M t Φ _ _ _ _ hf hg h.increment h.response

theorem LayerMoment.int : Integrable (insertMajorant Φ a b f g D H M t) μ :=
  ((h.intMask.const_mul _).add ((h.intFirst.add h.intSecond).const_mul _)).const_mul _

theorem LayerMoment.bound :
    (∫ z, insertMajorant Φ a b f g D H M t z ∂μ) ≤ |M/t| * (3*D*H) := by
  have hd := h.increment
  have hh := h.response
  have hi : Integrable (fun z => fourth (Φ (f z)) + fourth (Φ (g z))) μ :=
    h.intFirst.add h.intSecond
  unfold insertMajorant
  rw [integral_const_mul,integral_add (h.intMask.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_add h.intFirst h.intSecond]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_left h.energy (by positivity : 0 ≤ H/D))
    (mul_le_mul_of_nonneg_left (add_le_add h.high h.high') (by positivity : 0 ≤ D/H))).trans_eq
    (by field_simp; ring)

end Critical.Shield.Method
