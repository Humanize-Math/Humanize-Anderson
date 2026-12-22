import Critical.ShortLocalPiece

/-! Explicit bounds for all rescaled free factors and the two
physical inverses with one common weight at the larger radius. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}

variable {v C s : ℝ} (z : Record.Box)

theorem Range.piece_pair (h : Range l v C δ B) (hv : 0 < v)
    (hs : w^2 ≤ time s) (hu : time s ≤ v^2) :
    Pair l (piece z hs) (6*C^2) := by
  have ht := time_pos s
  have hc := h.nn
  have h₁ := h.correction z hv (half_pos ht) ((half_le_self ht.le).trans hu)
  have h₂ := h.correction z hv ht hu
  have h₃ := h.heating z hv (by linarith only [hs,ht] : 0 < time s/2-w^2/4)
    (by linarith only [hu,sq_nonneg w,ht])
  rw [piece_eq z hs]
  apply ((h₃.mul (h₁.sub h₂)).scale (sq_nonneg w)).mono
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
  field_simp
  ring

theorem Range.free_pair (h : Range l v C δ B) (hw : 0 < w) (hm : 1 ≤ M)
    (hu : M*w ≤ v) : Pair l (K' w M z) (2*M^2) := by
  have ht : 0 < M*w := mul_pos (zero_lt_one.trans_le hm) hw
  have he := h.free z ht hu
  rw [Mass.green,Real.sqrt_sq ht.le] at he
  exact (he.scale (by positivity : 0 ≤ (w^2)⁻¹)).mono (le_of_eq (by field_simp; ring))

theorem Range.potential {Ω : Type} [MeasurableSpace Ω] (h : Range l v C δ B)
    (hw : 0 < w) (hm : 1 ≤ M) (hu : M*w ≤ v)
    (y : Contact Ω δ) (ω : Ω) (hy : y.a = a z) (ht : y.S = (M*w)^2)
    (hv : Prepared (y.b.V ω) (M*w) B) :
    Pair l (ShortLift.R w (y.G ω)) (2/δ*M^2) := by
  have he := h.real z (mul_pos (zero_lt_one.trans_le hm) hw) hu y ω hy ht hv
  have hd := y.pos
  exact (he.scale (by positivity : 0 ≤ (w^2)⁻¹)).mono (le_of_eq (by field_simp; ring))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {D ξ a₁ : ℝ} {b : Record.Band φ W N D ξ a₁}

local notation "M₀" => N^(1/50:ℝ)
local notation "Q₀" => quarter w z

theorem Range.factors (h : Range l (M₀*w) C δ B) (hw : 0 < w)
    (b : Record.Band φ W N D ξ a₁) :
    Pair l (Q₀) (2*C) ∧ Pair l (HeatVectors.K w z) 2 ∧
    Pair l (K' w M₀ z) (2*M₀^2) ∧ Pair l (removal b hw z) (12*C^2) := by
  have hm := radius_one b
  have hv := mul_pos (zero_lt_one.trans_le hm) hw
  have hu : w ≤ M₀*w := le_mul_of_one_le_left hw.le hm
  have h' := h.free_pair z hw (le_refl 1) (by rwa [one_mul])
  simp only [K',one_mul,one_pow,mul_one] at h'
  refine ⟨h.quarter_pair z hw hu,h',h.free_pair z hw hm le_rfl,?_⟩
  have ht : time (-Real.log w) ≤ (M₀*w)^2 :=
    (time_eq hw).le.trans (pow_le_pow_left₀ hw.le hu 2)
  have hs : w^2 ≤ time (-Real.log (M₀*w)) := (time_eq hw).symm.le.trans (ht.trans_eq (time_eq hv).symm)
  exact ((h.piece_pair z hv (time_eq hw).symm.le ht).sub
    (h.piece_pair z hv hs (time_eq hv).le)).mono (le_of_eq (by ring))

end Critical.ShortTest.ShortAt.Locality
