import Critical.TangentThirdGlue
import Critical.TangentThirdLimit

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicSeriesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicSeriesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

variable {s : ℝ} {a₁ a₂ : I → ℝ} {F G : Ω → Op} {j k : I}
local notation "τ₃" => Tangent.Cubic.triple

local notation "E₁" => torusOperatorFourierBasis 1

theorem part_bound (u : Finset I) (f : H) :
    ‖Slots.part u f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he : HasSum (fun k : I => ‖(E₁).repr f k‖^2) (‖f‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) ((E₁).repr f)
  have h := diagonal_norm u 0 ((E₁).repr f)
  simp only [sub_zero] at h
  rw [Slots.part,h]
  exact (he.summable.sum_le_tsum u (fun j _ => sq_nonneg _)).trans_eq he.tsum_eq

variable {m : I → ℂ} {K : Op}

structure FreeSymbol (K : Op) (m : I → ℂ) (s : ℝ) : Prop where
  positive : 0 < s
  bounded : ∀ l, ‖m l‖ ≤ s
  op : ‖K‖ ≤ s
  acts : ∀ l, K (e l) = m l • e l

def bridge (F G : Ω → Op) (K : Op) (r v : I) (z : Ω) :=
  ⟪e r,F z (K (G z (e v)))⟫_ℂ

omit [MeasurableSpace Ω] in
theorem FreeSymbol.partial (h : FreeSymbol K m s) (F G : Ω → Op) (r v : I)
    (u : Finset I) (z : Ω) :
    ∑ l ∈ u, m l * (note F r l z * note G l v z) =
      ⟪e r,F z (K (Slots.part u (G z (e v))))⟫_ℂ := by
  simp only [Slots.part,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [note,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    map_smul,h.acts,inner_smul_right]
  ring

omit [MeasurableSpace Ω] in
theorem FreeSymbol.series (h : FreeSymbol K m s) (F G : Ω → Op) (r v : I) (z : Ω) :
    HasSum (fun l => m l * (note F r l z * note G l v z)) (bridge F G K r v z) := by
  unfold HasSum
  simp_rw [h.partial]
  have hc : Continuous (fun f : H => ⟪e r,F z (K f)⟫_ℂ) := by fun_prop
  exact hc.continuousAt.tendsto.comp (Slots.part_limit (G z (e v)))

omit [MeasurableSpace Ω] in
theorem FreeSymbol.dom (h : FreeSymbol K m s) (r v : I) (u : Finset I) (z : Ω)
    (hf : ‖F z‖ ≤ A) (hg : ‖G z‖ ≤ B) :
    ‖∑ l ∈ u, m l * (note F r l z * note G l v z)‖ ≤ s*(A*B) := by
  rw [h.partial]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul,mul_left_comm]
  have ha := (norm_nonneg _).trans hf
  have hs := h.positive
  refine ((F z).le_of_opNorm_le hf _).trans (mul_le_mul_of_nonneg_left
    ((K.le_of_opNorm_le h.op _).trans (mul_le_mul_of_nonneg_left
      ((part_bound _ _).trans ?_) hs.le)) ha)
  exact ((G z).le_of_opNorm_le hg _).trans_eq
    (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])

def FourthOp (P : ProbabilityMeasure Ω) (F : Ω → Op) :=
  ∃ A : Ω → ℝ, Integrable (fun z => A z^4) (P : Measure Ω) ∧ ∀ z, ‖F z‖ ≤ A z

theorem FreeSymbol.contraction (h : FreeSymbol K m s) (hx : Tone W X j A) (hy : Tone W Y k B)
    (hf : Tones W F a₁) (hg : Tones W G a₂) (hr : FourthOp P F) (hv : FourthOp P G) (r v : I) :
    ‖τ₃ μ X Y (bridge F G K r v)‖ ≤
      s*(A*B*(a₁ (-j)*a₂ (-k)+a₁ (-k)*a₂ (-j))) := by
  obtain ⟨_,h₁,hu⟩ := hr
  obtain ⟨_,h₂,hw⟩ := hv
  have ht := contraction_limit hx.linear hy.linear m (note F r) (fun l => note G l v)
    (hf.plain r) (fun l => hg.plain l v) (h.series F G r v) h₁ h₂ h.positive.le
    (fun u z => h.dom r v u z (hu z) (hw z))
  exact le_of_tendsto' ht.norm fun u =>
    sum_contraction hx hy hf hg r v u m h.positive h.bounded

end Critical.Trajectory.FirstContact.Outer.Start
