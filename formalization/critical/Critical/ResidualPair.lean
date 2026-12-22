import Critical.ResidualDefect

/-! Polarized identity for the full remainder. Each defect is
normalized by one power of heat time on its own side. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsPairTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Readout

theorem polarized (g c : ℝ) (z : Ω) (f v : UnitTorusL2) :
    let K := y.a.shortGreen y.s
    let Y := freeNoise φ W i g z
    let H₀ := y.bare z - Y + massDrift c
    let u := trial K Y f
    let d := defect K (y.bare z) Y f
    ⟪f,remainder φ W i y g c z v⟫_ℂ =
      ⟪u,H₀ (trial K Y v)⟫_ℂ - ⟪K (Y f),massDrift c (K (Y v))⟫_ℂ + ⟪d,y.G z (defect K (y.bare z) Y v)⟫_ℂ := by
  intro K Y H₀ u d
  have hY (a b : UnitTorusL2) : ⟪a,Y b⟫_ℂ = ⟪Y a,b⟫_ℂ := by
    unfold Y freeNoise
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε z x))]
  have hU (a b : UnitTorusL2) : ⟪a,y.bare z b⟫_ℂ = ⟪y.bare z a,b⟫_ℂ := by
    rw [Contact.bare,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,
      inner_neg_right,inner_neg_left,y.b.symm]
  obtain ⟨hl,hr⟩ := frozen_steps y z
  have he : y.bare z+y.bare z*y.G z*y.bare z = y.field z := by
    rw [Contact.bare,neg_mul,neg_mul,mul_neg,neg_neg,Contact.field]
  have hh := trial_pair hl hr (fun a b => (y.a.sym_short _ _ _).symm) hY hU (massDrift c) f v
  rw [he,y.return_error] at hh
  exact hh

def value (γ c : ℝ) (f g : H) (z : Ω) : ℂ :=
  ⟪f,remainder φ W i y γ c z g⟫_ℂ

private theorem inner_meas {a b : Ω → H} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => ⟪a z,b z⟫_ℂ) := by
  have hc : Continuous (fun p : H × H => ⟪p.1,p.2⟫_ℂ) := continuous_fst.inner continuous_snd
  exact hc.measurable.comp (ha.prodMk hb)

theorem value_meas (γ c : ℝ) (f g : H) : Measurable (value φ W i y γ c f g) := by
  let Y := freeNoise φ W i γ
  let K := y.a.shortGreen y.s
  let d (u : H) z := defect K (y.bare z) (Y z) u
  let T z := y.bare z - Y z + massDrift c
  have hd (u) : Measurable (d u) :=
    (measurable_operator_apply_random y.bare (fun v => (y.b.meas v).neg)
      (lifted_meas φ W i y γ u)).sub (free_meas φ W i γ u)
  have ht (u) : Measurable (fun z => T z u) :=
    ((y.b.meas u).neg.sub (free_meas φ W i γ u)).add (measurable_const (a := massDrift c u))
  have hg := measurable_operator_apply_random y.G
    (fun u => y.measurable.apply_continuousLinearMap u) (hd g)
  have h₁ := inner_meas (lifted_meas φ W i y γ f)
    (measurable_operator_apply_random T ht (lifted_meas φ W i y γ g))
  have h₂ := inner_meas (wave_meas φ W i y γ f)
    ((massDrift c).continuous.measurable.comp (wave_meas φ W i y γ g))
  unfold value
  simp_rw [polarized φ W i y γ c _ f g]
  exact (h₁.sub h₂).add (inner_meas (hd f) hg)

private theorem pair_norm {u v w : ℂ} {a b d t : ℝ} (ht : 0 ≤ t)
    (hu : t*‖u‖ ≤ a) (hv : t*‖v‖ ≤ b) (hw : t*‖w‖ ≤ d) :
    t*‖u-v+w‖ ≤ a+b+d := by
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) ht).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add hu hv) hw

theorem value_bound {J : ℝ} (hm : y.S*|c-1| ≤ J*A) (f g : H) (z : Ω) :
    y.S*‖value φ W i y γ c f g z‖ ≤
      ‖lifted φ W i y γ f z‖*‖changed φ W i y γ c g z‖ +
      J*A*(‖wave φ W i y γ f z‖*‖wave φ W i y γ g z‖) +
      δ⁻¹*(‖gap φ W i y γ f z‖*‖gap φ W i y γ g z‖) := by
  let Y := freeNoise φ W i γ z
  let K := y.a.shortGreen y.s
  let T := y.bare z - Y + massDrift c
  let d := defect K (y.bare z) Y
  have hn := y.positive.le
  rw [value,polarized φ W i y γ c z f g]
  refine pair_norm hn ?_ ?_ ?_
  · rw [changed,norm_smul,Complex.norm_real,Real.norm_of_nonneg hn,mul_left_comm _ y.S]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hn
  · have hb := mul_le_mul_of_nonneg_left
      (norm_inner_le_norm (𝕜 := ℂ) (K (Y f)) (massDrift c (K (Y g)))) hn
    rw [massDrift,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      norm_smul,Complex.norm_real,Real.norm_eq_abs] at hb
    refine hb.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm
      (mul_nonneg (norm_nonneg (K (Y f))) (norm_nonneg (K (Y g))))))
    unfold K Y wave
    ring
  · have hg : ‖y.G z‖ ≤ y.S*δ⁻¹ := by rw [← div_eq_mul_inv];exact (y.solve z).choose_spec.2
    have hh := (norm_inner_le_norm (𝕜 := ℂ) (d f) (y.G z (d g))).trans
      (mul_le_mul_of_nonneg_left ((y.G z).le_of_opNorm_le hg _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hh hn).trans_eq ?_
    simp only [gap,norm_smul,Complex.norm_real,Real.norm_of_nonneg hn]
    change y.S*(‖d f‖*(y.S*δ⁻¹*‖d g‖)) = δ⁻¹*(y.S*‖d f‖*(y.S*‖d g‖))
    ring

end Residual

end Critical.Trajectory.FirstContact.Outer
