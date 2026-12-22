import Critical.AlarmFluxMixBundle

/-! The marked kernel is already bounded deterministically with
exponential spatial decay. Only the first absolute moment without
spatial weight needs a small factor. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

open Mass.Force

def defectSlot (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ)
    (p l : UnitTorus) (z : Space Ω) : ℝ :=
  (Real.exp x)^4 * raw (Force.eighth x)
    (J (full v) j x z - (meanJ (full v) j x:ℂ) • (1:UnitTorusOperator)) (p,l)

theorem defect_scale (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ)
    (p l : UnitTorus) (z : Space Ω) : defectSlot v j x p l z =
    (Real.exp x)^6 * (raw (Force.eighth x) ∘ patchField v j x) z (p,l) := by
  let T := J (full v) j x z - (meanJ (full v) j x:ℂ) • (1:UnitTorusOperator)
  change (Real.exp x)^4 * raw _ T (p,l) =
    (Real.exp x)^6 * raw _ ((radiusTime x)⁻¹ • T) (p,l)
  rw [raw_smul,ContinuousMap.smul_apply,smul_eq_mul,← mul_assoc]
  congr 1
  unfold radiusTime
  field_simp
  ring

private theorem slot_factor (hH : 0 ≤ H) (hb : 0 < b) {w : ℝ} (hw : 0 < w)
    (p l : UnitTorus) {a : ℝ} (ha : |a| ≤ H*w⁻¹^6*edge b w p l) :
    |w^6*(1+dist p l/w)^16*a|^4 ≤ (H^3*loss (b/2)^4)*|w^6*a| := by
  let f := (1+dist p l/w)^16
  have hf : 0 < f := by unfold f; positivity
  have hh : |w^6*a| ≤ H*edge b w p l := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < w^6)]
    exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ w^6)).trans_eq (by field_simp)
  have he : (edge b w p l)^3 ≤ (edge (b/2) w p l)^4 := by
    unfold edge
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_nonneg hb.le (div_nonneg (dist_nonneg (x := p) (y := l)) hw.le)]
  have he' : f*edge (b/2) w p l ≤ loss (b/2) := by
    have hu := edge_polynomial (half_pos hb) hw p l
    rw [physicalNonlinearWeight,← div_eq_mul_inv] at hu
    exact (le_div_iff₀' hf).mp hu
  have ht : |w^6*a|^3 ≤ H^3*(edge (b/2) w p l)^4 := (pow_le_pow_left₀ (abs_nonneg _) hh 3).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left he (by positivity))
  rw [show w^6*(1+dist p l/w)^16*a = f*(w^6*a) by unfold f; ring,
    abs_mul,abs_of_pos hf,mul_pow,show |w^6*a|^4 = |w^6*a|^3*|w^6*a| from pow_succ _ 3,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
    (abs_nonneg _)
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold edge; positivity) he' 4)
    (by positivity)

theorem mark_slot {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {F : Z → Test} {w : ℝ} (hw : 0 < w) (hH : 0 ≤ H) (hb : 0 < b)
    (hK : H^3*loss (b/2)^4 ≤ K^4) (hm : Measurable (joint F))
    (hf : ∀ z p l, |F z (p,l)| ≤ H*w⁻¹^6*edge b w p l)
    (h : ∀ p l, (∫ z, |w^6*F z (p,l)| ∂ν) ≤ tiny N^32) :
    Fourth ν F w (K*tiny N^8) := by
  intro p l
  let r := H^3*loss (b/2)^4
  have hh : Measurable (fun z => w^6*F z (p,l)) :=
    (hm.comp (measurable_const.prodMk measurable_id)).const_mul _
  have hi : Integrable (fun z => |w^6*F z (p,l)|) ν := by
    refine (integrable_const (w^6 * (H*w⁻¹^6*edge b w p l))).mono'
      hh.abs.aestronglyMeasurable (.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs,abs_abs,abs_mul,abs_of_pos (by positivity : 0 < w^6)]
    exact mul_le_mul_of_nonneg_left (hf z p l) (by positivity)
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (hi.const_mul r)
    (.of_forall fun z => slot_factor hH hb hw p l (hf z p l))).trans ?_
  rw [integral_const_mul,mul_pow,← pow_mul]
  exact mul_le_mul hK (h p l) (integral_nonneg (fun _ => abs_nonneg _)) (by positivity)

theorem mark_input (hH : 0 ≤ H) (hb : 0 < b) (hK : H^3*loss (b/2)^4 ≤ K^4)
    (d : Deck W φ v j x H b (patchField v j x))
    (h : ∀ p l, (∫ z, |defectSlot v j x p l z| ∂μ) ≤ tiny v.p.i.length^32) :
    FourthSlot μ (patchField v j x) x (K*tiny v.p.i.length^8) := by
  refine mark_slot (Real.exp_pos _) hH hb hK d.measurable ?_ ?_
  · obtain ⟨F,_,hF,he⟩ := d.localize
    rw [he]
    exact fun z p l => hF.edges _ p l
  simp_rw [defect_scale] at h
  exact h

end Critical.Shield.Alarm.OffBall.Source.Mark

