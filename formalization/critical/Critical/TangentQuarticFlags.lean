import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open MeasureTheory ProbabilityTheory Set
variable {Z I : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {E : Set Z} {t x δ : ℝ}

def flag (E : Set Z) : Z → ℝ := E.indicator (fun _ => 1)

theorem flag_measurable (he : MeasurableSet E) : Measurable (flag E) :=
  measurable_const.indicator he

omit [MeasurableSpace Z] in
theorem flag_nn (E : Set Z) (z : Z) : 0 ≤ flag E z :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) z

private theorem lin_exp (hx : 0 ≤ x) (hu : x ≤ 1/2) : Real.exp x ≤ 1+2*x := by
  have hh := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,le_inv_comm₀ (by linarith) (Real.exp_pos _)] at hh
  exact hh.trans ((inv_le_iff_one_le_mul₀ (by linarith : 0 < -x+1)).mpr
    (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu)]))

theorem flag_mgf (he : MeasurableSet E) (hd : μ.real E ≤ δ) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hu : t*x ≤ 1/2) :
    let X := fun z => x * flag E z
    Integrable (fun z => Real.exp (t * X z)) μ ∧ mgf X μ t ≤ Real.exp (2*t*δ*x) := by
  intro X
  have hh : (fun z => Real.exp (t * X z)) =
      (fun z => 1 + E.indicator (fun _ => Real.exp (t*x)-1) z) := by
    funext z
    by_cases hz : z ∈ E <;> simp [X,flag,hz]
  unfold mgf
  rw [hh]
  have hi := (integrable_const (μ:=μ) (Real.exp (t*x)-1)).indicator he
  refine ⟨(integrable_const _).add hi,?_⟩
  rw [integral_add (integrable_const _) hi,integral_indicator he,setIntegral_const,
    integral_const,show μ.real univ = 1 by simp [Measure.real_def],one_smul,smul_eq_mul]
  have hb := mul_le_mul hd (sub_le_iff_le_add.mpr
    (show Real.exp (t*x) ≤ 2*(t*x)+1 by
      rw [add_comm]; exact lin_exp (mul_nonneg ht hx) hu))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht hx))) (measureReal_nonneg.trans hd)
  linarith only [hb,Real.add_one_le_exp (2*t*δ*x)]

theorem flag_tail [Fintype I] (E : I → Set Z)
    (hm : ∀ i, MeasurableSet (E i)) (hp : ∀ i, μ.real (E i) ≤ δ)
    (hi : iIndepFun (fun i => flag (E i)) μ)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) (hu : ∀ i, t*x i ≤ 1/2) (u : ℝ) :
    ∃ B, MeasurableSet B ∧ μ.real B ≤ Real.exp (-t*u) ∧
      ∀ z ∉ B, ∑ i, x i * flag (E i) z ≤ 2*δ*(∑ i, x i)+u := by
  let X (i : I) (z : Z) := x i * flag (E i) z
  have hf i : Measurable (X i) := measurable_const.mul (flag_measurable (hm i))
  have hs : iIndepFun X μ := hi.comp (fun i (z : ℝ) => x i*z)
    (fun _ => measurable_const.mul measurable_id)
  have he (i : I) := flag_mgf (hm i) (hp i) ht (hx i) (hu i)
  let a := 2*δ*(∑ i, x i)+u
  have hs' : Measurable (∑ i, X i) := by
    change Measurable (fun z => (∑ i, X i) z)
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun i _ => hf i
  refine ⟨{z | a ≤ (∑ i, X i) z},measurableSet_le measurable_const hs',?_,?_⟩
  · have hh := hs.integrable_exp_mul_sum hf (s:=Finset.univ) (t:=t) (fun i _ => (he i).1)
    refine (measure_ge_le_exp_mul_mgf a ht hh).trans ?_
    rw [hs.mgf_sum hf]
    refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => mgf_nonneg)
      (fun i _ => (he i).2)) (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_sum,←Finset.mul_sum,←Real.exp_add]
    unfold a
    congr 1
    ring
  · intro z hz
    have hh : (∑ i, X i) z ≤ a := (not_le.mp hz).le
    simpa only [X,a,Finset.sum_apply] using hh

theorem colored_tail [Fintype I] {n : ℕ} (E : I → Set Z)
    (hm : ∀ i, MeasurableSet (E i)) (hp : ∀ i, μ.real (E i) ≤ δ) (c : I → Fin n)
    (hi : ∀ j, iIndepFun (fun i : {i // c i = j} => flag (E i.1)) μ)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) (hu : ∀ i, t*x i ≤ 1/2) (u : ℝ) :
    ∃ B, MeasurableSet B ∧ μ.real B ≤ n*Real.exp (-t*u) ∧
      ∀ z ∉ B, ∑ i, x i * flag (E i) z ≤ 2*δ*(∑ i, x i)+n*u := by
  choose B hB hE h using fun j => flag_tail (fun i : {i // c i = j} => E i.1)
    (fun i => hm i.1) (fun i => hp i.1) (hi j) (fun i => x i.1)
    (fun i => hx i.1) ht (fun i => hu i.1) u
  refine ⟨⋃ j, B j,MeasurableSet.iUnion hB,?_,?_⟩
  · exact (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun j _ => hE j)).trans_eq (by simp))
  intro z hz
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => h j z (fun he => hz (mem_iUnion.mpr ⟨j,he⟩)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Fintype.sum_fiberwise c x,
    Fintype.sum_fiberwise c (fun i => x i * flag (E i) z)] at hh
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

end Critical.Shield.Spatial.Quartic
