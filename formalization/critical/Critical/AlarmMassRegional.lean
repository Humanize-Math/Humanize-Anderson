import Critical.AlarmMassPacking
import Critical.AlarmMassCov

/-! Local representations of the constant-mode variance. The resolution
scale enters the total cost only via packing. The local pieces need
not be identically distributed or have mean zero. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {w M E L D κ : ℝ} {p : Cover w} {T : Z → ℝ}

structure Regions (p : Cover w) (μ : Measure Z) (T : Z → ℝ) (M E L D κ : ℝ) where
  lower : 0 < w
  upper : w ≤ 1
  cost : 0 ≤ M
  small : 0 ≤ E
  size : 0 ≤ L
  sep : 0 < D
  decay : 0 < κ
  F : Fin p.n → Z → ℝ
  sum : ∀ z, T z = w^2 * ∑ i, F i z
  meas : ∀ i, Measurable (F i)
  bound : ∀ i z, |F i z| ≤ L
  moment : ∀ i, (∫ z, (F i z)^2 ∂μ) ≤ M
  far : ∀ i j, D*w ≤ dist (p.center i) (p.center j) →
    ∃ U V : Z → ℝ, Measurable U ∧ Measurable V ∧ IndepFun U V μ ∧
      (∀ z, |U z| ≤ L) ∧ (∀ z, |V z| ≤ L) ∧
      (∀ z, |F i z-U z| ≤ E * Real.exp (-κ*(dist (p.center i) (p.center j)/w))) ∧
      (∀ z, |F j z-V z| ≤ E * Real.exp (-κ*(dist (p.center i) (p.center j)/w)))

def regionalCost (M E L D κ : ℝ) :=
  2*M*(2*D+1)^4 + 4*L*E*packing κ

private theorem lp {F : Z → ℝ} (hm : Measurable F) (hb : ∀ z, |F z| ≤ L) :
    MemLp F 2 μ :=
  MemLp.of_bound hm.aestronglyMeasurable L
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)

private theorem centered_cov {F G : Z → ℝ} (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) :
    (∫ z, (F z-(∫ x, F x ∂μ))*(G z-(∫ x, G x ∂μ)) ∂μ) = cov μ F G := by
  let a := ∫ z, F z ∂μ
  let b := ∫ z, G z ∂μ
  have hh (z : Z) : (F z-a)*(G z-b) = F z*G z-F z*b-(a*G z-a*b) := by ring
  have hi : Integrable (fun z => F z*G z) μ := hf.integrable_mul hg
  have hi₁ := (hf.integrable one_le_two).mul_const b
  have hi₂ := (hg.integrable one_le_two).const_mul a
  change (∫ z, (F z-a)*(G z-b) ∂μ) = _
  simp_rw [hh]
  have ha : Integrable (fun z => F z*G z-F z*b) μ := hi.sub hi₁
  have hb : Integrable (fun z => a*G z-a*b) μ := hi₂.sub (integrable_const _)
  rw [integral_sub ha hb,
    integral_sub hi hi₁,integral_sub hi₂ (integrable_const _),integral_const_mul,
    integral_mul_const,integral_const,measureReal_univ_eq_one,one_smul]
  unfold cov a b
  ring

namespace Regions

variable (h : Regions p μ T M E L D κ)

theorem row (i : Fin p.n) :
    (∑ j, cov μ (h.F i) (h.F j)) ≤ regionalCost M E L D κ := by
  have hL := h.size
  have hE := h.small
  have hM := h.cost
  have hi (j) : MemLp (h.F j) 2 μ := lp (h.meas j) (h.bound j)
  refine row_cost p h.lower h.upper h.decay h.sep (by positivity) (by positivity)
    (p.center i) _ (fun j => cov_near (hi i) (hi j) (h.moment i) (h.moment j)) ?_
  intro j hj
  obtain ⟨U,V,hu,hv,hd,h₁,h₂,ha,hb⟩ := h.far i j hj
  exact (cov_far (hi i) (hi j) (lp hu h₁) (lp hv h₂) hd (by positivity) hL
    h₁ (h.bound j) ha hb).trans_eq (by ring)

include h in
theorem square : ∃ c : ℝ, (∫ z, (T z-c)^2 ∂μ) ≤ regionalCost M E L D κ := by
  let A (i) := ∫ z, h.F i z ∂μ
  let G (i) (z : Z) := h.F i z - A i
  have hi (i) : MemLp (h.F i) 2 μ := lp (h.meas i) (h.bound i)
  have hg (i) : MemLp (G i) 2 μ := (hi i).sub (memLp_const (A i))
  have hg' (i j) : Integrable (fun z => G i z*G j z) μ := (hg i).integrable_mul (hg j)
  have hs (i) : Integrable (fun z => ∑ j, G i z*G j z) μ :=
    integrable_finset_sum _ (fun j _ => hg' i j)
  refine ⟨w^2 * ∑ i, A i,?_⟩
  have he (z) :
      (T z-w^2 * ∑ i, A i)^2 = w^4 * ∑ i, ∑ j, G i z*G j z := by
    rw [h.sum,← mul_sub,← Finset.sum_sub_distrib,mul_pow,← pow_mul]
    rw [show 4 = 2*2 by rfl]
    congr 1
    rw [sq,Finset.sum_mul_sum]
  simp_rw [he]
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hs i)]
  have he' (i) : (∫ z, ∑ j, G i z*G j z ∂μ) = ∑ j, cov μ (h.F i) (h.F j) := by
    rw [integral_finset_sum _ (fun j _ => hg' i j)]
    exact Finset.sum_congr rfl fun j _ => centered_cov (hi i) (hi j)
  simp_rw [he']
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => h.row i)) (by positivity : 0 ≤ w^4)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_comm (w^4)]
  have h₀ : 0 ≤ packing κ := tsum_nonneg fun _ => by unfold shell; positivity
  have hL := h.size
  have hE := h.small
  have hM := h.cost
  exact mul_le_of_le_one_left (by unfold regionalCost; positivity) (p.number h.lower h.upper)

end Regions
end Critical.Shield.Alarm.Mass
