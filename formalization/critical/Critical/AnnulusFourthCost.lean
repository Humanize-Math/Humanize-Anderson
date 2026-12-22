import Critical.AnnulusFourth

/-! A quantitative fourth moment for any finite list of truncated readings. -/
noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace
local instance annularFourthCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1

namespace Motion
variable {Γ I : Type} [MeasurableSpace Γ] (b : Motion Ω Γ I H)
  {ρ : Measure Γ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

local notation "ν₀" => μ.prod ρ
open Cylindrical


variable {A : ℝ} {S : Finset (I × I)}

omit [MeasurableSpace Ω] [MeasurableSpace Γ] in
theorem term_fourth (ha : 2 ≤ A) (p : I × I) (t : Γ) (z : Ω)
    (hu : ‖b.h t p.2‖ = 1) (hw : |b.weight t p.1 p.2/b.denom t p.1| ≤ Real.exp (4*A))
    (hy : |b.localY t p.1 z| ≤ Real.exp (10*A) + Real.exp (10*A))
    (hq : ‖b.primitive t p.1 z‖ ≤ Turn.stop * (Real.exp (10*A) + Real.exp (10*A))) :
    ‖b.term t p z‖^4 ≤ Real.exp (64*A) * unitCost (b.noise t p.2 z) := by
  have hc : 4 ≤ Real.exp (2*A) := by linarith only [ha,Real.add_one_le_exp (2*A)]
  have he : 4*Real.exp (10*A) ≤ Real.exp (12*A) := by
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have ht : Turn.stop ≤ 2 := by unfold Turn.stop;linarith only [Real.pi_le_four]
  have h₁ : |b.localY t p.1 z| ≤ Real.exp (12*A) :=
    hy.trans (by linarith only [he, Real.exp_pos (10*A)])
  have h₂ : ‖b.primitive t p.1 z‖ ≤ Real.exp (12*A) :=
    hq.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans
      (by linarith only [he]))
  have h : ‖b.term t p z‖ ≤ Real.exp (16*A) * (1 + |b.noise t p.2 z|) := by
    rw [term,norm_smul,Real.norm_eq_abs,neg_div,abs_neg]
    refine (mul_le_mul hw (norm_sub_le _ _) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [norm_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))) (Real.exp_pos _).le).trans_eq ?_
    rw [show (16:ℝ)*A=4*A+12*A by ring,Real.exp_add]
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h 4).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,unitCost]
  push_cast
  ring_nf

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
theorem raw_fourth (hA : (∫ x, unitCost x ∂γ) ≤ Real.exp A)
    (hs : ∀ t, b.active t = S) (hc : (S.card:ℝ) ≤ Real.exp (8*A))
    (hm : AEStronglyMeasurable (fun p : Ω × Γ => b.raw p.2 p.1) ν₀)
    (hg : ∀ p ∈ S, MeasurePreserving (fun q : Ω × Γ => b.noise q.2 p.2 q.1) ν₀ γ)
    (hp : ∀ p ∈ S, ∀ᵐ q ∂ν₀, ‖b.term q.2 p q.1‖^4 ≤
      Real.exp (64*A) * unitCost (b.noise q.2 p.2 q.1)) :
    Integrable (fun p : Ω × Γ => ‖b.raw p.2 p.1‖^4) ν₀ ∧
      (∫ p : Ω × Γ, ‖b.raw p.2 p.1‖^4 ∂ν₀) ≤ Real.exp (97*A) := by
  let G (p : I × I) (q : Ω × Γ) := Real.exp (64*A) * unitCost (b.noise q.2 p.2 q.1)
  have hi : ∀ p ∈ S, Integrable (G p) ν₀ := fun p h =>
    (((hg p h).integrable_comp unitCost_finite.aestronglyMeasurable).mpr
      unitCost_finite).const_mul _
  have ht : ∀ p ∈ S, (∫ q, G p q ∂ν₀) ≤ Real.exp (65*A) := by
    intro p h
    let N (q : Ω × Γ) := b.noise q.2 p.2 q.1
    have hu : MeasurePreserving N ν₀ γ := hg p h
    change (∫ q, Real.exp (64*A) * unitCost (N q) ∂ν₀) ≤ _
    rw [integral_const_mul,← integral_map hu.measurable.aemeasurable
      unitCost_meas.aestronglyMeasurable,hu.map_eq]
    refine (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hd := (integrable_finset_sum S hi).const_mul ((S.card:ℝ)^3)
  have he : ∀ᵐ q ∂ν₀, ‖b.raw q.2 q.1‖^4 ≤ (S.card:ℝ)^3 * ∑ p ∈ S, G p q := by
    filter_upwards [(ae_ball_iff S.countable_toSet).mpr hp] with q h
    rw [Motion.raw,hs]
    exact (finite_fourth S (fun p => b.term q.2 p q.1)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity))
  have hf := hd.mono' (hm.norm.pow 4) (he.mono fun _ h => by
    rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact h)
  refine ⟨hf,(integral_mono_ae hf hd he).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ hi]
  have hh := Finset.sum_le_sum ht
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 3)
    (hh.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le))
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (by unfold unitCost;positivity)) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  push_cast
  congr 1
  ring

end Motion
end Critical.Tangent

