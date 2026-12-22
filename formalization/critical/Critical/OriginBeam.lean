import Critical.OriginVelocityColumns

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}

/-- A local response on one cell, with separate bounds for the deterministic
sizes, truncation errors and sensitivity to changes outside a larger ball. -/
structure Beam (S₁ : Tape j → Op) (w B D κ : ℝ) : Prop where
  lower : 0 < w
  radius : 8 ≤ D
  cost : 0 ≤ B
  measurable : ∀ f, Measurable (fun z => S₁ z f)
  size : ∀ {x f}, Probe w x f → ∀ u, ‖S₁ u f‖ ≤ w^2*B
  cut : ∀ {x f}, Probe w x f → ∀ u {R : ℝ}, D*w ≤ R →
    ∃ c : H, Inside c x (R/4) ∧ ‖c‖ ≤ w^2*B ∧ ‖S₁ u f-c‖ ≤ toll w B κ R
  change : ∀ {x f}, Probe w x f → ∀ {R : ℝ}, D*w ≤ R →
    ∀ {u v}, matchOn j u v x (10*R) → ‖S₁ u f-S₁ v f‖ ≤ toll w B κ R

def couple (w : ℝ) (S₁ S₂ : Tape j → Op) (f g : H) (u : Tape j) :=
  ((w^2:ℝ):ℂ)⁻¹ * ⟪S₁ u f,S₂ u g⟫_ℂ

theorem couple_norm (hw : 0 < w) (S₁ S₂ : Tape j → Op) (f g : H) (u : Tape j) :
    w^2*‖couple w S₁ S₂ f g u‖ ≤ ‖S₁ u f‖*‖S₂ u g‖ := by
  rw [couple,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    mul_inv_cancel_left₀ (by positivity)]
  exact norm_inner_le_norm _ _

theorem cut_pair {a b c d : H} (hw : 0 < w)
    (ha : ‖a‖ ≤ w^2*B) (hd : ‖d‖ ≤ w^2*C)
    (hc : ‖a-c‖ ≤ toll w B κ R) (hb : ‖b-d‖ ≤ toll w C κ R) :
    ‖((w^2:ℝ):ℂ)⁻¹ * ⟪a,b⟫_ℂ - ((w^2:ℝ):ℂ)⁻¹ * ⟪c,d⟫_ℂ‖ ≤
      toll w (2*B*C) κ R := by
  rw [← mul_sub,show ⟪a,b⟫_ℂ - ⟪c,d⟫_ℂ = ⟪a,b-d⟫_ℂ + ⟪a-c,d⟫_ℂ by
    rw [inner_sub_left,inner_sub_right];abel,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    inv_mul_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc)))).trans_eq ?_)
  unfold toll
  ring

theorem Beam.localized (h : Beam S₁ w B D κ) (k : Beam S₂ w C D κ)
    (hm : Measurable T₀) :
    Local P T₀ (fun f g z => couple w S₁ S₂ f g (T₀ z)) w (2*B*C) D κ := by
  have hw := h.lower
  have hb := h.cost
  have hc := k.cost
  have hh (f g) : Measurable (couple w S₁ S₂ f g) :=
    ((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
      ((h.measurable f).prodMk (k.measurable g))).const_mul _
  constructor
  · intro x x' f g R hf hg hr hx
    refine RMS.of_bound ((hh f g).comp hm) (by unfold toll;positivity) fun z => ?_
    obtain ⟨c,hi,-,he⟩ := h.cut hf (T₀ z) hr
    obtain ⟨d,hj,hs,hk⟩ := k.cut hg (T₀ z) hr
    have hu := (mul_le_mul_of_nonneg_right h.radius hw.le).trans hr
    have hl := cut_pair hw (h.size hf (T₀ z)) hs he hk
    rwa [hi.disjoint hj (by linarith only [hu,hx,hw]),mul_zero,sub_zero] at hl
  intro x x' f g R hf hg hr hx
  let F := couple w S₁ S₂ f g
  have hn : Measurable (patched T₀ x R F) := (hh f g).comp ((measurable_splice _ _ _).comp hm)
  refine ⟨F,hh f g,RMS.of_bound (((hh f g).comp hm).sub hn) (by unfold toll;positivity) ?_⟩
  intro z
  have hu := (mul_le_mul_of_nonneg_right h.radius hw.le).trans hr
  have hr₀ : 0 < R := by linarith only [hu,hw]
  have hj : matchOn j (T₀ z) (splice x (12*R) R (T₀ z)) x (12*R) := splice_inner hr₀ (T₀ z)
  exact cut_pair hw (h.size hf _) (k.size hg _)
    (h.change hf hr (hj.shrink (by rw [dist_self];linarith only [hr₀])))
    (k.change hg hr (hj.shrink (by linarith only [hx,hr₀,dist_comm x x'])))

end Residual
end Critical.Trajectory.FirstContact.Outer

