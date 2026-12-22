import Critical.OriginTouchPair

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchPortFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchPortTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

variable {Λ' : Ω → ℝ}

/-- Deterministic estimates can grow polynomially in the two random field sizes.
The exterior truncation is imposed before evaluating the scalar product. -/
structure Port (T : Ω → Tape j) (Λ : Ω → ℝ) (S : Tape j → Op) (w B D κ : ℝ) : Prop where
  lower : 0 < w
  radius : 8 ≤ D
  cost : 0 ≤ B
  measurable : ∀ f, Measurable (fun z => S z f)
  size : ∀ {x f}, Probe w x f → ∀ z, ‖S (T z) f‖ ≤ w^2*(B*Λ z)
  cut : ∀ {x f}, Probe w x f → ∀ z {R : ℝ}, D*w ≤ R →
    ∃ c : H, Inside c x (R/4) ∧ ‖c‖ ≤ w^2*(B*Λ z) ∧
      ‖S (T z) f-c‖ ≤ toll w (B*Λ z) κ R
  change : ∀ {x f}, Probe w x f → ∀ {R : ℝ}, D*w ≤ R →
    ∀ z u, dist u x ≤ R → ‖S (T z) f-S (splice u (12*R) R (T z)) f‖ ≤ toll w (B*Λ z) κ R

theorem Port.price {L₁ L₂ : Ω → ℝ} (h : Port T₀ L₁ S₁ w B D κ)
    (k : Port T₀ L₂ S₂ w C D κ)
    (hl₁ : ∀ z, 0 ≤ L₁ z) (hl₂ : ∀ z, 0 ≤ L₂ z) (hel : ∀ z, L₁ z*L₂ z = Λ z^3)
    (hl : Bulk P Λ A) (hn : 0 < κ) (hm : Measurable T₀) :
    Local P T₀ (fun f g z => couple w S₁ S₂ f g (T₀ z)) w (4*B*C*A^6) D κ := by
  have hw := h.lower
  have hb := h.cost
  have hc := k.cost
  have hh (f g) : Measurable (couple w S₁ S₂ f g) :=
    ((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
      ((h.measurable f).prodMk (k.measurable g))).const_mul _
  have check {R : ℝ} {Y : Ω → ℂ} (hy : Measurable Y)
      (hp : ∀ z, ‖Y z‖ ≤ toll w (2*(B*L₁ z)*(2*(C*L₂ z))) κ R) :
      RMS P Y (toll w (4*B*C*A^6) κ R) := by
    refine second_of (hl.third.scale (by unfold toll;positivity : 0 ≤ toll w (4*B*C) κ R))
      hy ?_ zero_lt_one ?_
    · intro z
      rw [one_mul]
      exact (hp z).trans_eq (by rw [← hel z];unfold toll;ring)
    · exact le_of_eq (by unfold toll;ring)
  constructor
  · intro x x' f g R hf hg hr hx
    refine check ((hh f g).comp hm) fun z => ?_
    obtain ⟨c,hi,-,he⟩ := h.cut hf z hr
    obtain ⟨d,hj,hs,hk⟩ := k.cut hg z hr
    have hu := (mul_le_mul_of_nonneg_right h.radius hw.le).trans hr
    have hv := cut_pair hw (h.size hf z) hs he hk
    rw [hi.disjoint hj (by linarith only [hu,hx,hw]),mul_zero,sub_zero] at hv
    refine hv.trans ?_
    have h₀ := hl₁ z
    have h₀' := hl₂ z
    unfold toll
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith only [show 0 ≤ C*L₂ z by positivity] : C*L₂ z ≤ 2*(C*L₂ z))
      (by positivity)) (sq_nonneg _)) (Real.exp_pos _).le
  intro x x' f g R hf hg hr hx
  let F := couple w S₁ S₂ f g
  have hm' : Measurable (patched T₀ x R F) := (hh f g).comp ((Shield.Alarm.measurable_splice _ _ _).comp hm)
  refine ⟨F,hh f g,check (((hh f g).comp hm).sub hm') ?_⟩
  intro z
  have hu := (mul_le_mul_of_nonneg_right h.radius hw.le).trans hr
  have hr₀ : 0 < R := by linarith only [hu,hw]
  have h₁ := h.change hf hr z x (by rw [dist_self];exact hr₀.le)
  have h₂ := k.change hg hr z x hx
  have h₃ := k.size hg z
  have he := hl₂ z
  have h₄ : toll w (C*L₂ z) κ R ≤ w^2*(C*L₂ z) :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))
  refine cut_pair hw (h.size hf z) ?_ h₁ (h₂.trans ?_)
  · linarith only [h₃,h₂,h₄,norm_sub_norm_le (S₂ (splice x (12*R) R (T₀ z)) g)
      (S₂ (T₀ z) g),norm_sub_rev (S₂ (T₀ z) g) (S₂ (splice x (12*R) R (T₀ z)) g)]
  · unfold toll
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [show 0 ≤ C*L₂ z by positivity] : C*L₂ z ≤ 2*(C*L₂ z))
      (sq_nonneg _)) (Real.exp_pos _).le
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

