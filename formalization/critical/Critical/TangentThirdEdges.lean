import Critical.TangentThirdCluster

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3EdgesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3EdgesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

structure Ribbon (P : ProbabilityMeasure Ω) (T : Ω → Tape j)
    (X : Ω → ℂ) (x v : UnitTorus) (w A L κ : ℝ) : Prop where
  moment : Quart P X (w^2*A)
  apart : ∀ R, L*w ≤ 132*R →
    SliceAt P T X x v (w^2*A) R (Real.exp (-(κ/4)*(R/w)))

theorem Local.ribbon {Z₀ : H → H → Ω → ℂ} (h : Local P S Z₀ w E D κ)
    (ha : 0 < A) (he : 0 ≤ E) (hw : 0 < w) (hd : 0 < D)
    (hk : 0 < κ) (hl : 132*D ≤ L) (hb : E * Real.exp (-(κ/264)*L) ≤ A)
    (hf : Probe w x f) (hg : Probe w v g) (hq : Quart P (Z₀ f g) (w^2*A)) :
    Ribbon P S (Z₀ f g) x v w A L κ := by
  refine ⟨hq,fun R hr => ?_⟩
  have hh : D*w ≤ R := by linarith only [mul_le_mul_of_nonneg_right hl hw.le,hr]
  have hu := (mul_pos hd hw).trans_le hh
  have ht := mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr
    (by linarith only [hr] : L/132*w ≤ R)) hk.le
  let t := Real.exp (-(κ/4)*(R/w))
  have hs : t ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_mul];exact neg_nonpos.mpr (by positivity))
  have hj : Real.exp (-(κ*(R/w))) ≤ Real.exp (-(κ/264)*L) * t^2 := by
    unfold t
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [ht]
  have h₀ : toll w E κ R ≤ w^2*A*t^2 := by
    unfold toll
    refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ w^2*E)).trans ?_
    rw [← mul_assoc,mul_assoc (w^2) E]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (sq_nonneg _)
  refine ⟨by positivity,hq,fun d => (h.far hf hg hh d).weaken (h₀.trans ?_),fun d => ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.exp_pos _).le hs
      (by decide : (2:ℕ) ≠ 0)) (by positivity)
  obtain ⟨F,hF,hc⟩ := h.short hf hg hh d
  exact ⟨F,hF,hc.weaken h₀⟩

def net (w L κ : ℝ) (x y z u v k : UnitTorus) :=
  edge w L κ x u * edge w L κ x y * edge w L κ y v *
  edge w L κ x z * edge w L κ z k

theorem reach_short (h : reach x y z u v k < L*w) : 1 ≤ net w L κ x y z u v k := by
  have h₁ : 0 ≤ dist x u := dist_nonneg
  have h₂ : 0 ≤ dist y v := dist_nonneg
  have h₃ : 0 ≤ dist z k := dist_nonneg
  have h₄ : 0 ≤ dist x y := dist_nonneg
  have h₅ : 0 ≤ dist x z := dist_nonneg
  unfold reach at h
  unfold net
  repeat' first | apply one_le_mul_of_one_le_of_one_le | apply edge_short
  all_goals linarith only [h,h₁,h₂,h₃,h₄,h₅]

theorem net_lower (w L κ : ℝ) (x y z u v k : UnitTorus) :
    Real.exp (-(κ/4)*(reach x y z u v k/132/w)) ≤ net w L (4*κ/11) x y z u v k := by
  let d := 4*κ/11
  let e (x y : UnitTorus) := Real.exp (-(d/192)*(dist x y/w))
  have h (x y : UnitTorus) : e x y ≤ edge w L d x y := edge_decay _ _ _ _ _
  have hn (x y : UnitTorus) : 0 ≤ e x y := (Real.exp_pos _).le
  refine le_trans (b := e x u * e x y * e y v * e x z * e z k) (le_of_eq ?_) ?_
  · unfold e d reach
    simp only [← Real.exp_add]
    congr 1
    ring
  unfold net
  change _ ≤ edge w L d x u * edge w L d x y * edge w L d y v * edge w L d x z * edge w L d z k
  have mul {a b c d : ℝ} (ha : a ≤ b) (hb : c ≤ d) (hc : 0 ≤ c) (hd : 0 ≤ b) :=
    mul_le_mul ha hb hc hd
  refine mul (mul (mul (mul (h _ _) (h _ _) (hn _ _) (edge_nn _ _ _ _ _))
    (h _ _) (hn _ _) ?_) (h _ _) (hn _ _) ?_) (h _ _) (hn _ _) ?_
  all_goals repeat' first | apply mul_nonneg | apply edge_nn

end Residual
end Critical.Trajectory.FirstContact.Outer
