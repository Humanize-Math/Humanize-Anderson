import Critical.TangentThirdNoise

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicGlueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicGlueTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

private theorem one_contraction (hx : Tone W X j A) (hy : Tone W Y k B)
    (hf : Tones W F a₁) (hg : Tones W G a₂) (r v l : I) :
    ‖avg μ (X * note F r l) * avg μ (Y * note G l v)‖ ≤
      if l = r-j then A*B*(a₁ (-j)*a₂ (-k)) else 0 := by
  have ha := hx.nonneg
  have hb := hy.nonneg
  have hu := hf.nn (-j)
  have hv := hg.nn (-k)
  have h := hx.covariance (hf r l)
  have h' := hy.covariance (hg l v)
  rw [norm_mul]
  have hu' := mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)
  refine hu'.trans ?_
  by_cases h₁ : -j = l-r
  · have h₃ : l = r-j := by rw [sub_eq_add_neg, h₁]; abel
    rw [if_pos h₁,if_pos h₃]
    split
    · rename_i h₂
      rw [← h₁,← h₂]
      exact le_of_eq (by ring)
    · rw [mul_zero]
      positivity
  · rw [if_neg h₁,zero_mul]
    split <;> positivity

theorem single_contraction (hx : Tone W X j A) (hy : Tone W Y k B)
    (hf : Tones W F a₁) (hg : Tones W G a₂) (r v l : I) :
    ‖τ₃ μ X Y (note F r l * note G l v)‖ ≤
      (if l = r-j then A*B*(a₁ (-j)*a₂ (-k)) else 0) +
      (if l = r-k then A*B*(a₁ (-k)*a₂ (-j)) else 0) := by
  rw [connected_wick hx.linear hy.linear (hf.plain r l) (hg.plain l v)]
  exact (norm_add_le _ _).trans (add_le_add (one_contraction hx hy hf hg r v l)
    (by rw [mul_comm (avg μ _),mul_comm A];exact one_contraction hy hx hf hg r v l))

private theorem sum_gate {D : ℝ} (hd : 0 ≤ D) (u : Finset I) (i : I) :
    (∑ l ∈ u, if l = i then D else 0) ≤ D := by
  rw [Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact hd

theorem sum_contraction (hx : Tone W X j A) (hy : Tone W Y k B)
    (hf : Tones W F a₁) (hg : Tones W G a₂) (r v : I) (u : Finset I)
    (m : I → ℂ) (hs : 0 < s) (hm : ∀ l, ‖m l‖ ≤ s) :
    ‖∑ l ∈ u, m l * τ₃ μ X Y (note F r l * note G l v)‖ ≤
      s*(A*B*(a₁ (-j)*a₂ (-k)+a₁ (-k)*a₂ (-j))) := by
  have ha := hx.nonneg
  have hb := hy.nonneg
  have h₁ := hf.nn (-j)
  have h₂ := hf.nn (-k)
  have h₃ := hg.nn (-j)
  have h₄ := hg.nn (-k)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s:=u) (fun l _ =>
    (norm_mul _ _).le.trans (mul_le_mul (hm l) (single_contraction hx hy hf hg r v l)
      (norm_nonneg _) hs.le))).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_add (A*B)]
  exact mul_le_mul_of_nonneg_left (add_le_add (sum_gate (by positivity) u _)
    (sum_gate (by positivity) u _)) hs.le

end Critical.Trajectory.FirstContact.Outer.Start
