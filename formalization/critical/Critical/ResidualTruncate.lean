import Critical.ResidualCut

/-! Pairing an exponentially localized vector against a distant
probe, and against another exponentially localized vector. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsDistFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsDistTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}


theorem left_small {u v u' : H} (he : ⟪u',v⟫_ℂ = 0)
    (ht : 0 ≤ t) (ha : ‖u-u'‖ ≤ t*a) (hb : ‖v‖ ≤ b) (hc : a^2+b^2 ≤ C) :
    ‖⟪u,v⟫_ℂ‖ ≤ t*C := by
  have hh : ⟪u,v⟫_ℂ = ⟪u-u',v⟫_ℂ := by rw [inner_sub_left,he,sub_zero]
  rw [hh]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul ha hb
    (norm_nonneg _) ((norm_nonneg _).trans ha)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b,hc]) ht

theorem right_small {u v v' : H} (he : ⟪u,v'⟫_ℂ = 0)
    (ht : 0 ≤ t) (ha : ‖v-v'‖ ≤ t*a) (hb : ‖u‖ ≤ b) (hc : a^2+b^2 ≤ C) :
    ‖⟪u,v⟫_ℂ‖ ≤ t*C := by
  rw [← inner_conj_symm,Complex.norm_conj]
  exact left_small (by rw [← inner_conj_symm,he,map_zero]) ht ha hb hc

theorem cubic_small {u v u' v' : H} {S : Op}
    (hs : ∀ a b, ⟪a,S b⟫_ℂ = ⟪S a,b⟫_ℂ) (he : ⟪u',S v'⟫_ℂ = 0)
    (ht : 0 ≤ t) (ha : ‖u-u'‖ ≤ t*a) (hb : ‖v-v'‖ ≤ t*b)
    (hn : ‖S u'‖ ≤ ‖S u‖)
    (hc : a^2+‖S v‖^2 ≤ C) (hd : b^2+‖S u‖^2 ≤ C) :
    ‖⟪u,S v⟫_ℂ‖ ≤ t*C + t*C := by
  have hh : ⟪u,S v⟫_ℂ = ⟪u-u',S v⟫_ℂ + ⟪S u',v⟫_ℂ := by
    rw [inner_sub_left,hs u' v,sub_add_cancel]
  rw [hh]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (a-‖S v‖),sq_nonneg a,sq_nonneg (‖S v‖),hc]) ht
  · exact right_small (by rw [← hs,he]) ht hb hn hd

end Residual

end Critical.Trajectory.FirstContact.Outer
