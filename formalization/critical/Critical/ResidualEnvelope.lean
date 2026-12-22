import Critical.ResidualSeparated

/-! A summable majorant on the three edges of the tree joining
the endpoints of two matrix entries. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsEnvelopeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Metric

def edge (w L κ : ℝ) (x y : UnitTorus) :=
  (ball y (L*w)).indicator (fun _ => (1:ℝ)) x + Real.exp (-(κ/192)*(dist x y/w))

def row (L κ : ℝ) := (2*L+1)^4 + packing (κ/192)

theorem row_nn (L κ : ℝ) : 0 ≤ row L κ :=
  add_nonneg (by positivity) (tsum_nonneg fun _ => by unfold shell;positivity)

theorem edge_decay (w L κ : ℝ) (x y : UnitTorus) :
    Real.exp (-(κ/192)*(dist x y/w)) ≤ edge w L κ x y :=
  le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem edge_nn (w L κ : ℝ) (x y : UnitTorus) : 0 ≤ edge w L κ x y :=
  (Real.exp_pos _).le.trans (edge_decay _ _ _ _ _)

theorem edge_short {x y : UnitTorus} (h : dist x y < L*w) :
    1 ≤ edge w L κ x y := by
  rw [edge,Set.indicator_of_mem (show x ∈ ball y (L*w) from h)]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem row_bound (p : Seed.Cover w) (hw : 0 < w) (hu : w ≤ 1) (hl : 0 < L)
    (hk : 0 < κ) (x : UnitTorus) :
    (∑ i, edge w L κ x (p.center i)) ≤ row L κ := by
  unfold edge row
  rw [Finset.sum_add_distrib]
  exact add_le_add (p.overlap hw hu hl x) (decay_sum p hw hu (by positivity) x)

theorem span_short {x y z u : UnitTorus} (hs : span x y z u < L*w) :
    1 ≤ edge w L κ x y * edge w L κ x z * edge w L κ z u := by
  obtain ⟨h,hxz⟩ := max_lt_iff.mp hs
  obtain ⟨hxy,hzu⟩ := max_lt_iff.mp h
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (edge_short hxy)
    (edge_short hxz)) (edge_short hzu)

theorem span_long {x y z u : UnitTorus} (hw : 0 < w) (hk : 0 < κ)
    (hs : L*w ≤ span x y z u) :
    Real.exp (-κ/32*(span x y z u/w)) ≤ Real.exp (-(κ/64)*L) *
      (edge w L κ x y * edge w L κ x z * edge w L κ z u) := by
  let s := span x y z u
  obtain ⟨h,hxz⟩ := max_le_iff.mp (show max (max (dist x y) (dist z u)) (dist x z) ≤ s
    from le_rfl)
  obtain ⟨hxy,hzu⟩ := max_le_iff.mp h
  have he {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h hw.le) hk.le
  have hl := mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr hs) hk.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (edge_decay w L κ x y) (edge_decay w L κ x z)
      (Real.exp_pos _).le (edge_nn _ _ _ _ _)) (edge_decay w L κ z u)
      (Real.exp_pos _).le (mul_nonneg (edge_nn _ _ _ _ _) (edge_nn _ _ _ _ _)))
        (Real.exp_pos _).le)
  simp only [← Real.exp_add,Real.exp_le_exp]
  change -κ/32*(s/w) ≤ _
  change κ*L ≤ κ*(s/w) at hl
  linarith only [hl,he hxy,he hxz,he hzu]

end Residual

end Critical.Trajectory.FirstContact.Outer
