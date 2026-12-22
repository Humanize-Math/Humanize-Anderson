import Critical.TangentThirdFixed

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3FixedSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3FixedSumTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


variable {E₀ : Type} [MeasurableSpace E₀] {obs : UnitTorus → Ω → E₀}

theorem FixedCell.cluster (hx : FixedCell P obs X x u (w^2*A) (L*w) t)
    (hy : FixedCell P obs Y y v (w^2*A) (L*w) t)
    (hz : FixedCell P obs Z z k (w^2*A) (L*w) t)
    (h : RMS P X (w^2*D)) (ht : 0 < t) (hw : 0 < w) (hl : 0 < L)
    (hs : FixedIndep P obs (L*w)) :
    ‖τ₃ μ X Y Z‖ ≤ 6*(w^2*D)*(w^2*A)*(w^2*A)*net w (132*L) 1 x y z u v k +
      84*(w^2*A)*(w^2*A)*(w^2*A)*t := by
  have ha := hx.cost
  have hd := h.energy.pos
  rcases le_or_gt (132*L*w) (reach x y z u v k) with hh|hh
  · refine (hx.separate hy hz ht (mul_pos hl hw) hs
      (by rwa [← mul_assoc])).trans (le_add_of_nonneg_left ?_)
    unfold net
    repeat' first | exact ha.le | exact hd | apply mul_nonneg | apply edge_nn | norm_num
  exact (h.triple_bound hy.moment hz.moment).trans
    ((le_mul_of_one_le_right (by positivity) (reach_short hh)).trans
      (le_add_of_nonneg_right (by positivity)))

def fixedCost (A D L t w : ℝ) :=
  6*D*A*A*row (132*L) 1^5 + 84*A*A*A*t*(w⁻¹)^20

theorem fixed_cost_nn (ha : 0 ≤ A) (hd : 0 ≤ D) (ht : 0 ≤ t) :
    0 ≤ fixedCost A D L t w := by
  have := row_nn (132*L) 1
  unfold fixedCost
  positivity

theorem fixed_sum {X₀ Y₀ Z₀ : Fin p.n → Fin p.n → Ω → ℂ}
    (hx : ∀ i j, FixedCell P obs (X₀ i j) (p.center i) (p.center j) (w^2*A) (L*w) t)
    (hy : ∀ i j, FixedCell P obs (Y₀ i j) (p.center i) (p.center j) (w^2*A) (L*w) t)
    (hz : ∀ i j, FixedCell P obs (Z₀ i j) (p.center i) (p.center j) (w^2*A) (L*w) t)
    (hh : ∀ i j, RMS P (X₀ i j) (w^2*D)) (ha : 0 < A) (hd : 0 ≤ D)
    (ht : 0 < t) (hw : 0 < w) (hu : w ≤ 1) (hl : 0 < L) (hs : FixedIndep P obs (L*w)) :
    ‖τ₃ μ (tiles X₀) (tiles Y₀) (tiles Z₀)‖ ≤ fixedCost A D L t w*w^2 := by
  rw [triple_grid (fun i j => (hx i j).moment.finite) (fun i j => (hy i j).moment.finite)
    (fun i j => (hz i j).moment.finite)]
  refine (norm_grid (fun i j k l a b =>
    (hx i j).cluster (hy k l) (hz a b) (hh i j) ht hw hl hs)).trans ?_
  have hL : 0 < 132*L := by positivity
  have hr := row_nn (132*L) 1
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    net_sum p hw hu hL one_pos (p.center i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  rw [fixedCost,add_mul]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ 6*(w^2*D)*(w^2*A)*(w^2*A))).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_of_le_one_left (by positivity) (p.number hw hu))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : ((p.n:ℝ)*w^4)^6 ≤ 1 := pow_le_one₀ (by positivity) (p.number hw hu)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (by positivity) hn)
  field_simp
  ring

end Residual
end Critical.Trajectory.FirstContact.Outer
