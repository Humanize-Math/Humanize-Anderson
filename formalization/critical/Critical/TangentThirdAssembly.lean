import Critical.TangentThirdCollect
import Critical.TangentThirdNet

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3AssemblyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3AssemblyTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {p : Seed.Cover w} {X₀ Y₀ Z₀ : Fin p.n → Fin p.n → Ω → ℂ}

structure Grouped (P : ProbabilityMeasure Ω) (T : Ω → Tape j)
    (p : Seed.Cover w) (X : Ω → ℂ) (A L κ : ℝ) : Prop where
  positive : 0 < A
  cells : ∃ U : Fin p.n → Fin p.n → Ω → ℂ,
    X = tiles U ∧ ∀ i j, Ribbon P T (U i j) (p.center i) (p.center j) w A L κ

theorem Grouped.finite (h : Grouped P S p X A L κ) : InFourth P X := by
  obtain ⟨_,U,rfl,hu⟩ := h
  exact tiles_finite fun i j => (hu i j).moment.finite

theorem Grouped.total (hx : Grouped P S p X A L κ) (hy : Grouped P S p Y B L κ)
    (hz : Grouped P S p Z C L κ) (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < D)
    (hl : 132*D ≤ L) (hk : 0 < κ) (hs : ThreeTape P S (D*w)) :
    ‖τ₃ μ X Y Z‖ ≤ 84*A*B*C*row L (4*κ/11)^5*w^2 := by
  obtain ⟨ha,U,rfl,h₁⟩ := hx
  obtain ⟨hb,V,rfl,h₂⟩ := hy
  obtain ⟨hc,Q,rfl,h₃⟩ := hz
  rw [triple_grid (fun i j => (h₁ i j).moment.finite) (fun i j => (h₂ i j).moment.finite)
    (fun i j => (h₃ i j).moment.finite)]
  refine (norm_grid (fun i j k l a b =>
    (h₁ i j).cluster (h₂ k l) (h₃ a b) hw hd hl hk hs)).trans ?_
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hr := row_nn L (4*κ/11)
  simp only [← Finset.mul_sum]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    net_sum p hw hu hL (by positivity : 0 < 4*κ/11) (p.center i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 84*(w^2*A)*(w^2*B)*(w^2*C))).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_of_le_one_left (by positivity) (p.number hw hu))

end Residual
end Critical.Trajectory.FirstContact.Outer
