import Critical.ModulationContact
import Critical.BornMean

/-! Recover the signed, normalized kinetic measurement from the
second difference on the same realization. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modCosFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modCosTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open TwoLoop.Return.Difference
variable {Q : KineticMatrix}

theorem cosine_estimate (l j : Fin 4)
    (hi : ∀ k, Integrable (probeValue X k) μ)
    (he : Majorized P (difference (Difference.direction l j) X) A) :
    |cosine P (probeValue X) l j| ≤ A/2 := by
  have hh := (Complex.abs_re_le_norm _).trans he.integral
  unfold difference at hh
  have hu : Integrable (fun z => probeValue X (-Difference.direction l j) z -
      2*probeValue X 0 z) μ := (hi _).sub ((hi 0).const_mul 2)
  rw [integral_add hu (hi _),
    integral_sub (hi _) ((hi 0).const_mul 2),integral_const_mul,
    Complex.add_re,Complex.sub_re,two_mul,Complex.add_re] at hh
  unfold cosine
  dsimp only
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le Difference.unit_range.1)]
  refine (div_le_self (abs_nonneg _) Difference.unit_range.1).trans ?_
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh]

theorem contact_cosine (l j : Fin 4)
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hb : 0 ≤ B) (hv : ∀ z, ‖y.b.V z‖ ≤ B)
    (ht : Checks (Difference.direction l j) φ W i y r v a b γ c)
    (ht' : Checks (-Difference.direction l j) φ W i y r v a b γ c)
    (hr : 0 ≤ r) (hd : |c-1| ≤ d)
    (hR : ∀ z, SmoothAt (shift (Difference.direction l j)) (y.G z) r C) (hc : 0 ≤ C) :
    |cosine P (probeValue (remainder φ W i y γ c)) l j| ≤ fullPrice r v a b d C/2 := by
  refine cosine_estimate l j (fun k => ?_) (contact_price _ φ W i y ht ht' hr hd hR hc)
  refine ((diagonal_int k y hb hv P).1.sub
    (return_dominated φ W i h y.positive γ (γ^2) c k).int).congr ?_
  exact .of_forall (contact_identity φ W i k y h hy γ c)

end Critical.Trajectory.FirstContact.Outer.Modulation
