import Critical.TangentThirdSineRate

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SineFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SineFormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Slope Shield.Alarm
open TwoLoop.Return.Difference
namespace Central
local notation "I" => PAM4D.Grid 4
local notation "𝓕" => HilbertBasis.repr (torusOperatorFourierBasis 1)
variable {h : ℝ} {a : UnitTorus} {R : ℝ} (l : Fin 4)

variable {G : KineticMatrix} {w : ℝ} 

def packet (G : KineticMatrix) (h : ℝ) : Op :=
  ∑ i, ∑ j, ((G i j - (1:KineticMatrix) i j:ℝ):ℂ) • (central i h * central j h)

theorem packet_norm (hg : matrixCube G 1) (hh : 0 < h) :
    ‖packet G h‖ ≤ 16/h^2 := by
  unfold packet
  refine (norm_sum_le _ _).trans ?_
  have he : ∑ _i : Fin 4, ∑ _j : Fin 4, (1/h)*(1/h) = 16/h^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  refine le_trans ?_ he.le
  refine Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  refine (norm_smul_le ((G i j - (1:KineticMatrix) i j:ℝ):ℂ) (central i h * central j h)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg i j)).trans
    ((norm_mul_le _ _).trans (mul_le_mul (central_norm i hh) (central_norm j hh)
      (norm_nonneg _) (by positivity)))

theorem inside_sum {F : Fin 4 → H} (h : ∀ i, Inside (F i) a R) :
    Inside (∑ i, F i) a R := by
  rw [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem packet_inside (hh : 0 < h) (hf : Inside f a R) :
    Inside (packet G h f) a (R+2*h) := by
  simp only [packet,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]
  refine inside_sum fun i => inside_sum fun j => ?_
  rw [show R+2*h=R+h+h by ring]
  exact (central_inside i hh (central_inside j hh hf)).smul _

theorem packet_repr (G : KineticMatrix) (h : ℝ) (u : H) (k : I) :
    𝓕 (packet G h u) k = ↑(replacement G h k) * 𝓕 u k := by
  simp only [packet,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,map_sum,map_smul,lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,
    Pi.smul_apply,central_repr,smul_eq_mul,replacement,matrixForm,
    Matrix.sub_apply,Complex.ofReal_sum,Finset.sum_mul,Complex.ofReal_mul,mul_assoc]

end Central

end Residual
end Critical.Trajectory.FirstContact.Outer
