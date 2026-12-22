import Critical.LoopJetBound
import Critical.LoopAsymptotic

/-! A relative resolvent comparison controls the error caused by the
choice of kinetic matrix, even for signed logarithmic variations. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes
variable {C ε η τ L ℓ J : ℝ} {Q : KineticMatrix}

def jetSum (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) :=
  ∑' k, jet m ε τ Q k

theorem jet_relative (ht : 0 < τ) (hη : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (ε : ℝ) (k : Grid 4) :
    |jet m ε τ Q k - jet m ε τ 1 k| ≤ (24*η*τ^2)*|strengthChange m ε k| := by
  have hb := massiveFrequency_pos zero_lt_one k
  have he : |matrixSymbol Q k - massiveFrequency 1 k| ≤ 4*η*massiveFrequency 1 k := by
    refine (hQ.bound hη k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_nonneg_left zero_le_one
  have hc : cutoffGreenSymbol τ (massiveFrequency 1 k) ^ 2 ≤ τ ^ 2 :=
    pow_le_pow_left₀ (cutoffGreenSymbol_pos ht hb).le (cutoffGreenSymbol_le_time hb) 2
  rw [jet,jet,matrixSymbol_one,← mul_sub,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((green_square ht hb hu he).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))) (abs_nonneg _)

theorem jet_matrix_close (hL : 0 < L) (ht : 0 < ℓ) (hη : 0 ≤ η) (hu : η ≤ 1/8)
    (hQ : matrixCube Q η)
    (hd : Summable (fun k => |strengthChange m L⁻¹ k|))
    (hb : ∑' k, |strengthChange m L⁻¹ k| ≤ L^4*C)
    (hs : HasSum (jet m L⁻¹ ((L⁻¹*ℓ)^2) 1) J) :
    HasSum (jet m L⁻¹ ((L⁻¹*ℓ)^2) Q) (jetSum m L⁻¹ ((L⁻¹*ℓ)^2) Q) ∧
    |jetSum m L⁻¹ ((L⁻¹*ℓ)^2) Q-J| ≤ 24*η*ℓ^4*C := by
  let T := (L⁻¹*ℓ)^2
  have hp : 0 < T := by unfold T;positivity
  have hi := hd.hasSum.mul_left (24*η*T^2)
  have he := jet_relative m hp hη hu hQ L⁻¹
  have hh : Summable (fun k => jet m L⁻¹ T Q k - jet m L⁻¹ T 1 k) :=
    Summable.of_norm_bounded _ hi.summable (fun k => (Real.norm_eq_abs _).trans_le (he k))
  have hz : Summable (jet m L⁻¹ T Q) :=
    (hh.add hs.summable).congr fun _ => sub_add_cancel _ _
  refine ⟨hz.hasSum,le_trans ?_ ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 24*η*T^2)).trans_eq ?_)⟩
  · rw [abs_le]
    exact ⟨hasSum_le (fun i => (abs_le.mp (he i)).1) hi.neg (hz.hasSum.sub hs),
      hasSum_le (fun i => (abs_le.mp (he i)).2) (hz.hasSum.sub hs) hi⟩
  unfold T
  field_simp
  ring

end Critical.TwoLoop.Return
