import Critical.LoopKineticAngular
import Critical.LoopKineticVolume

/-! Cancellation of the angular trace against the scalar Wick
contraction, with an explicit summable remainder. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

local notation "A" => massiveFrequency 1
variable (m : UnitTorusMollifier)

theorem trace_bound (hH : ∀ i j, |H i j| ≤ R) : |H.trace| ≤ 4*R := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hH i i)).trans_eq (by simp)

theorem direction (hr : 0 ≤ R) (hH : ∀ i j, |H i j| ≤ R) (k : I) :
    |tangent H k / A k| ≤ 4*R := by
  have ha := massiveFrequency_pos zero_lt_one k
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact tangent_bound hr hH k

def debit (m : UnitTorusMollifier) (ε τ : ℝ) (H : KineticMatrix) (k : I) :=
  secondTerm m ε τ 1 H k + 2 * (radialWeight m ε τ k * (tangent H k/A k)) +
  H.trace/2 * (lattice m ε τ 1 k - radialTrace m ε τ k)

def debitWeight (m : UnitTorusMollifier) (ε τ : ℝ) (k : I) :=
  4*endpoint τ k + (480*m.radius^2*ε^2)*first m ε τ 1 k + 2*infrared k

theorem radial_trace_error (ht : 0 < τ) (ε : ℝ) (k : I) :
    |lattice m ε τ 1 k - radialTrace m ε τ k| ≤
      (48*m.radius^2*ε^2)*first m ε τ 1 k + infrared k := by
  have ha := massiveFrequency_pos zero_lt_one k
  refine (abs_sub_le _ (radialWeight m ε τ k) _).trans
    (add_le_add (radial_difference m ht ε k) ?_)
  rw [radialTrace,show radialWeight m ε τ k - radialWeight m ε τ k*(frequency k/A k) =
    radialWeight m ε τ k/A k by
      field_simp
      rw [show A k = 1+frequency k from rfl]
      ring]
  rw [abs_of_nonneg (div_nonneg (radial_nonneg _ _ _ _) ha.le)]
  exact infrared_price m ht _ _

theorem debit_bound (ht : 0 < τ) (hr : 0 ≤ R) (hH : ∀ i j, |H i j| ≤ R) (ε : ℝ) (k : I) :
    |debit m ε τ H k| ≤ R * debitWeight m ε τ k := by
  let c := covariance m ε k
  let u := tangent H k / A k
  let E := 4*(c^2+c)*cutoffGreenSymbol τ (A k)*(τ*freeHeatSymbol τ (A k))
  let D := lattice m ε τ 1 k - radialWeight m ε τ k
  let F := (48*m.radius^2*ε^2)*first m ε τ 1 k
  have hd : |D| ≤ F := radial_difference m ht ε k
  have hu : |u| ≤ 4*R := direction hr hH k
  have hc : 0 ≤ c := covariance_nn _ _ _
  have hg := cutoffGreenSymbol_pos ht (massiveFrequency_pos zero_lt_one k)
  have hh : 0 < freeHeatSymbol τ (A k) := Real.exp_pos _
  have he : |E| ≤ endpoint τ k := by
    rw [abs_of_nonneg (show 0 ≤ E by unfold E;positivity)]
    exact endpoint_price m ht ε k
  have hz : debit m ε τ H k = (E-2*D)*u +
      H.trace/2 * (lattice m ε τ 1 k - radialTrace m ε τ k) := by
    simp only [debit,secondTerm,response,slope,lattice,matrixSymbol_one,E,D,c,u]
    ring
  have h₀ : |E-2*D| ≤ endpoint τ k + 2*F := by
    refine (abs_sub _ _).trans (add_le_add he ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have h₁ : |H.trace/2| ≤ 2*R := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    linarith only [trace_bound hH]
  rw [hz]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul h₀ hu (abs_nonneg _) ((abs_nonneg _).trans h₀))
    (mul_le_mul h₁ (radial_trace_error m ht ε k) (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold F debitWeight
  ring

end Critical.TwoLoop.Return.Kinetic
