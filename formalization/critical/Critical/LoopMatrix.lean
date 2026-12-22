import Critical.LoopUnit
import Critical.LoopRelative

/-! The variance contraction on an anisotropic strip inherits the
summability of the isotropic sum. Its variation is relative to the
entire positive isotropic contraction. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 53000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

theorem change_term (ht : 0 < τ) (hη : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (ε : ℝ) (k : Grid 4) :
    |lattice m ε τ Q k - lattice m ε τ 1 k| ≤ 24*η*lattice m ε τ 1 k := by
  have hb := massiveFrequency_pos zero_lt_one k
  have he : |matrixSymbol Q k - massiveFrequency 1 k| ≤ 4*η*massiveFrequency 1 k := by
    refine (hQ.bound hη k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_nonneg_left zero_le_one
  have hp : 0 ≤ covariance m ε k := (spectrum_range _ _).1
  unfold lattice
  dsimp only
  rw [matrixSymbol_one,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ 2*(covariance m ε k ^ 2 + covariance m ε k))]
  exact (mul_le_mul_of_nonneg_left (green_square ht hb hu he)
    (by positivity)).trans_eq (by ring)

def sumZ (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) :=
  ∑' k, lattice m ε τ Q k

theorem series_compare {ι : Type*} {p q : ι → ℝ} {a b : ℝ} (hi : HasSum p a)
    (hb : ∀ i, |q i - p i| ≤ b*p i) :
    HasSum q (∑' i, q i) ∧ |(∑' i, q i)-a| ≤ b*a := by
  have hj : Summable (fun i => b*p i) := hi.summable.mul_left _
  have hn (i) : ‖q i-p i‖ ≤ b*p i := (Real.norm_eq_abs _).trans_le (hb i)
  have hd : Summable (fun i => q i-p i) := Summable.of_norm_bounded _ hj hn
  have hh : Summable q := (hd.add hi.summable).congr fun i => sub_add_cancel _ _
  refine ⟨hh.hasSum,?_⟩
  rw [abs_le]
  exact ⟨hasSum_le (fun i => (abs_le.mp (hb i)).1) (hi.mul_left b).neg (hh.hasSum.sub hi),
    hasSum_le (fun i => (abs_le.mp (hb i)).2) (hh.hasSum.sub hi) (hi.mul_left b)⟩

theorem sum_compare (hη : 0 ≤ η) (hu : η ≤ 1/8) (hQ : matrixCube Q η)
    (hL : 0 < L) (hx : 8*m.radius ≤ L) (ht : 0 < ℓ) (hs : 2*ℓ^2 ≤ L^2) :
    HasSum (lattice m L⁻¹ ((L⁻¹*ℓ)^2) Q) (sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q) ∧
    |sumZ m L⁻¹ ((L⁻¹*ℓ)^2) Q - isotropic m L ℓ| ≤ 24*η * isotropic m L ℓ := by
  apply series_compare (unit_series m hL hx ht hs)
  exact change_term m (by positivity) hη hu hQ _

end Critical.TwoLoop.Return
