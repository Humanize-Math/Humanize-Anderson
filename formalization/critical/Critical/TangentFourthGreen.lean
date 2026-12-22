import Critical.TangentFourthScale

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthGreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

open Stay

theorem Shape.pair (h : Shape ε R D A F) (v : Shape ε R D B G) (s : Finset I) :
    (∑ k ∈ s, ‖F k‖*‖G k‖) ≤ D*(A*B)/ε^4 := by
  have ha := h.size
  have hb := v.size
  have hd := h.cap
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  exact (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans ((mul_le_mul (h.square s) (v.square s)
    (by positivity) (by positivity)).trans_eq (by ring))

def K (Q : KineticMatrix) (τ : ℝ) (k : I) := cutoffGreenSymbol τ (matrixSymbol Q k)

theorem K_pos (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (k : I) : 0 < K Q τ k :=
  cutoffGreenSymbol_pos ht ((matrixHeat Q hQ).pos k)

private theorem truncate (hQ : matrixCube Q (1/8)) {S : ℝ} (hs : 0 < S) (k : I) :
    K Q τ k ≤ S + Real.exp (-S * matrixSymbol Q k) * K Q τ k := by
  have hp : 0 < matrixSymbol Q k := (matrixHeat Q hQ).pos k
  have hc : cutoffGreenSymbol S (matrixSymbol Q k) ≤ S := cutoffGreenSymbol_le_time hp
  have hτ : 0 ≤ freeHeatSymbol τ (matrixSymbol Q k) := by unfold freeHeatSymbol; positivity
  have hx := mul_nonneg hτ (cutoffGreenSymbol_pos hs hp).le
  have he : K Q τ k - Real.exp (-S * matrixSymbol Q k) * K Q τ k =
      cutoffGreenSymbol S (matrixSymbol Q k) -
      freeHeatSymbol τ (matrixSymbol Q k) * cutoffGreenSymbol S (matrixSymbol Q k) := by
    unfold K cutoffGreenSymbol freeHeatSymbol
    ring
  linarith only [he,hx,hc]

theorem trace (hp : 0 < ε) (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (s : Finset I) :
    (∑ k ∈ s, Real.exp (-(ε^2)*matrixSymbol Q k) * K Q τ k) ≤ traceMass/ε^2 := by
  have he := green_linear_bound zero_lt_one hQ (sq_pos_of_pos hp)
    (Real.sqrt (ε^2 / τ)) s
  rw [div_one] at he
  simp only [greenSymbol,Real.sq_sqrt (by positivity : 0 ≤ ε^2/τ),
    show ε^2/(ε^2/τ) = τ by field_simp,neg_mul,one_mul] at he
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) he
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold K
  field_simp
  ring

theorem weighted (h : Shape ε R D A F) (v : Shape ε R D B G)
    (hp : 0 < ε) (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (s : Finset I) :
    (∑ k ∈ s, K Q τ k * (‖F k‖*‖G k‖)) ≤ (D+traceMass)*(A*B)/ε^2 := by
  have ha := h.size
  have hb := v.size
  calc
    _ ≤ ∑ k ∈ s, (ε^2 * (‖F k‖*‖G k‖) +
        Real.exp (-(ε^2)*matrixSymbol Q k) * K Q τ k * (A*B)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine (mul_le_mul_of_nonneg_right (truncate hQ (sq_pos_of_pos hp) k)
        (by positivity : 0 ≤ ‖F k‖*‖G k‖)).trans ?_
      rw [add_mul]
      have hk := K_pos ht hQ k
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul
        (h.absolute k) (v.absolute k) (by positivity) ha) (by positivity))
    _ ≤ ε^2 * (D*(A*B)/ε^4) + traceMass/ε^2 * (A*B) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.pair v _) (by positivity))
        (mul_le_mul_of_nonneg_right (trace hp ht hQ _) (by positivity))
    _ = _ := by field_simp;ring

end Critical.TwoLoop.Return.Difference.Fourth

