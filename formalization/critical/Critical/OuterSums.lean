import Critical.StayOuter
import Critical.StaySums
import Critical.StayTrace

/-!
# Outer first-contact estimates at the original microscopic cutoff

At heat time ε²L the auxiliary parameter in the first-contact sums is
1/√L. The two powers of the unscaled short Green function cancel the
ε⁴ factor of the four-dimensional trace. Keeping the exact logarithm
in this estimate gives a bound uniform in the cutoff and matrix.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Setup
open PAM4D FixedMass Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} (a : Setup Ω)

def coeff (j : Grid 4) :=
  cutoffGreenSymbol (a.i.ε^2*a.i.length) (matrixSymbol a.G j)

def wave (j : Grid 4) :=
  freeHeatSymbol (a.i.ε^2*a.i.length) (matrixSymbol a.G j)

theorem coeff_pos (j : Grid 4) : 0 < a.coeff j :=
  cutoffGreenSymbol_pos (mul_pos (sq_pos_of_pos a.i.positive) a.i.length_pos)
    ((matrixHeat a.G a.cube).pos j)

theorem coeff_nonneg (j : Grid 4) : 0 ≤ a.coeff j := (a.coeff_pos j).le

theorem coeff_le_time (j : Grid 4) : a.coeff j ≤ a.i.ε^2*a.i.length :=
  cutoffGreenSymbol_le_time ((matrixHeat a.G a.cube).pos j)

theorem wave_pos (j : Grid 4) : 0 < a.wave j := freeHeatSymbol_pos _ _

theorem wave_nonneg (j : Grid 4) : 0 ≤ a.wave j := (a.wave_pos j).le

theorem wave_le_one (j : Grid 4) : a.wave j ≤ 1 :=
  freeHeatSymbol_le_one (mul_nonneg (sq_nonneg _) a.i.length_pos.le)
    ((matrixHeat a.G a.cube).pos j).le

theorem heat_repr (u : UnitTorusL2) (j : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.heat u) j =
      (a.wave j : ℂ) * (torusOperatorFourierBasis 1).repr u j := by
  rw [heat,torusFourierMultiplier_repr]
  rfl

/-- Bounded operator on L² underlying the domain-valued corrector. -/
def kernelOp : UnitTorusOperator :=
  torusFourierMultiplier (fun j => (a.coeff j : ℂ))
    (mul_nonneg (sq_nonneg _) a.i.length_pos.le) fun j => by
      rw [Complex.norm_real,Real.norm_of_nonneg (a.coeff_nonneg j)]
      exact a.coeff_le_time j

theorem kernelOp_repr (u : UnitTorusL2) (j : Grid 4) :
    (torusOperatorFourierBasis 1).repr (a.kernelOp u) j =
      (a.coeff j : ℂ) * (torusOperatorFourierBasis 1).repr u j := by
  rw [kernelOp,torusFourierMultiplier_repr]

theorem kernelOp_eq (u : UnitTorusL2) : a.kernelOp u = (a.K u : UnitTorusL2) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  rw [a.kernelOp_repr,a.K_repr]
  rfl

/-- Splitting off the first ε² units of heat does not require the
cutoff length to exceed one. -/
theorem coeff_split (j : Grid 4) :
    a.coeff j ≤ a.i.ε^2 + Real.exp (-a.i.ε^2*matrixSymbol a.G j)*a.coeff j := by
  have hm : 0 < matrixSymbol a.G j := (matrixHeat a.G a.cube).pos j
  have he : a.coeff j - Real.exp (-a.i.ε^2*matrixSymbol a.G j)*a.coeff j =
      cutoffGreenSymbol (a.i.ε^2) (matrixSymbol a.G j) * (1-a.wave j) := by
    unfold coeff wave cutoffGreenSymbol freeHeatSymbol
    ring
  apply sub_le_iff_le_add.mp
  rw [he]
  exact (mul_le_of_le_one_right (cutoffGreenSymbol_pos (sq_pos_of_pos a.i.positive) hm).le
    (sub_le_self _ (a.wave_nonneg j))).trans (cutoffGreenSymbol_le_time hm)

def sumCost : ℝ := 2*Stay.traceMass

theorem sumCost_nonneg : 0 ≤ sumCost :=
  mul_nonneg (by norm_num) Stay.traceMass_nonneg

private theorem traceCost : Stay.traceMass ≤ sumCost := by
  unfold sumCost
  linarith only [Stay.traceMass_nonneg]

private theorem log_length {L : ℝ} (hL : 1 ≤ L) :
    Real.log (1+L) ≤ 1+Real.log L := by
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hh := Real.log_le_log (by positivity) (show 1+L ≤ 2*L by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at hh
  linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem sum_bounds (hL : 1 ≤ a.i.length) (t : Finset (Grid 4)) :
    (∑ j ∈ t, (a.wave j)^2) ≤ sumCost/(a.i.ε^2*a.i.length)^2 ∧
    (∑ j ∈ t, a.coeff j * Real.exp (-a.i.ε^2*matrixSymbol a.G j)) ≤ sumCost/a.i.ε^2 ∧
    (∑ j ∈ t, (a.coeff j)^2 * Real.exp (-a.i.ε^2*matrixSymbol a.G j)) ≤
      sumCost*(1+Real.log a.i.length) := by
  have hs := sq_pos_of_pos a.i.positive
  have ht := mul_pos hs a.i.length_pos
  let r := (Real.sqrt a.i.length)⁻¹
  have hr : (r^2)⁻¹ = a.i.length := by
    unfold r
    rw [inv_pow,inv_inv,Real.sq_sqrt a.i.length_pos.le]
  have hsym (j) : Stay.greenSymbol a.G (a.i.ε^2) r j = a.coeff j / a.i.ε^2 := by
    rw [Stay.greenSymbol,div_eq_mul_inv (a.i.ε^2) (r^2),hr]
    rfl
  have h₁ := Stay.green_linear_bound zero_lt_one a.cube hs r t
  have h₂ := Stay.green_log_bound zero_lt_one a.cube hs r t
  simp only [hsym,hr,neg_mul,one_mul,div_one,Real.log_one,sub_zero] at h₁ h₂
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (sq_pos_of_pos ht),mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sq_nonneg _))
      ((Stay.massive_trace a.cube ht t).trans traceCost)
    intro j _
    rw [sq]
    exact mul_le_of_le_one_left (a.wave_nonneg j) (a.wave_le_one j)
  · rw [le_div_iff₀ hs,mul_comm,Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (h₁.trans traceCost)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (h₂.trans (mul_le_mul_of_nonneg_left (log_length hL)
      sumCost_nonneg))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
    ring

theorem sums : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} (a : Setup Ω), 1 ≤ a.i.length →
    ∀ t : Finset (Grid 4),
    (∑ j ∈ t, (a.wave j)^2) ≤ C/(a.i.ε^2*a.i.length)^2 ∧
    (∑ j ∈ t, a.coeff j * Real.exp (-a.i.ε^2*matrixSymbol a.G j)) ≤ C/a.i.ε^2 ∧
    (∑ j ∈ t, (a.coeff j)^2 * Real.exp (-a.i.ε^2*matrixSymbol a.G j)) ≤
      C*(1+Real.log a.i.length) :=
  ⟨sumCost,sumCost_nonneg,fun a => a.sum_bounds⟩

end Critical.Trajectory.FirstContact.Outer.Setup
