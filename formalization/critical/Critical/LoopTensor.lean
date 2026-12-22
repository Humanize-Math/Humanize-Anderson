import Critical.LoopProbes
import Critical.Coordinates

/-! Quadratic kinetic correction in the manuscript coordinates.
Symmetrization of the two opposite shifts and the factor (2π)²
are retained separately. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}
variable (m : UnitTorusMollifier) {C N δ : ℝ}
variable {q : ℝ}

def direction (i j : Fin 4) := if i=j then axis i else axis i+axis j

theorem direction_bound (i j : Fin 4) :
    squareSum (periodicFrequency 1 (direction i j)) ≤ 128 := by
  by_cases h : i=j
  · rw [direction,if_pos h,freq_sq]
    linarith only [unit_range.2]
  rw [direction,if_neg h,freq_two h]
  linarith only [unit_range.2]

def value (ε τ : ℝ) (Q : KineticMatrix) (i j : Fin 4) :=
  read m ε τ Q (direction i j)/(2*unit)

def tensor (ε τ : ℝ) (Q : KineticMatrix) : KineticMatrix :=
  Matrix.of (Critical.Coordinates.extract (value m ε τ Q))

variable {m}

theorem Probes.entry (h : Probes m ε τ Q N δ C) (i j : Fin 4) :
    |value m ε τ Q i j| ≤ C*N^(1/8:ℝ)/2 := by
  rw [value,abs_div,abs_of_pos (show 0 < 2*unit by linarith only [unit_range.1])]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0:ℝ) < 2)
    (by linarith only [unit_range.1])).trans
    (div_le_div_of_nonneg_right (h.size _ (direction_bound i j)) (by norm_num))

theorem Probes.tensor_bound (h : Probes m ε τ Q N δ C) (i j : Fin 4) :
    |tensor m ε τ Q i j| ≤ C*N^(1/8:ℝ) := by
  have ha := h.entry i j
  have hb := h.entry i i
  have hc := h.entry j j
  simp only [tensor,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · linarith only [hb,abs_nonneg (value m ε τ Q i i)]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]

theorem Probes.tensor_trace (h : Probes m ε τ Q N δ C) :
    |(tensor m ε τ Q).trace - d₀/4| ≤ C*N^(-δ) := by
  have he : d₀/4 = 1/(2*unit) := by unfold d₀ unit;ring
  have hu : 1 ≤ 2*unit := by linarith only [unit_range.1]
  simp only [Matrix.trace,Matrix.diag_apply,tensor,Matrix.of_apply,Critical.Coordinates.extract,
    if_true,value,direction,← Finset.sum_div,he]
  rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hu)]
  exact (div_le_self (abs_nonneg _) hu).trans h.trace

end Critical.TwoLoop.Return.Difference
