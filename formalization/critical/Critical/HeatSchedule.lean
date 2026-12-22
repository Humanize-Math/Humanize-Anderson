import Critical.ReadoutBudget
import Critical.ReadoutHeat
import Critical.ReadoutSymbols

/-! The fixed sequence of observables in §14. At the finitely many
indices where the two heat times are not separated we use half the cap
as observation radius. The readout along the tail is unchanged. -/
noncomputable section
namespace Critical.Readout
open Filter Topology
open ReadoutHeat
set_option maxHeartbeats 850000

structure Schedule (c : ℝ) where
  n : ℕ
  b : ℝ
  β : ℝ
  ι : ℝ
  positive : 0 < ι
  damping : ι < β
  intermediate : β < b
  margin : 16*b + 4*β + 4*ι < c/2

namespace Schedule
variable {c : ℝ} (s : Schedule c) (j : ℕ)

def d := Real.exp (-s.β*scale j)
def z := Real.exp (-s.ι*scale j)
def r := if 2*Real.exp (-s.b*scale j)^2 ≤ (s.d j)^2
    then Real.exp (-s.b*scale j) else s.d j/2

theorem hd : 0 < s.d j := Real.exp_pos _
theorem hz : 0 < s.z j := Real.exp_pos _
theorem hr : 0 < s.r j := by
  unfold r
  split
  · exact Real.exp_pos _
  · exact half_pos (s.hd j)

theorem sep : 2*s.r j^2 ≤ s.d j^2 := by
  unfold r
  split
  · assumption
  · nlinarith [sq_nonneg (s.d j)]

def data : Data :=
  heatData s.n (s.β*scale j) (s.r j) (s.d j) (s.z j) (s.hr j) (s.hd j)
    (s.sep j) (s.hz j) (X (s.r j)) (realX (s.r j))
    (C (s.r j)) (Cpos (s.r j)) (smooth (s.hr j))

theorem contract : ‖(s.data j).P‖ ≤ 1 := Phalf_norm (s.hr j)

def budget : Budget s.data c where
  b := s.b
  β := s.β
  ι := s.ι
  H := max 2 ((Nat.factorial 8 : ℝ)*2^8)
  n := s.n
  positive := s.positive
  damping := s.damping
  intermediate := s.intermediate
  nonneg := le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _)
  margin := s.margin
  physical := by
    filter_upwards [separated s.intermediate] with i hi
    refine ⟨rfl,rfl,?_,rfl,?_,?_,?_⟩
    · exact if_pos hi
    · exact heatData_K _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · exact (heatData_massNorm s.n (s.β*scale i) (s.r i) (s.d i) (s.z i)
        (s.hr i) (s.hd i) (s.sep i) (s.hz i) (X (s.r i)) (realX (s.r i))
        (C (s.r i)) (Cpos (s.r i)) (smooth (s.hr i))).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end Schedule
end Critical.Readout
