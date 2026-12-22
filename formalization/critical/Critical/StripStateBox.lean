import Critical.StripRecord
import Critical.StripStage

/-! Compact parameter boxes for the choice of a smooth field.
Both the moving physical state and the stored initial state of a
slot must be bounded. Only their matrix coordinates need be close. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {n : ℕ} {t a b M : ℝ} {x : Body}

def stateSize (n : ℕ) := 8+2*Real.exp (2*((n:ℝ)+1))

def stateBox (n : ℕ) : Set (ℝ × Body × Body) :=
  Icc (-(n:ℝ)-1) (-(n:ℝ)) ×ˢ closedBall (0:Body) (stateSize n) ×ˢ
    closedBall (0:Body) (stateSize n)

theorem compact_stateBox (n : ℕ) : IsCompact (stateBox n) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem Body.Inside.size (h : Inside M x) (hm : 1 ≤ M) (hu : M ≤ (n:ℝ)+1) :
    x ∈ closedBall (0:Body) (stateSize n) := by
  have hh : 1 ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (by simpa using hm)
  have he : 8 ≤ stateSize n := le_add_of_nonneg_right (by positivity)
  have hg : |x.2.1| ≤ 8 := by
    have hh' : 0 < Real.sqrt M := zero_lt_one.trans_le hh
    have hx : 0 ≤ x.2.1 := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans h.strength.1) hh'
    rw [abs_of_nonneg hx]
    exact (le_mul_of_one_le_right hx hh).trans (h.strength.2.trans
      (by linarith only [Real.pi_le_four]))
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs]
  refine max_le (h.mass.trans ?_) (max_le (hg.trans he)
    (h.matrix.trans (by linarith only [he])))
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8))
  gcongr

theorem Slot.box (hs : Slot n a b) (ht : t ∈ Icc a b) :
    t ∈ Icc (-(n:ℝ)-1) (-(n:ℝ)) ∧ 1 ≤ -t ∧ -t ≤ (n:ℝ)+1 := by
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hs.pos)
  have hh := hs.strip.1.trans ht.1
  have he := ht.2.trans hs.strip.2
  exact ⟨⟨hh,he⟩,by linarith only [he,h₀],by linarith only [hh]⟩

end Critical.Trajectory
