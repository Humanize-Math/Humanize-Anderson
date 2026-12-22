import PaperAlignment.FormLastCells

/-! Observation cells and their extension by zero to a fixed finite set. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance latestSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace FinalRow

open Classical OffBall.Source.Rows

open RealAxis.HeatSymbol
variable {σ D A c : ℝ} {hσ : 0 < σ}
variable {g : Frame Ω m} {x : ℕ → ℝ}

variable {M : ℝ}

def inBall (u : Frame Ω m) (t M : ℝ) :=
  Finset.univ.filter (fun i => dist u.center ((grid t).center i) ≤ (M+1)*Real.exp t)

def energy (u : Frame Ω m) (t : ℝ) (hσ : 0 < σ) (M : ℝ) (z : Space Ω) :=
  ∑ i ∈ inBall u t M, peak u t hσ i z ^ 2

theorem inBall_subset (u : Frame Ω m) (t : ℝ) (hm : 1 ≤ M) :
    inBall u t M ⊆ cells u t (span 0 M) := by
  have ha : 2+M ≤ Real.exp (span 0 M : ℝ) := by
    rw [span,zero_add]
    exact (Real.log_le_iff_le_exp (by linarith : 0 < 2+M)).mp (Nat.le_ceil _)
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Metric.mem_ball.mpr ?_⟩
  exact lt_of_le_of_lt (Finset.mem_filter.mp hi).2
    (mul_lt_mul_of_pos_right (by linarith only [ha]) (Real.exp_pos _))

theorem slot_bound (u : Frame Ω m) (t : ℝ) (ht : Real.exp t ≤ 1) (l : ℕ) :
    (inBall u t (l+1)).card ≤ slots 0 l := by
  refine (Finset.card_le_card (inBall_subset u t (by simp : (1:ℝ) ≤ l+1))).trans ?_
  exact Nat.cast_le.mp ((cells_count u t ht (span 0 (l+1))).trans (Nat.le_ceil _))

def encode (u : Frame Ω m) (t : ℝ) (ht : Real.exp t ≤ 1) (l : ℕ) (i : ↥(inBall u t (l+1))) :
    Fin (slots 0 l) :=
  Fin.castLE (slot_bound u t ht l) ((inBall u t (l+1)).equivFin i)

theorem encode_injective (u : Frame Ω m) (t : ℝ) (ht : Real.exp t ≤ 1) (l : ℕ) :
    Function.Injective (encode u t ht l) := by
  intro i j h
  apply (inBall u t (l+1)).equivFin.injective
  exact Fin.ext (congrArg (fun x : Fin (slots 0 l) => x.val) h)

def row (u : Frame Ω m) (t : ℝ) (ht : Real.exp t ≤ 1) (hσ : 0 < σ) (z : Space Ω)
    (l : ℕ) (i : Fin (slots 0 l)) :=
  if h : i ∈ Set.range (encode u t ht l) then peak u t hσ h.choose.val z else 0

theorem row_nonneg (u : Frame Ω m) (t : ℝ) (ht : Real.exp t ≤ 1) (hσ : 0 < σ) (z : Space Ω)
    (l : ℕ) (i : Fin (slots 0 l)) : 0 ≤ row u t ht hσ z l i := by
  unfold row
  split
  · exact peak_nonneg _ _ _ _ _
  · exact le_rfl

theorem row_apply (u : Frame Ω m) (t : ℝ) (ht : Real.exp t ≤ 1) (hσ : 0 < σ) (z : Space Ω)
    (l : ℕ) (i : ↥(inBall u t (l+1))) :
    row u t ht hσ z l (encode u t ht l i) = peak u t hσ i.val z := by
  have h : encode u t ht l i ∈ Set.range (encode u t ht l) := ⟨i,rfl⟩
  rw [row,dif_pos h,encode_injective u t ht l h.choose_spec]

theorem row_sq (u : Frame Ω m) (t : ℝ) (ht : Real.exp t ≤ 1) (hσ : 0 < σ) (z : Space Ω) (l : ℕ) :
    ∑ i, row u t ht hσ z l i ^ 2 = energy u t hσ (l+1) z := by
  symm
  unfold energy
  rw [← Finset.sum_attach (inBall u t (l+1))]
  refine Fintype.sum_of_injective (encode u t ht l) (encode_injective u t ht l) _ _ ?_ ?_
  · intro i hi
    rw [row,dif_neg hi]
    norm_num
  · intro i
    rw [row_apply]

end FinalRow
end Critical.Shield.Alarm.Selection
