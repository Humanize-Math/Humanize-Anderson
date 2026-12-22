import PaperAlignment.FormPeaks

/-! A uniformly finite set of cell labels for each layer and
integer ball. Unoccupied labels carry value zero. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open Classical Scan Mass Mass.Force

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {L B σ : ℝ}
variable {v : ℕ → Visit (supply P) scope} {hσ : 0 < σ} {ω : ℕ → Space Ω} {M : ℝ}



def slots (d m : ℕ) := ⌈3^4*(Real.exp (span d (m+1)))^4⌉₊

theorem slot_bound (u : Visit (supply P) scope) (d m : ℕ) :
    (inBall u d (m+1)).card ≤ slots d m := by
  refine (Finset.card_le_card (inBall_subset u d (by simp : (1:ℝ) ≤ m+1))).trans ?_
  exact Nat.cast_le.mp ((cells_count u d (span d (m+1))).trans (Nat.le_ceil _))

def encode (u : Visit (supply P) scope) (d m : ℕ) (i : ↥(inBall u d (m+1))) :
    Fin (slots d m) :=
  Fin.castLE (slot_bound u d m) ((inBall u d (m+1)).equivFin i)

theorem encode_injective (u : Visit (supply P) scope) (d m : ℕ) :
    Function.Injective (encode u d m) := by
  intro i j h
  apply (inBall u d (m+1)).equivFin.injective
  exact Fin.ext (congrArg (fun x : Fin (slots d m) => x.val) h)

def row (u : Visit (supply P) scope) (hσ : 0 < σ) (z : Space Ω)
    (d m : ℕ) (i : Fin (slots d m)) :=
  if h : i ∈ Set.range (encode u d m) then peak u d hσ h.choose.val z else 0

theorem row_nonneg (u : Visit (supply P) scope) (hσ : 0 < σ) (z : Space Ω)
    (d m : ℕ) (i : Fin (slots d m)) : 0 ≤ row u hσ z d m i := by
  unfold row
  split
  · exact peak_nonneg _ _ _ _ _
  · exact le_rfl

theorem row_apply (u : Visit (supply P) scope) (hσ : 0 < σ) (z : Space Ω)
    (d m : ℕ) (i : ↥(inBall u d (m+1))) :
    row u hσ z d m (encode u d m i) = peak u d hσ i.val z := by
  have h : encode u d m i ∈ Set.range (encode u d m) := ⟨i,rfl⟩
  rw [row,dif_pos h,encode_injective u d m h.choose_spec]

theorem row_sq (u : Visit (supply P) scope) (hσ : 0 < σ) (z : Space Ω) (d m : ℕ) :
    ∑ i, row u hσ z d m i ^ 2 = energy u hσ d (m+1) z := by
  symm
  unfold energy
  rw [← Finset.sum_attach (inBall u d (m+1))]
  refine Fintype.sum_of_injective (encode u d m) (encode_injective u d m) _ _ ?_ ?_
  · intro i hi
    rw [row,dif_neg hi]
    norm_num
  · intro i
    rw [row_apply]

end Critical.Shield.Alarm.OffBall.Source.Rows