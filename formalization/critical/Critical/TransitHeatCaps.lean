import Critical.TransitHeatLedger
import Critical.TransitHeatCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatCapsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

private theorem sum_floor {j : ℕ} (F : ℕ → ℝ) (hf : ∀ i, 0 ≤ F i)
    (l : ℕ) (hl : l ≤ j) :
    F l ≤ ∑ i : Fin (j+1), F i :=
  Finset.single_le_sum (f := fun i : Fin (j+1) => F i)
    (fun i _ => hf i) (Finset.mem_univ (⟨l,Nat.lt_succ_of_le hl⟩ : Fin (j+1)))

namespace Room

variable (h : s.Room w) {Q H : ℝ} {v : Input} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def faceReserve (m : Method q.setup) (H A : ℝ) :=
  Real.exp ((historyExponent m+22+|H|)*A)

/-- A single integrable envelope for every stage up to j. No independence
between the stages or norm-measurability of a bare noise multiplier is used. -/
theorem window_cap (ha : s.Account Q) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A)) (hj : j ≤ s.grid.k)
    (hU : ∀ l ≤ j, Cost ν₀ (fun z => ‖U l z‖^2) (Real.exp (H*A))) :
    ∃ Z : (ℕ → Ω) → ℝ,
      Cost ((ν₀).restrict (h.safe j)) (fun z => Z z^2)
        (((j+1:ℕ):ℝ)*(2*(1+faceReserve m H A+faceReserve m H A))) ∧
      (∀ z l, l ≤ j → ‖Shot.combined h v U z l‖ ≤ Z z) ∧
      (∀ z l (hl : l < j), ‖h.faceKernel (hl.trans_le hj) v U z‖ ≤ (Q^3)^14 * Z z) := by
  let μ := (ν₀).restrict (h.safe j)
  let R := faceReserve m H A
  have hr : 0 ≤ R := (Real.exp_pos _).le
  have ht (l) (hl : l ≤ j) :
      Cost μ (fun z => ‖h.jet v s.surface l z‖^2) R := by
    refine ((jet_crude h ha hw (hl.trans hj) hv).restrict (fun _ => sq_nonneg _)
      (Measure.restrict_mono (h.heat_safe hl) le_rfl)).increase (Real.exp_pos _).le ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg H)) s.pos.le)
  have hu (l) (hl : l ≤ j) : Cost μ (fun z => ‖U l z‖^2) R := by
    refine ((hU l hl).restrict (fun _ => sq_nonneg _) Measure.restrict_le_self).increase
      (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (by linarith only [historyExponent_nonneg m,le_abs_self H]) s.pos.le
  let F (l : ℕ) (z : ℕ → Ω) :=
    2^2*((1:ℝ)^2 + ‖h.jet v s.surface l z‖^2 + ‖U l z‖^2)
  have hf (l : ℕ) (z) : (1 + ‖h.jet v s.surface l z‖ + ‖U l z‖)^2 ≤ F l z := by
    unfold F
    linarith only [sq_nonneg (1-‖h.jet v s.surface l z‖),sq_nonneg (1-‖U l z‖),
      sq_nonneg (‖h.jet v s.surface l z‖-‖U l z‖),sq_nonneg ‖h.jet v s.surface l z‖,
      sq_nonneg ‖U l z‖]
  have h₀ : Cost μ (fun _ => (1:ℝ)^2) 1 :=
    (show Cost ν₀ (fun _ => (1:ℝ)^2) 1 from ⟨integrable_const _,by simp⟩).restrict
      (fun _ => sq_nonneg _) Measure.restrict_le_self
  have hh (l : Fin (j+1)) : Cost μ (F l.val) (2*(1+R+R)) := by
    have hl := Nat.le_of_lt_succ l.isLt
    exact bill_scale (bill_add (bill_add h₀ (ht _ hl) zero_le_one hr)
      (hu _ hl) (by positivity) hr) 2
  let Z (z : ℕ → Ω) := Real.sqrt (∑ l : Fin (j+1), F l z)
  have he (z) (l : ℕ) (hl : l ≤ j) : 1 + ‖h.jet v s.surface l z‖ + ‖U l z‖ ≤ Z z := by
    have hb := sum_floor (fun i => F i z) (fun i => (sq_nonneg _).trans (hf i z)) l hl
    exact Real.le_sqrt_of_sq_le ((hf l z).trans hb)
  refine ⟨Z,?_,?_,?_⟩
  · have hs (z) : Z z^2 = ∑ l : Fin (j+1), F l z :=
      Real.sq_sqrt (Finset.sum_nonneg fun l _ => (sq_nonneg _).trans (hf l z))
    simp_rw [hs]
    have hs' := bill_sum hh
    rw [Fintype.card_fin] at hs'
    exact hs'
  · intro z l hl
    exact (norm_add_le (h.jet v s.surface l z) (U l z)).trans ((by linarith : ‖h.jet v s.surface l z‖+‖U l z‖ ≤
      1+‖h.jet v s.surface l z‖+‖U l z‖).trans (he z l hl))
  intro z l hl
  have := ha.pos
  exact (h.window_bound (hl.trans_le hj) ha hA hv z (h.jet v s.surface l z) (U l z)).trans
    (mul_le_mul_of_nonneg_left (he z l hl.le) (by positivity))

end Room

end Gauge
end Critical.Shield.Method.Vary
