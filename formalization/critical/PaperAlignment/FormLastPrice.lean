import PaperAlignment.FormLastRange
import PaperAlignment.FormLastCells

/-! Prefix windows at the observation, including its current end. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance latestPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

open Removal

def excess (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (f : ℕ → Frame Ω m) (x : ℕ → ℝ) (hσ : 0 < σ) (D A p c : ℝ)
    (j n : ℕ) :=
  restore W ⁻¹' crowded (f n) (x n) hσ (debit D A (p+1) c (Nat.unpair j).2)
    (Nat.unpair j).1 (Nat.unpair j).2

theorem price_all (hm : m.Profiles) (hx : Along f x)
    (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (ho : ∀ᶠ n in atTop, (f n).a.Origin W φ L B)
    (hs : Tail P f x hσ c) (hu' : σ ≤ 1/16) (hc : 0 < c) (p : ℝ) :
    ∃ C D A : ℝ, 0 ≤ C ∧ 1024 ≤ D ∧ 0 ≤ A ∧
      (∀ᶠ n in atTop, ∀ i ω, peak (f n) (x n) hσ i ω ≤ C) ∧
        Cheap P f p (excess W f x hσ D A p c) := by
  obtain ⟨H,b,N,hH,hb,hf⟩ := ArcRead.last_source W φ m L B hm hσ hu'
  obtain ⟨D,hd,he⟩ := reach hH hb
  let A := 4*m.separation φ L B
  have ha : 0 ≤ A := mul_nonneg (by norm_num) (m.separation_pos φ L B).le
  refine ⟨H*OffBall.Source.loss b,D,A,mul_nonneg hH (loss_nonneg _),hd,ha,?_,?_⟩
  · filter_upwards [hl.eventually_ge_atTop N,ho] with n hn h i ω
    exact Rows.uniform (Real.exp_pos _) hH hb (hf h hn (f n).inside (hx n))
      (ArcRead.real_last h (f n).inside (hx n)) _ _
  intro j
  let k := (Nat.unpair j).2
  let u := (Nat.unpair j).1
  filter_upwards [hl.eventually_ge_atTop N,ho,hs k,hl.eventually (payment hc (p+1) u k)]
    with n hn h ht hpay
  have h₀ : 0 ≤ D := by linarith
  have hu : 1024 ≤ D*(1+k) :=
    hd.trans (le_mul_of_one_le_right h₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hp := price_pos hd ha k
  have hpad := pad_tape (x := x n) h (f n).inside
    (((f n).a.r.step _ (f n).inside).1.trans (ArcRead.timing (f n).inside (hx n)).1)
  have hu' : 2*(2*(D*(1+k)*Real.exp (x n))+
      m.padding φ (f n).a.i (f n).a.r (f n).j) ≤ Rows.price D A k*Real.exp (x n) := by
    unfold Rows.price A
    linarith only [hpad]
  have hw := unit (g := f n) (hx n)
  have hF := hf h hn (f n).inside (hx n)
  have hr := ArcRead.real_last h (f n).inside (hx n)
  have hh := Rows.localized (w := Real.exp (x n)) (c := c*level k^2) (N := (f n).a.i.length)
    (Real.exp_pos _) hw hH hb hu hF hr (f n).inside hp hu' (he k)
    ht (grid (x n)) (cells (f n) (x n) u) (quota (p+1) c k)
  refine (transfer (Real.exp_pos _) hF hr (grid (x n)).center (cells (f n) (x n) u)
    (debit D A (p+1) c k) (3*level k)).le.trans (hh.trans ?_)
  rw [show p+2 = p+1+1 by ring]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (cells_count _ _ hw _) _) (Real.exp_pos _).le).trans hpay

end FinalRow
end Critical.Shield.Alarm.Selection
