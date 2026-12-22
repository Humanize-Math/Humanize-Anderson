import PaperAlignment.FormLastField
import PaperAlignment.FormActualPick

/-! Prefix windows at the observation, including its current end. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance latestRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def AtCap (φ : UnitTorusMollifier) (rates : Contact.Rates) (P : ProbabilityMeasure Ω)
    (J : ℝ) (g : Frame Ω m) (x : ℝ) :=
  let t := coupling g.a.i.strength g.a.i.ε
  nearCap g.a P (rates.height φ β J * t^2) t (g.j+1) x

theorem unit {y : ℝ} (hy : y ∈ g.a.r.arc (g.j+1)) : Real.exp y ≤ 1 :=
  le_of_sq_le_sq (by rw [one_pow]; exact (ArcRead.timing g.inside hy).2.2) zero_le_one

def Tail (P : ProbabilityMeasure Ω) (f : ℕ → Frame Ω m) (x : ℕ → ℝ) (hσ : 0 < σ) (c : ℝ) :=
  ∀ k : ℕ, ∀ᶠ n in atTop, ∀ o : UnitTorus,
    (supply P).real {ω | level k < Rows.score (mul_pos hσ (Mass.pos (x n)))
      (Real.exp (x n)) (courseField (f n).a ((f n).j+1) (x n)) o ω} ≤
      Real.exp (-(c*level k^2)*(f n).a.i.length)

theorem tail (hp : PaperPrefixAt W φ m L B T rates) (hx : Along f x)
    (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (ha : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates)
    (ht : ∀ᶠ n in atTop, AtCap φ rates P J (f n) (x n))
    (hσ : 0 < σ) (hu : σ ≤ 1/16) :
    ∃ c : ℝ, 0 < c ∧ Tail P f x hσ c := by
  obtain ⟨c,hc,hw⟩ := hp hσ hu J 1 le_rfl
  refine ⟨c,hc,?_⟩
  intro k
  filter_upwards [hl.eventually hw,ha,ht,hl.eventually_ge_atTop (1:ℝ),
    hl.eventually ((tendsto_roughThreshold_atTop_zero (2*Real.pi) 4).eventually
      (ge_mem_nhds (level_pos k)))] with n hn hm ht' hn' hk o
  have hh := (hn (f n).a rfl hm.1 ((f n).j+1) (f n).inside).2 (x n) (hx n) ht'
  have he := hh.2 o (level k) ⟨(threshold_upper hm.1 hn').trans hk,level_le k⟩
  refine he.trans_eq ?_
  congr 1
  ring

end FinalRow
end Critical.Shield.Alarm.Selection
