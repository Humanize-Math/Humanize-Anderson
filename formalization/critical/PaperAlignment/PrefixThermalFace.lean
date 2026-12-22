import PaperAlignment.PrefixThermalIncoming
import PaperAlignment.PrefixThermalOutgoing
import Critical.PairPostRates
import Critical.MeanOutgoing

/-! First and second cumulant heights for the jump of the actual modified operator. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance thinFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

open Scan Boot Force

theorem jump_charge_σ {n C : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (h : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v))
    (hs : SlotBound_σ (supply P) (incoming v) (decision v) 2 C)
    (hd : Force.Changes_σ (supply P) (courseField v.p (v.j+1) (decision v)) (incoming v)
      (decision v) 2 (n^(-6:ℝ))) :
    Height (n := 2) (decision v) (replaceCost 2 C 1 * tiny n^3072)
      (fun z => tensor_σ (supply P) (courseField v.p (v.j+1) (decision v)) (decision v) z -
        tensor_σ (supply P) (incoming v) (decision v) z) := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  rw [← tiny_3072 hp] at hd
  have hc := hs.difference (slot_meas_σ (p.measurable h) _) (by decide)
    (by positivity : 0 ≤ tiny n^3072) ((pow_le_one₀ ht.le (tiny_small hn)).trans hC) hd
  have he : replaceCost 2 C (tiny n^3072) = replaceCost 2 C 1 * tiny n^3072 := by
    unfold replaceCost
    ring
  rwa [he] at hc

theorem jump_charge_one_σ {n C : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C) (h : v.p.Origin W φ L B)
    (p : Post v.p v.j (decision v))
    (hs : SlotBound_σ (supply P) (incoming v) (decision v) 2 C)
    (hd : Force.Changes_σ (supply P) (courseField v.p (v.j+1) (decision v)) (incoming v)
      (decision v) 2 (n^(-6:ℝ))) :
    Height (n := 1) (decision v) (replaceCost 1 C 1 * tiny n^3072)
      (fun z => tensor_σ (supply P) (courseField v.p (v.j+1) (decision v)) (decision v) z -
        tensor_σ (supply P) (incoming v) (decision v) z) := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  rw [← tiny_3072 hp] at hd
  have hs' : SlotBound_σ (supply P) (incoming v) (decision v) 1 C := by
    refine ⟨hs.positive,hs.meas,?_⟩
    intro u
    exact (eLpNorm_le_eLpNorm_of_exponent_le (μ := supply P) (by norm_num : ((1:ℕ):ℝ≥0∞) ≤ ((2:ℕ):ℝ≥0∞))
      (hs.meas u).aestronglyMeasurable).trans (hs.bound u)
  have hd' : Force.Changes_σ (supply P) (courseField v.p (v.j+1) (decision v)) (incoming v)
      (decision v) 1 (tiny n^3072) := by
    intro u
    exact (eLpNorm_le_eLpNorm_of_exponent_le (μ := supply P) (by norm_num : ((1:ℕ):ℝ≥0∞) ≤ ((2:ℕ):ℝ≥0∞))
      ((slot_meas_σ (p.measurable h) _ u).sub (hs.meas u)).aestronglyMeasurable).trans (hd u)
  have hc := hs'.difference (slot_meas_σ (p.measurable h) _) (by decide)
    (by positivity : 0 ≤ tiny n^3072) ((pow_le_one₀ ht.le (tiny_small hn)).trans hC) hd'
  have he : replaceCost 1 C (tiny n^3072) = replaceCost 1 C 1 * tiny n^3072 := by
    unfold replaceCost
    ring
  rwa [he] at hc


end Critical.Shield.Alarm.OffBall.Source
