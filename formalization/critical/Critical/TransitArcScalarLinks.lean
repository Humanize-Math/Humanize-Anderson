import Critical.TransitArcScalarWick

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance arcLinkRates : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable {s t x y h A B : ℝ} {a L : Coordinates.Kinetic}


theorem oneLink_rate (L : Coordinates.Kinetic) (ht : 0 < t) (hu : t ≤ 1/12) :
    Summable (oneLink L t) ∧
    |(∑' k, oneLink L t k) - (3/8)*trMark L*continuum| ≤ 4*spreadCost*Real.sqrt t*‖L‖ := by
  obtain ⟨hs,he⟩ := slab_rate L 0 1 ht hu le_rfl (by norm_num : (1:ℝ) ≤ 2) (by norm_num)
  rw [show oneLink L t = slab L t 0 1 1 2 from funext (oneLink_eq L t)]
  refine ⟨hs,?_⟩
  rw [show edgeMoment 0 1 1 2 = 3/8 by norm_num [edgeMoment],
    show trMark L*continuum*(3/8) = (3/8)*trMark L*continuum by ring] at he
  exact he.trans_eq (by norm_num)

theorem twoLinks_rate (L : Coordinates.Kinetic) (ht : 0 < t) (hu : t ≤ 1/12) :
    Summable (twoLinks L t) ∧
    |(∑' k, twoLinks L t k) - (1/6)*trMark L*continuum| ≤ 40*spreadCost*Real.sqrt t*‖L‖ := by
  obtain ⟨hs,he⟩ := slab_rate L 1 (-1) ht hu le_rfl (by norm_num : (1:ℝ) ≤ 2) (by norm_num)
  obtain ⟨hs',he'⟩ := slab_rate L (-1) 3 ht hu (by norm_num) (by norm_num : (2:ℝ) ≤ 3) le_rfl
  have hc := hs.hasSum.add hs'.hasSum
  rw [show twoLinks L t = fun k => slab L t 1 (-1) 1 2 k + slab L t (-1) 3 2 3 k from
    funext (twoLinks_eq L t)]
  refine ⟨hc.summable,?_⟩
  rw [hc.tsum_eq]
  rw [show edgeMoment 1 (-1) 1 2 = 1/8 by norm_num [edgeMoment]] at he
  rw [show edgeMoment (-1) 3 2 3 = 1/24 by norm_num [edgeMoment]] at he'
  norm_num only [abs_neg,abs_one,abs_of_pos (by norm_num : (0:ℝ)<3)] at he he'
  rw [abs_le] at he he' ⊢
  constructor <;> linarith only [he,he']

def fixedTerm (L : Coordinates.Kinetic) (t : ℝ) (k : I) :=
  -(24*twoLinks L t k + 8*oneLink L t k) +
    if k = 0 then 3*trMark L*continuum else 0

theorem fixedTerm_rate (L : Coordinates.Kinetic) (ht : 0 < t) (hu : t ≤ 1/12) :
    Summable (fixedTerm L t) ∧
    |(∑' k, fixedTerm L t k) - 8*target (some L)| ≤ 992*spreadCost*Real.sqrt t*‖L‖ := by
  obtain ⟨h₁,h₁'⟩ := oneLink_rate L ht hu
  obtain ⟨h₂,h₂'⟩ := twoLinks_rate L ht hu
  have he := ((h₂.hasSum.mul_left 24).add (h₁.hasSum.mul_left 8)).neg.add
    (hasSum_ite_eq (0:I) (3*trMark L*continuum))
  refine ⟨he.summable,?_⟩
  unfold fixedTerm
  rw [he.tsum_eq,target]
  rw [abs_le] at h₁' h₂' ⊢
  constructor <;> linarith only [h₁',h₂']

end Critical.LinearFlow.Meter.Trace
