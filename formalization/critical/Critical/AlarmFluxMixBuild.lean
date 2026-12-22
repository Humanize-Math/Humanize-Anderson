import Critical.AlarmFluxMixSlots
import Critical.AlarmFluxMixBlock

/-! The two input columns alone need fourth moments. Their two
velocities are estimated by inserting the same deterministic link. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

open Mass.Force

def FourthSlot (ν : Measure (Space Ω)) (V : Space Ω → UnitTorusOperator) (x A : ℝ) :=
  Fourth ν (raw (Force.eighth x) ∘ V) (Real.exp x) A

structure Base (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (x H b : ℝ) : Prop where
  ordinary : Deck W φ v j x H b ((full v).field j x)
  mark : Deck W φ v j x H b (patchField v j x)
  original : Deck W φ v j x H b ((full v).velocity j x)
  mixed : Deck W φ v j x H b (pulseField v j x)

namespace Base

theorem original_eq (d : Base W φ v j x H b) :
    raw (Force.eighth x) ∘ (full v).velocity j x =
    (fun z => Source.triple (Gaussian.link v.p.a x) (raw (Force.eighth x) ((full v).field j x z))) :=
  funext fun z => velocity_pair _ _ _ (d.ordinary.field.sym z) (d.ordinary.real z)

theorem mixed_eq (d : Base W φ v j x H b) :
    raw (Force.eighth x) ∘ pulseField v j x =
    (fun z => mixedSlot (Gaussian.link v.p.a x) (raw (Force.eighth x) ((full v).field j x z))
      (raw (Force.eighth x) (patchField v j x z))) := by
  funext z
  have he := Mark.mixed_eq v.p.a x _ _ (d.ordinary.field.sym z) (d.ordinary.real z)
    (d.mark.field.sym z) (d.mark.real z) 1
  rwa [one_smul,one_smul] at he

theorem thin {C : ℝ} (h : Deck W φ v j x H b V) (ha : 0 ≤ A) (he : A ≤ C)
    (hs : Second (supply P) (raw (Force.eighth x) ∘ V) (Real.exp x) A) :
    Thin W φ v j x H b C V :=
  ⟨h,fun p q => (hs p q).trans (pow_le_pow_left₀ ha he 2)⟩

private theorem combine {t R T K : ℝ} (ht : 0 < t) (hk : T*(R*R) ≤ K) (i j : ℕ) :
    T*(R*t^i * (R*t^j)) ≤ K*t^(i+j) := by
  rw [pow_add, mul_mul_mul_comm R _ R,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem build {c R : ℝ} (hc : 0 < c) (hd : 0 ≤ D) (hh : 0 ≤ H) (hb : 0 < b) (hr : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s : Course (Space Ω) m → Prop}
    {v : Visit (law P : Measure (Space Ω)) s} {j : ℕ} {x : ℝ},
      Link (Gaussian.link v.p.a x) (Real.exp x) D c → Base W φ v j x H b →
      FourthSlot (supply P) ((full v).field j x) x (R*tiny v.p.i.length^255) →
      FourthSlot (supply P) (patchField v j x) x (R*tiny v.p.i.length^8) →
      Four W φ v j x H b K := by
  obtain ⟨T,hT,ht⟩ := second_transfer hc hd
  let K := R + 2*T*(R*R)
  have hk : R ≤ K := le_add_of_nonneg_right (by positivity)
  have hu : 2*T*(R*R) ≤ K := le_add_of_nonneg_left hr.le
  have hv : T*(R*R) ≤ K := (mul_le_mul_of_nonneg_right
    (by linarith only [hT] : T ≤ 2*T) (by positivity)).trans hu
  refine ⟨K,hr.trans_le hk,?_⟩
  intro s v j x hL d h g
  have hp := tiny_pos v.p.i.length_pos
  have h₁ := d.ordinary.measurable
  have h₂ := d.mark.measurable
  have hf := fun z (p : space) => d.ordinary.size hh hb z p.1 p.2
  have hg := fun z (p : space) => d.mark.size hh hb z p.1 p.2
  have ha : 0 < R*tiny v.p.i.length^255 := by positivity
  have ha' : 0 < R*tiny v.p.i.length^8 := by positivity
  have hw := Real.exp_pos x
  have h₃ := Fourth.second h h₁ hf hw ha
  have h₄ := Fourth.second g h₂ hg hw ha'
  obtain ⟨h₅,h₆⟩ := ht hw ha ha' hL h₁ h₂ hf hg h g
  refine ⟨thin d.ordinary ha.le (mul_le_mul_of_nonneg_right hk (by positivity)) h₃,
    thin d.mark ha'.le (mul_le_mul_of_nonneg_right hk (by positivity)) h₄,
    thin d.original (by positivity) (combine hp hv 255 255) ?_,
    thin d.mixed (by positivity) (combine hp hu 255 8) ?_⟩
  · rw [d.original_eq]
    exact h₅
  rw [d.mixed_eq]
  exact h₆

end Base

end Critical.Shield.Alarm.OffBall.Source.Mark

