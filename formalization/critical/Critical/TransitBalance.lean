import Critical.TransitBalanceVisit

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance transitBalanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan


namespace Half
variable {A ρ : ℝ} {f : ℕ}

theorem balance
    (bounds : SurveyBounds W φ m (L+1) B (Domain W φ m L B J A) H)
    (h : SurveyRange W φ m L B J (Domain W φ m L B J A) rates e)
    (hb : 0 < B) (hρ : ρ < 1/2) (hd : LateCost P (Domain W φ m L B J A) ρ) :
    OnCourses W φ m L B J A (fun b => |b.massFactor P - b.quarter| ≤ b.i.length^(-ρ)/16) := by
  obtain ⟨d⟩ := bounds.family
  obtain ⟨T,ht⟩ := bounds.trust
  obtain ⟨S,hs⟩ := eventually_atTop.1
    (Mark.normalized_price W φ m L J hb d.profiles d.moving hρ)
  let D := Domain W φ m L B J A
  rw [OnCourses,eventually_atTop]
  by_contra! hfail
  have hh (n : ℕ) : ∃ v : Visit (law P : Measure (Space Ω)) D,
      (n:ℝ) ≤ v.p.i.length ∧ S ≤ v.p.i.length ∧ v.j+1 = v.p.r.k ∧
        |v.p.x| ≤ 1/Real.sqrt v.p.i.length ∧ v.Trusted ∧
        v.p.safe (law P : Measure (Space Ω)) v.j ∧
        v.p.i.length^(-ρ)/16 < |v.p.massFactor P-v.p.quarter| := by
    obtain ⟨M,hM,b,hm,hu,hx⟩ := hfail (max T (max S n))
    obtain ⟨h₁,h₂,h₃⟩ := (show T ≤ b.i.length ∧ S ≤ b.i.length ∧ (n:ℝ) ≤ b.i.length by
      rwa [hm,← max_le_iff,← max_le_iff])
    obtain ⟨v,hv,hj,he,hf⟩ := terminal_visit (scope := D) (bounds.origin b hu.1) hu.1
      (ht b hu.1 h₁)
    refine ⟨v,?_,?_,?_,?_,he,hf,?_⟩ <;> rw [hv]
    · exact h₃
    · exact h₂
    · exact hj
    · exact hu.2
    · exact hx
  choose v hn hs' hj hx he hf hgap using hh
  have hl : Tendsto (length v) atTop atTop :=
    tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  obtain ⟨n,ho⟩ := (weighted h hρ hd d.profiles hl he hj hx).exists
  have hu := hs _ (hs' n) (v n) (h.record _ (v n).allowed) rfl (hj n) (hx n) (hf n)
  have hc : (v n).p.i.length^ρ * |(v n).p.massFactor P - (v n).p.quarter| ≤ 1/16 :=
    hu.trans ((add_le_add le_rfl ho).trans_eq (by norm_num))
  apply (not_le.mpr (hgap n))
  have hp := (v n).p.i.length_pos
  rw [Real.rpow_neg hp.le,show ((v n).p.i.length^ρ)⁻¹/16 =
    (1/16)/(v n).p.i.length^ρ by ring,le_div_iff₀ (Real.rpow_pos_of_pos hp _),mul_comm]
  exact hc

theorem Readings.of_cost
    (bounds : SurveyBounds W φ m (L+1) B (Domain W φ m L B J A) H)
    (h : SurveyRange W φ m L B J (Domain W φ m L B J A) rates e)
    (hb : 0 < B) (hρ : ρ < 1/2) (hd : LateCost P (Domain W φ m L B J A) ρ)
    (hl : OnCourses W φ m L B J A (fun b => b.LocalFourth P f))
    (hg : OnCourses W φ m L B J A (fun b => b.PlainFourth P f)) :
    Readings W φ m L B J A ρ f :=
  ⟨hl,hg,Half.balance bounds h hb hρ hd⟩

end Half
end Critical.Shield.Method

