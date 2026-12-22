import Critical.JointScanInitial
import Critical.ContactSurveyDomain

/-! The admissible-record mass window supplies the microscopic
counterterm size uniformly. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 152000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T J f z₁ c M α : ℝ}


theorem size_record (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W φ q m L B J (v n).p) :
    Size W φ (L+1) B (|J| *(2*Real.pi)^2) v := by
  filter_upwards [hl.eventually_ge_atTop 1] with n hn
  obtain ⟨c,hc,h⟩ := (e n).born
  let i := (v n).p.i
  have hs : i.strength ≤ 2*Real.pi := by
    have hu : ∀ a : Course (Space Ω) m, AdmissibleRecord W φ q m L B J a →
        a.i.strength ≤ 2*Real.pi := by
      intro a ha
      obtain ⟨N,p,_,_,_,_,_,_,_,_,rfl⟩ := ha
      exact p.size.strength
    exact hu _ (e n)
  refine ⟨c,hc,hs,?_⟩
  have ht : 1 ≤ Real.sqrt i.length := Real.one_le_sqrt.mpr hn
  have ht' := zero_lt_one.trans_le ht
  have h₁ : |c-1| * i.ε^2 ≤ |J| *(i.strength/Real.sqrt i.length)^2 :=
    ((lt_div_iff₀ (sq_pos_of_pos i.positive)).mp h).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h₁ ht'.le).trans ?_
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_comm (i.strength^2),sq (Real.sqrt i.length),
    mul_div_mul_left _ _ ht'.ne']
  exact mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) ht).trans
    (pow_le_pow_left₀ i.coupling_pos.le hs 2)) (abs_nonneg _)

theorem record_changes (h : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B)
    (e : ∀ n, AdmissibleRecord W φ q m L B J (v n).p) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (hM : Tendsto (margin v) atTop (𝓝 M))
    (hmic : ∀ n, (v n).site.microscopic) (t : Timing v) (a : RareWeightedProbeFamily)
    (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1/4) (hm : Vanishing v a hα) :
    let b := Flux.early t a hα h₂
    Changes v M a hα (siteRaw W φ v b.left b.right) :=
  Boot.raw_changes h hl hb (fun n => (e n).origin) hlen hmv hz₁ hu ha hf hp M hmic t a hα h₁ h₂ hm
    (Faults.ceiling (fun n => (e n).origin.regular) hM) (by positivity) (size_record hlen e)

end Critical.Shield.Alarm.OffBall.Source.Boot
