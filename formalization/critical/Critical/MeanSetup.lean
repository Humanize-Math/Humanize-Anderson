import Critical.MeanStep
import Critical.AlarmPriorMixed
import Critical.ContactSeedSurvey

/-! A single second-order allowance works for all the tail parameters.
The two tests of the mean and the mixed insertion are separate. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanSetupFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


def Scans (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (r : Contact.Rates) : Prop :=
  PrefixMixed W φ q m L B J r ∧
    ∃ e : TailRange, e.z ≤ 1 ∧ Covariance W φ m L B J (r.height φ β J) e ∧
      PointCut.PointStep W φ m L B J r e

def rateAt (l : ℝ) : Contact.Rates := ⟨max 1 l,le_max_left _ _⟩

theorem scans (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (d : Family m) (hb : 0 < B) (hK : 1 < (β/6)^(1/4:ℝ)*K) :
    ∀ᶠ l in atTop, Scans W φ m L B J (rateAt l) →
      ∃ e : TailRange, PeelControl W φ q m L B J (rateAt l) e ∧
        PrefixMode W φ q m L B J K (rateAt l) := by
  obtain ⟨D,_,h⟩ := pair_step W φ m L J d.profiles d.moving hb
  filter_upwards [eventually_ge_atTop D] with l hl
  rintro ⟨hm,e,he,hc,hp⟩
  have hf := first_step W φ m L B J _ d.profiles d.moving he hc
  have hh := PointCut.control hf hp (h _ e (hl.trans (le_max_right _ _)) he)
  obtain ⟨e',h'⟩ := hh.prefix
  exact ⟨e,hh,h'.mixedMode hb d hK hm (fun _ => hh.retained_anchors hb d)⟩

theorem alarm_budget (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/6)^(1/4:ℝ)*K ∧ 8*(10*β)*K < 1/100 := by
  let z := (β/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/6)]
    norm_num
  have hu : z ≤ 1/100 := by
    apply (pow_le_pow_iff_left₀ hz.le (by norm_num : (0:ℝ) ≤ 1/100)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [he]
    linarith
  refine ⟨2/z,(le_div_iff₀ hz).mpr (by linarith),?_,?_⟩
  · change 1 < z * (2/z)
    rw [mul_div_cancel₀ _ hz.ne']
    norm_num
  · rw [← mul_div_assoc,div_lt_iff₀ hz]
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hu 3) hz.le
    rw [← pow_succ,he] at hl
    linarith

end MeanPath
end Critical.Shield.Method
