import Critical.JointHighFiniteLaw

/-! The projection problem is confined to sequences with a diverging
number of earlier changes. No hypothesis is made at the first
microscopic levels. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut
open Point.High Set

def LongStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∀ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K → t ∈ Ioc 0 e.z →
    Tendsto (fun n => (v n).N) atTop atTop → Tendsto (fun n => (v n).z) atTop (𝓝 t) →
    (∀ n, (v n).Valid W φ L B J rates e K) →
    Tendsto (fun n => (v n).j) atTop atTop →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Look.Identifies W φ (v ∘ σ) (e.c*t^2) (Look.budget rates)

theorem LongStep.frozen (hs : LongStep W φ m L B J rates e) (hm : MovingProbes m)
    (hu : e.z ≤ 1) (hc : e.c < 3) :
    FrozenProfiles W φ m L B J rates e (Look.budget rates) := by
  intro K t v hK ht hN hz hv
  by_cases hj : Tendsto (fun n => (v n).j) atTop atTop
  · obtain ⟨ρ,hρ,hr⟩ := Look.subsequence hv hN hm
    obtain ⟨σ,hσ,f,g,bad,hb,hh⟩ := hs K t (v ∘ ρ) hK ht (hN.comp hρ.tendsto_atTop)
      (hz.comp hρ.tendsto_atTop) (fun n => hv _) (hj.comp hρ.tendsto_atTop)
    let d := (hr σ hσ f g).tests (e.c*t^2) bad hb
    refine ⟨ρ ∘ σ,hρ.comp hσ,d,?_⟩
    intro θ ω h hθ hhs
    exact hh θ ω h hθ.mono hθ.small hhs hθ.limit hθ.avoid
  have hd : ∃ d : ℕ, ∃ᶠ n in atTop, (v n).j ≤ d := by
    by_contra ht
    refine hj (tendsto_atTop.mpr fun d => ?_)
    exact (not_frequently.mp (not_exists.mp ht d)).mono fun _ hn => (lt_of_not_ge hn).le
  obtain ⟨d,hd⟩ := hd
  obtain ⟨ρ,hρ,hr⟩ := extraction_of_frequently_atTop hd
  have hp : e.c*t^2 < 3 :=
    (mul_le_of_le_one_right e.rate.le (pow_le_one₀ ht.1.le (ht.2.trans hu))).trans_lt hc
  obtain ⟨s,h⟩ := Look.finite_law (v := v ∘ ρ) (fun n => hv _) (hN.comp hρ.tendsto_atTop) hr hp
  exact ⟨ρ,hρ,s,fun θ ω f hθ _ _ => h θ ω f hθ⟩

theorem LongStep.profiles (hs : LongStep W φ m L B J rates e) (hm : MovingProbes m)
    (hu : e.z ≤ 1) (hc : e.c < min (β/4) 3) :
    PointCut.Profiles W φ m L B J rates e (Look.budget rates) β⁻¹ :=
  (hs.frozen hm hu (lt_min_iff.mp hc).2).profiles hu (lt_min_iff.mp hc).1

end PointCut
end Critical.Shield.Method
