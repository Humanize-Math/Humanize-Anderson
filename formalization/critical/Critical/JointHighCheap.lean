import Critical.JointHighFrozen

/-! Add the recent-change exclusions to the countable Gaussian
selection problem. Thus only the frozen product against compact
tests needs to be identified on the selected sequences. -/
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
open Set Point.High

variable {K t V : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}

def FrozenProfiles (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (V : ℝ) : Prop :=
  ∀ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K → t ∈ Ioc 0 e.z →
    Tendsto (fun n => (v n).N) atTop atTop → Tendsto (fun n => (v n).z) atTop (𝓝 t) →
    (∀ n, (v n).Valid W φ L B J rates e K) →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∃ s : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) V (e.c*t^2),
        ∀ θ ω h, Selected s θ ω h → ‖h‖ ≤ 1/2*Real.sqrt sobolevSq →
          (∀ᶠ n in atTop, ω n ∉ (v (ρ (θ n))).alarms) →
          ∀ R, Look.Limits (v ∘ ρ ∘ θ) ω R → Look.Frozen (v ∘ ρ ∘ θ) ω h R

theorem FrozenProfiles.products (h : FrozenProfiles W φ m L B J rates e V)
    (hu : e.z ≤ 1) (hc : e.c < β/4) : ProductProfiles W φ m L B J rates e V := by
  intro K t v hK ht hN hz hv
  obtain ⟨ρ,hρ,s,hs⟩ := h K t v hK ht hN hz hv
  have hh : e.c*t^2 < β/4 :=
    (mul_le_of_le_one_right e.rate.le (pow_le_one₀ ht.1.le (ht.2.trans hu))).trans_lt hc
  let d : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) V (e.c*t^2) := {
    X := s.X
    f := s.f
    integrable := s.integrable
    quadratic := s.quadratic
    bad := fun i n => if i = 0 then (v (ρ n)).alarms else s.bad (i-1) n
    negligible := by
      intro i
      cases i with
      | zero => exact ⟨β/4,hh,by simpa only [if_true] using
          hρ.tendsto_atTop.eventually (Look.rare_alarms hv hN)⟩
      | succ i => simpa only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using s.negligible i }
  refine ⟨ρ,hρ,d,?_⟩
  intro θ ω f hθ hf R hl
  have h₀ : ∀ᶠ n in atTop, ω n ∉ (v (ρ (θ n))).alarms := by
    simpa only [d,if_true] using hθ.avoid 0
  have h₁ : Selected s θ ω f := by
    refine ⟨hθ.mono,hθ.small,hθ.limit,fun i => ?_⟩
    simpa only [d,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hθ.avoid (i+1)
  exact (hs _ _ _ h₁ hf h₀ _ hl).products (fun n => hv _)
    (hN.comp (hρ.comp hθ.mono).tendsto_atTop) h₀

theorem FrozenProfiles.profiles (h : FrozenProfiles W φ m L B J rates e V)
    (hu : e.z ≤ 1) (hc : e.c < β/4) :
    PointCut.Profiles W φ m L B J rates e V β⁻¹ :=
  (h.products hu hc).physical.profiles

end PointCut
end Critical.Shield.Method
