import PaperAlignment.ShapeHighPrice
import PaperAlignment.ShapeHighFinite

/-! The two observation regimes use one common lower bound on
the point allowance, before extracting any sequence of profiles. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighObservedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


variable {t : ℝ}

theorem vary_observed_tests {ψ : UnitTorusMollifier} (hχ : OnSegment χ φ ψ)
    (hm : m.Profiles) (hmv : MovingProbes m)
    (hu : e.z ≤ 1) (hc : e.c < 3) {H : ℝ} {u : TailRange} (hk : H ≤ K)
    (hp : ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {m : Method q.setup} {p : Course (Space Ω) m}, p.i.length = N →
      AdmissibleRecord W φ q m L B J p →
      ∀ {i}, i ≤ p.r.k → ∀ {x}, x ∈ p.r.arc i →
      PeelPoints p P i x e.f e.z H e.c → ∀ K', NearPoints p P i x u.f u.z K' u.c)
    (ht : t ∈ Ioc 0 e.z) (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hv : ∀ n, (v n).Valid W (χ n) L B J rates e K) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∃ s : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) (budget rates) (e.c*t^2),
        ∀ θ ω h, Selected s θ ω h → ‖h‖ ≤ 1/2*Real.sqrt sobolevSq →
          (∀ᶠ n in atTop, ω n ∉ (v (ρ (θ n))).alarms) →
          ∀ R, Limits (v ∘ ρ ∘ θ) ω R → Frozen (v ∘ ρ ∘ θ) ω h R := by
  have hc' : e.c*t^2 < 3 :=
    (mul_le_of_le_one_right e.rate.le (pow_le_one₀ ht.1.le (ht.2.trans hu))).trans_lt hc
  by_cases hj : Tendsto (fun n => (v n).j) atTop atTop
  · obtain ⟨ρ,hρ,hr⟩ := Look.vary_subsequence hχ hv hN hmv
    obtain ⟨σ,hσ,⟨a⟩⟩ := Look.voyage (χ := χ ∘ ρ) (v := v ∘ ρ) (fun n => hv _)
      (hN.comp hρ.tendsto_atTop) (hj.comp hρ.tendsto_atTop)
    obtain ⟨d⟩ := exists_rareWeightedProbeFamily
    have hs := a.payments d ((hχ.sub ρ).sub σ) hm hmv (a.point_estimates hk hp) hc'
    obtain ⟨f,g,bad,hb,hh⟩ := a.identifies d hs
    let s := (hr σ hσ f g).tests (e.c*t^2) bad hb
    refine ⟨ρ ∘ σ,hρ.comp hσ,s,?_⟩
    intro θ ω h hθ hhs
    exact hh θ ω h hθ.mono hθ.small hhs hθ.limit hθ.avoid
  have hd : ∃ d : ℕ, ∃ᶠ n in atTop, (v n).j ≤ d := by
    by_contra ht
    refine hj (tendsto_atTop.mpr fun d => ?_)
    exact (not_frequently.mp (not_exists.mp ht d)).mono fun _ hn => (lt_of_not_ge hn).le
  obtain ⟨d,hd⟩ := hd
  obtain ⟨ρ,hρ,hr⟩ := extraction_of_frequently_atTop hd
  obtain ⟨s,h⟩ := Look.vary_finite_law (χ := χ ∘ ρ) (v := v ∘ ρ) (fun n => hv _) (hN.comp hρ.tendsto_atTop) hr hc'
  exact ⟨ρ,hρ,s,fun θ ω f hθ _ _ => h θ ω f hθ⟩

theorem vary_observed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (hm : m.Profiles) (hmv : MovingProbes m)
    (e : TailRange) (hu : e.z ≤ 1) (hc : e.c < min (β/4) 3) :
    ∃ H > 0, ∀ {K t : ℝ} {v : ℕ → Look Ω m} {χ : ℕ → UnitTorusMollifier}, OnSegment χ φ ψ → H ≤ K → t ∈ Ioc 0 e.z →
      Tendsto (fun n => (v n).N) atTop atTop → Tendsto (fun n => (v n).z) atTop (𝓝 t) →
      (∀ n, (v n).Valid W (χ n) L B J rates e K) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        ∃ s : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) (budget rates) (e.c*t^2),
          Reached s (1/16) β⁻¹ (fun n => (v (ρ n)).z)
            (fun n => (v (ρ n)).distance) (fun n => (v (ρ n)).Y) := by
  obtain ⟨u,H,hH,hp⟩ := shared_peel_near W q L B J e
  refine ⟨H,hH,?_⟩
  intro K t v χ hχ hk ht hN hz hv
  obtain ⟨ρ,hρ,s,hs⟩ := vary_observed_tests hχ hm hmv hu (lt_min_iff.mp hc).2 hk hp ht hN hv
  have hh : e.c*t^2 < β/4 :=
    (mul_le_of_le_one_right e.rate.le (pow_le_one₀ ht.1.le (ht.2.trans hu))).trans_lt
      (lt_min_iff.mp hc).1
  let d : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) (budget rates) (e.c*t^2) := {
    X := s.X
    f := s.f
    integrable := s.integrable
    quadratic := s.quadratic
    bad := fun i n => if i = 0 then (v (ρ n)).alarms else s.bad (i-1) n
    negligible := by
      intro i
      cases i with
      | zero => exact ⟨β/4,hh,by simpa only [if_true] using
          hρ.tendsto_atTop.eventually (Look.vary_rare_alarms hv hN)⟩
      | succ i => simpa only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using s.negligible i }
  refine ⟨ρ,hρ,d,vary_reached (χ := χ ∘ ρ) (v := v ∘ ρ) (fun n => hv _) (hN.comp hρ.tendsto_atTop)
    (hz.comp hρ.tendsto_atTop) ht.1 ?_⟩
  intro θ ω f hθ hf R hl
  have h₀ : ∀ᶠ n in atTop, ω n ∉ (v (ρ (θ n))).alarms := by
    simpa only [d,if_true] using hθ.avoid 0
  have h₁ : Selected s θ ω f := by
    refine ⟨hθ.mono,hθ.small,hθ.limit,fun i => ?_⟩
    simpa only [d,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hθ.avoid (i+1)
  have hn := hN.comp (hρ.comp hθ.mono).tendsto_atTop
  exact hl.vary_equation (χ := χ ∘ ρ ∘ θ) (fun n => hv _) hn ((hs _ _ _ h₁ hf h₀ _ hl).vary_products (χ := χ ∘ ρ ∘ θ) (fun n => hv _) hn h₀)

end PointCut.Look
end Critical.Shield.Method
end
