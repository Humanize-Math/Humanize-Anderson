import Critical.JointHighPassage

/-! Compactness and the passage to the measured kernel are automatic.
The deterministic input is the weak equation for subsequential
resolvent limits on selected samples. -/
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

variable {v : ℕ → Look Ω m} {K t V : ℝ} {ω : ℕ → Space Ω}

def Equations (v : ℕ → Look Ω m)
    (s : Point.High.Tests (supply P) (fun n => (v n).N) V (e.c*t^2)) : Prop :=
  ∀ (ρ : ℕ → ℕ) (ω : ℕ → Space Ω) (h : EuclideanRealL2), Selected s ρ ω h →
    ‖h‖ ≤ 1/2*Real.sqrt sobolevSq → ∀ R, Look.Limits (v ∘ ρ) ω R → Equation h R

theorem reached (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hz : Tendsto (fun n => (v n).z) atTop (𝓝 t)) (ht : 0 < t)
    {s : Point.High.Tests (supply P) (fun n => (v n).N) V (e.c*t^2)}
    (he : Equations v s) :
    Reached s (1/16) β⁻¹ (fun n => (v n).z)
      (fun n => (v n).distance) (fun n => (v n).Y) := by
  intro ρ ω f hρ hf _
  let M := K*(1+|Real.log t|)+1
  have hd : ∀ᶠ n in atTop, (v (ρ n)).distance ≤ M := by
    have hh := ((hz.log ht.ne').abs.const_add 1).const_mul K
    filter_upwards [(hh.comp hρ.mono.tendsto_atTop).eventually
      (gt_mem_nhds (show K*(1+|Real.log t|) < M by unfold M; linarith))] with i hi
    exact (hv _).near.trans hi.le
  obtain ⟨σ,y,hσ,hr,hy⟩ := lifts (fun n => Real.exp_pos (v (ρ n)).x)
    (fun n => (v (ρ n)).u) (fun n => (v (ρ n)).v) hd
  obtain ⟨ξ,R,hξ,hR,hl⟩ := Look.limits (fun n => hv (ρ (σ n))) (ω ∘ σ)
  let θ := σ ∘ ξ
  have hθ : StrictMono θ := hσ.comp hξ
  have hh : Selected s (ρ ∘ θ) (ω ∘ θ) f :=
    ⟨hρ.mono.comp hθ,hρ.small,fun i => (hρ.limit i).comp hθ.tendsto_atTop,
      fun i => hθ.tendsto_atTop.eventually (hρ.avoid i)⟩
  have hE := he _ _ _ hh hf R hl
  refine ⟨θ,hθ,?_⟩
  exact Look.passage (v := v ∘ ρ ∘ θ) (ω := ω ∘ θ) (fun n => hv _)
    (hN.comp (hρ.mono.comp hθ).tendsto_atTop) hl hR hE
    (hr.comp hξ.tendsto_atTop) (hy.comp hξ.tendsto_atTop)

def PhysicalProfiles (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (V : ℝ) : Prop :=
  ∀ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K → t ∈ Ioc 0 e.z →
    Tendsto (fun n => (v n).N) atTop atTop → Tendsto (fun n => (v n).z) atTop (𝓝 t) →
    (∀ n, (v n).Valid W φ L B J rates e K) →
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∃ s : Point.High.Tests (supply P) (fun n => (v (ρ n)).N) V (e.c*t^2),
        Equations (v ∘ ρ) s

theorem PhysicalProfiles.profiles
    (h : PhysicalProfiles W φ m L B J rates e V) :
    PointCut.Profiles W φ m L B J rates e V β⁻¹ := by
  intro K t v hK ht hN hz hv
  obtain ⟨ρ,hρ,s,hs⟩ := h K t v hK ht hN hz hv
  exact ⟨ρ,hρ,s,reached (v := v ∘ ρ) (fun n => hv _) (hN.comp hρ.tendsto_atTop)
    (hz.comp hρ.tendsto_atTop) ht.1 hs⟩

end PointCut
end Critical.Shield.Method
