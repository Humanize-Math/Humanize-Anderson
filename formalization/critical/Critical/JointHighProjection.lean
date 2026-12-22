import Critical.JointHighScreen

/-! Reduction of the positive-height estimate to passage of the
tested products. All statistics are now fixed by the physical field,
the mesh and the countable Euclidean heat probes. -/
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

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Classical

def family (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint) (n : ℕ) :=
  if (v n).Late then heatFamily P v f g n else rawFamily W φ v f g n

def Admits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Look Ω m) (V : ℝ) :=
  ∀ f g : ℕ → Endpoint, Laplace (supply P) (fun n => (v n).N) V
    (fun j => Endpoint.target (f j) (g j)) (family W φ v f g)

theorem subsequence (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (hm : MovingProbes m) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ σ : ℕ → ℕ, StrictMono σ → Admits W φ (v ∘ ρ ∘ σ) (budget rates) := by
  by_cases hh : ∃ᶠ n in atTop, ¬ (v n).Late
  · obtain ⟨ρ,hρ,hr⟩ := extraction_of_frequently_atTop hh
    refine ⟨ρ,hρ,?_⟩
    intro σ hσ f g
    have he : family W φ (v ∘ ρ ∘ σ) f g = rawFamily W φ (v ∘ ρ ∘ σ) f g := by
      funext n
      exact if_neg (hr (σ n))
    rw [he]
    exact raw_laplace (fun n => h _) (hN.comp (hρ.comp hσ).tendsto_atTop) f g
  have hh' : ∀ᶠ n in atTop, (v n).Late := by simpa only [not_not] using not_frequently.mp hh
  obtain ⟨C,H,hC,hH,hd⟩ := ready (e := e) (K := K) W φ m L B J rates hm
  have he : ∀ᶠ n in atTop, Ready P (v n) rates C H := by
    filter_upwards [hN.eventually hd,hh'] with n hn hl
    exact hn rfl (h n) hl
  obtain ⟨τ,hτ,ht⟩ := extraction_of_frequently_atTop he.frequently
  obtain ⟨A,_,ξ,hξ,ha⟩ := isCompact_Icc.tendsto_subseq (fun n => (ht n).compact)
  let ρ := τ ∘ ξ
  have hρ : StrictMono ρ := hτ.comp hξ
  refine ⟨ρ,hρ,?_⟩
  intro σ hσ f g
  have he' : family W φ (v ∘ ρ ∘ σ) f g = heatFamily P (v ∘ ρ ∘ σ) f g := by
    funext n
    exact if_pos (ht (ξ (σ n))).late
  rw [he']
  exact heat_laplace (fun n => h _) (hN.comp (hρ.comp hσ).tendsto_atTop) hm hC hH
    (fun n => ht _) (ha.comp hσ.tendsto_atTop) f g

def Identifies (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Look Ω m) (price V : ℝ) :=
  ∃ (f g : ℕ → Endpoint) (bad : ℕ → ℕ → Set (Space Ω)),
    (∀ i, ∃ d > price, ∀ᶠ n in atTop, supply P (bad i n) ≤
      ENNReal.ofReal (Real.exp (-d*(v n).N))) ∧
    ∀ (θ : ℕ → ℕ) (ω : ℕ → Space Ω) (h : EuclideanRealL2), StrictMono θ →
      ‖h‖ ≤ Real.sqrt (2*price*V) → ‖h‖ ≤ 1/2*Real.sqrt sobolevSq →
      (∀ i, Tendsto (fun n => family W φ v f g (θ n) (ω n) i) atTop
        (𝓝 ⟪Endpoint.target (f i) (g i),h⟫_ℝ)) →
      (∀ i, ∀ᶠ n in atTop, ω n ∉ bad i (θ n)) →
      (∀ᶠ n in atTop, ω n ∉ (v (θ n)).alarms) →
      ∀ R, Limits (v ∘ θ) ω R → Frozen (v ∘ θ) ω h R

end PointCut.Look

namespace PointCut
open Point.High Set

def ProductStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∀ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K → t ∈ Ioc 0 e.z →
    Tendsto (fun n => (v n).N) atTop atTop → Tendsto (fun n => (v n).z) atTop (𝓝 t) →
    (∀ n, (v n).Valid W φ L B J rates e K) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Look.Identifies W φ (v ∘ σ) (e.c*t^2) (Look.budget rates)

theorem ProductStep.frozen (hs : ProductStep W φ m L B J rates e) (hm : MovingProbes m) :
    FrozenProfiles W φ m L B J rates e (Look.budget rates) := by
  intro K t v hK ht hN hz hv
  obtain ⟨ρ,hρ,hr⟩ := Look.subsequence hv hN hm
  obtain ⟨σ,hσ,f,g,bad,hb,hh⟩ := hs K t (v ∘ ρ) hK ht (hN.comp hρ.tendsto_atTop)
    (hz.comp hρ.tendsto_atTop) (fun n => hv _)
  let d := (hr σ hσ f g).tests (e.c*t^2) bad hb
  refine ⟨ρ ∘ σ,hρ.comp hσ,d,?_⟩
  intro θ ω h hθ hhs
  exact hh θ ω h hθ.mono hθ.small hhs hθ.limit hθ.avoid

end PointCut
end Critical.Shield.Method
