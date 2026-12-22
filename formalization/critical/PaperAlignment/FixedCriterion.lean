import PaperAlignment.FixedEstimates
import PaperAlignment.FieldCorrection

/-! A single common reference along a trajectory. The input involving
the derivative is an integral over the safe event. The conclusion is a
variation estimate for the actual untruncated law. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

variable (hmatrix : ∀ᶠ u in 𝓝 w, Allows β u x₀)

include b hmatrix in
theorem fixed_screen_rays (ha : N ≤ A) (hl : A < -w.1) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) {ε Y : ℝ} (he : 0 ≤ ε)
    (hr : (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hs : p.AtReference h hx₀ v ε)
    (hn : 0 < N) (hg : matrixCube (g.frozenMatrix N w x₀) (1/64))
    (hl' : 1/(8*N) ≤ g.frozenVar N w x₀)
    (hprice : let E := ε+4*Real.exp (-A)
              4*E ≤ Y ∧ (36*(4*E)*(16*N)+2*(3*E)*(16*N)^2)/d₀ ≤ Y) :
    g.FixedReadings N w v x₀ (2*Y) := by
  let E := ε+4*Real.exp (-A)
  have he' : 0 ≤ E := by unfold E; positivity
  refine (fixed_modes hw hl hmatrix p).rays (ε:=E) hn hg hl' ?_ hprice.1 hprice.2
  filter_upwards [p.fixed_screen_differences h b hx₀ hmatrix ha hl hw hv he hr hs,
    self_mem_nhdsWithin] with t ht ht'
  have hu : 0 ≤ E*t := mul_nonneg he' (show 0 < t from ht').le
  exact ⟨fun i j => (ht.1 i j).trans (show 4*E*t ≤ _ by linarith only [hu]),
    ht.2.trans (show 3*E*t ≤ _ by linarith only [hu])⟩

end Shot
open Trajectory (Ray Slow slow_of_rays)
open scoped ENNReal
variable {a₁ a₂ : ℝ} {γ d : ℝ → Input} {Y : ℝ}

theorem FixedReadings.variation
    (hy : 0 ≤ Y) (hγ : ∀ t ∈ Icc a₁ a₂, HasDerivAt γ (d t) t)
    (h : ∀ t ∈ Icc a₁ a₂, g.FixedReadings N (γ t) (d t) x₀ Y) :
    eVariationOn (fun t => g.frozenClock N (γ t) x₀) (Icc a₁ a₂) ≤
      ENNReal.ofReal (Y*(a₂-a₁)) ∧ ∀ i j,
    eVariationOn (fun t => g.frozenMatrix N (γ t) x₀ i j) (Icc a₁ a₂) ≤
      ENNReal.ofReal (Y*(a₂-a₁)) := by
  constructor
  · have hh := slow_of_rays (F:=fun u => g.frozenClock N u x₀) hγ
      (fun t ht => (h t ht).1.1) (fun t ht => (h t (Ico_subset_Icc_self ht)).1.2)
    exact hh.total_variation hy
  intro i j
  have hh := slow_of_rays (F:=fun u => g.frozenMatrix N u x₀ i j) hγ
    (fun t ht => ((h t ht).2 i j).1) (fun t ht => ((h t (Ico_subset_Icc_self ht)).2 i j).2)
  exact hh.total_variation hy

end Gauge
end Critical.Shield.Method.Vary
