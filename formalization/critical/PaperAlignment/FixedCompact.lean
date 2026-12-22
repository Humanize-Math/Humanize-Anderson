import PaperAlignment.FixedBand
import PaperAlignment.FixedNear

/-! Compactness gives a single physical neighborhood for all measurements. -/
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


local notation "E₀" => h.safe (g.grid.firstFace (-N/100))

theorem band_half (hb : 0 < β) (hx : x₀ ∈ Band w (β/1024)) : x₀ ∈ Band w (β/512) :=
  ⟨hx.1,hx.2.1,fun i j => (hx.2.2 i j).trans (by linarith)⟩

theorem band_allows (hb : 0 < β) (hx : x₀ ∈ Band w (β/1024)) : Allows β w x₀ :=
  (band_interior hb (band_half hb hx)).self_of_nhds

theorem band_slice (hb : 0 < β) (hx : x₀ ∈ Band w (β/1024)) :
    ∀ᶠ u in 𝓝 w, Allows β u x₀ :=
  allows_slice (band_interior hb (band_half hb hx))

def CommonNeighborhood (m : Method q.setup) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (B N A : ℝ) (v w : Input) (x₀ : State) : Prop :=
  ∀ {M X' : ℝ} {s : Gauge W φ m B M},
    A ≤ M → ⌊A⌋₊ = ⌊M⌋₊ → s.Large X' N → (∀ᶠ z in 𝓝 w, s.Room z) →
    ∀ p' : s.Shot (-N/100), ∀ h' : s.Room w,
      (ν₀).real (h'.safe (s.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*M) →
      ∀ hx₁ : Allows β w x₀, p'.AtReference h' hx₁ v (Real.exp (-(2*(1/24000)*N)))

include b in
theorem ref_uniform (hn : 12000 ≤ N) (ha : N ≤ A)
    (hy : 2*crudePrice m ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (ht : ∀ {x₀ : State} (hx₀ : Allows β w x₀), (∀ᶠ u in 𝓝 w, Allows β u x₀) →
        p.AtReference h hx₀ v (Real.exp (-A/6000))) :
    ∀ᶠ u in 𝓝 w, ∀ x₀ ∈ Band u (β/1024), CommonNeighborhood m W φ B N A v u x₀ := by
  have he : Real.exp (-A/6000) ≤ Real.exp (-(2*(1/24000)*N))/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← le_div_iff₀ (Real.exp_pos _),
      ←Real.exp_sub]
    linarith only [hn,ha,Real.add_one_le_exp (-(2*(1/24000)*N)- -A/6000)]
  have he' : ∀ᶠ u in 𝓝 w, ∀ x₀ ∈ Band w (β/512), CommonNeighborhood m W φ B N A v u x₀ := by
    refine (band_compact w (β/512)).eventually_forall_of_forall_eventually (x₀:=w)
      (P:=CommonNeighborhood m W φ B N A v) ?_
    intro x₀ hx
    have hu := band_interior q.beta hx
    have hx₀ : Allows β w x₀ := hu.self_of_nhds
    have hb := ht hx₀ (allows_slice hu)
    exact p.ref_near h b hx₀ hu (by linarith only [hn]) ha
      (by norm_num : (1:ℝ)/24000 ≤ 1/100) hy hw hv hs
      ⟨fun k hk => (hb.field k hk).trans he, hb.mixed.trans he⟩
  filter_upwards [he',band_include q.beta w] with u hu hi x₀ hx
  exact hu _ (hi hx)


end Shot
end Gauge
end Critical.Shield.Method.Vary
