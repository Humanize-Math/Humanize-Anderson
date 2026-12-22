import PaperAlignment.CommonSiteWindow
import PaperAlignment.CommonRecenterMatrix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

open Reset.Comparison
theorem site_matrix_at (p : Reference c₀)
    (hx : ‖kinetic x‖ ≤ 1/8) (hp : p.G = G x) :
    Frozen.measuredMatrix (supply P) c₀.b (-c₀.s) x =
      p.G + matrix (p.modeAverage P p.G) := by
  have hh : Frozen.measured (supply P) c₀.b (-c₀.s) x = p.modeAverage P p.G := by
    funext k
    unfold Frozen.measured Reference.modeAverage
    rw [frozen_measured p hx hp]
  rw [Frozen.measuredMatrix,hh,←hp]

theorem site_matrix_shift {ε : ℝ} (hβ : β ≤ 1/100000000) (hβ' : 0 < β) (he : 0 < ε)
    (P : ProbabilityMeasure Ω) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {n : ℕ}, ⌊A⌋₊ = n → N ≤ A →
      ∀ {y : Contact (Space Ω) β}, PreparedEntry y (-N/100) → -y.s = -N/100 →
      ∀ {x z : State}, ‖kinetic x‖ ≤ 1/256 → y.a.ω = matrixSymbol (G x) →
      (∀ i j, |G x i j - G z i j| ≤ 2*(n:ℝ)^(-ε)) →
      ∀ i j, |Frozen.measuredMatrix (supply P) y.b (-y.s) z i j -
        Frozen.measuredMatrix (supply P) y.b (-y.s) x i j| ≤ 1/128 := by
  obtain ⟨K,hK,hh⟩ := Reference.measurement_matrix P hβ'
  filter_upwards [site_window hβ' he (1+matrixPrice (Reference.frequencyFactor β)) K,
    site_small] with N hL hs
  intro A n hA hn y hP ht x z hx ha hd i j
  obtain ⟨hl,hu,hc⟩ := hL hA hn
  have hx' := hx.trans (by norm_num : (1:ℝ)/256 ≤ 1/8)
  have hz := site_kinetic_shift hx hβ (fun i j => (hd i j).trans hu)
  let p := atState y hx' hz ha (fun i j => (hd i j).trans hu)
  let v := atState y hx' hx' ha (fun i j => by rw [sub_self,abs_zero]; positivity)
  have h₀ : ∀ i j, |p.G i j - v.G i j| ≤ 2*(n:ℝ)^(-ε) := by
    intro i j
    rw [abs_sub_comm]
    exact hd i j
  rw [site_matrix_at p hz rfl,site_matrix_at v hx' rfl]
  exact (hh hP hs p v hl h₀ x hx' ha rfl i j).trans hc

end Gauge
end Critical.Shield.Method.Vary
