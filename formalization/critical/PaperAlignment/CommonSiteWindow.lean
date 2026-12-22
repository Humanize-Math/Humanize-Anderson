import PaperAlignment.CommonSiteBase

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem site_window {ε : ℝ} (hβ : 0 < β) (he : 0 < ε) (C K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {A : ℝ} {n : ℕ}, ⌊A⌋₊ = n → N ≤ A →
      let δ := 2*(n:ℝ)^(-ε)
      0 ≤ δ ∧ δ ≤ β/256 ∧ C*δ+K*Real.sqrt δ ≤ 1/128 := by
  let f (s : ℝ) := 2*s^(-ε)
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (tendsto_rpow_neg_atTop he).const_mul 2
  have hh : Tendsto (fun u => C*f u + K*Real.sqrt (f u)) atTop (𝓝 0) := by
    simpa using (ht.const_mul C).add (ht.sqrt.const_mul K)
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((ht.eventually (ge_mem_nhds
    (by positivity : 0 < β/256))).and (hh.eventually (ge_mem_nhds
      (by norm_num : (0:ℝ) < 1/128))))
  filter_upwards [eventually_ge_atTop (X+1)] with N hN
  intro A n hn ha
  have hu : A < (n:ℝ)+1 := by rw [←hn]; exact Nat.lt_floor_add_one _
  exact ⟨by positivity,hX n (by linarith only [hu,hN,ha])⟩

end Gauge
end Critical.Shield.Method.Vary
