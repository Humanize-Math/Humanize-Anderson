import PaperAlignment.FixedRays
import PaperAlignment.FixedDifferences

/-! Estimates for a single physical direction, with the measurement
frozen at the base point of that direction. -/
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


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



def FixedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A < -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
    ∀ a ∈ (r.tests N n).good w, ‖kinetic a‖ ≤ moveCost r.K N r.δ →
      g.FixedReadings N w (direction a) w.2.1 (2 * fieldCost r.K N r.c)

theorem physical_fixed (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → r.c ≤ 1/2 → ∀ R : ℝ, ∀ᶠ N in atTop,
      Gain W φ m B J R (rates.height φ β J) N r →
      BoundaryValues W φ m B J R N (Real.exp (-(4*r.c*N))) →
      Core W φ m B J R N → PhysicalTests W φ m B J R N r →
      FixedTests W φ m B J R N r := by
  obtain ⟨X,hX⟩ := diagonal_sites h hb hβ d
  refine ⟨X,?_⟩
  intro r hk hr R
  filter_upwards [hX (r:=r) hk R,large_tests W φ m B hβ,scale_budget hr,
    safe_diagonal W φ m (J:=J) (R:=R) hβ hc,eventually_gt_atTop (0:ℝ)] with N h₁ h₂ h₃ h₄ hN
  intro hg hn ht hp n L A g w he ha hl hu hm a hv hk'
  have hs := h₁ hg hn g he ha hl.le hm
  have hq := hs.room.self_of_nhds
  have ht' := hs.shot
  have hA := hl.le.trans (hm.top.trans hm.short)
  have hL := h₂ A ⟨ha,by linarith only [hA,hN]⟩ g
  have hE := h₄ ht g he ha hl.le hu hm ht' hq
  obtain ⟨hv',hs'⟩ := hp.2 g he ha hl hu hm ht' hq a hv hk'
  obtain ⟨hf,hc⟩ := ht'.mode_averages hq hL ha hs.room hv' hE hs'
  have hμ := ht'.matrix_differences hq hl hs.room (by positivity) hf hc
  have hh := fixed_modes hs.room hl ((Shot.matrix_open hq hs.room).mono (fun _ f => f.2.2.1)) ht'
  obtain ⟨hQ,hD⟩ := hs.interior (by rwa [he])
  exact hh.rays hN (by rw [hD.matrix];exact hQ)
    (by rw [hD.variance];exact hs.lower) hμ (h₃ ha).1 (h₃ ha).2

end Gauge
end Critical.Shield.Method.Vary
