import PaperAlignment.TargetTracks
import PaperAlignment.CoordPaper

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetPaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



open Reset

variable {q' : Plan β} {m' : Method q'.setup} {v' : Gauge W φ m' B L}
variable [StandardBorelSpace Ω] [Nonempty Ω]


def PrescribedFlows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ε : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ D > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
      ∀ b p z : State,
      Trajectory.Body.Safe β J L p → Trajectory.Body.Safe β J L z →
      Through (v.sample p) P (-β*N) R → Through (v.sample z) P (-β*N) R →
      ‖kinetic b - kinetic p‖ ≤ 2*(n:ℝ)^(-ε) → ‖kinetic b - kinetic z‖ ≤ 2*(n:ℝ)^(-ε) →
        ∀ u : ℝ, |u| < R →
        (∃ c, v.TargetTrack J R T u p z c ∧
          ∀ t ∈ Icc (0:ℝ) 1,
            let f := fun y => Chord.atMass p z (t,y)
            v.lastHeight (f (c t)) = (f (c t)).2.1^2 * u ∧
            ∀ y : ℝ, Inside L (f y) → MeanPath.Interior (v.sample (f y)) P R u → y = c t) ∧
        ∀ c : ℝ → ℝ, v.TargetTrack J R T u p z c →
        ∀ k : ℕ, 0 < arcSize N p z k → ∀ i < k, ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
          v.CoordStability N b p z c k i n r (D*N^(-δ))

theorem TargetTracks.strip (h : TargetTracks W φ m B δ ξ)
    (he : 0 < ε) (hx : 2*ξ+δ ≤ ε/4) :
    PrescribedFlows W φ m B δ ε := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with T ht
  filter_upwards [ht] with J hJ
  obtain ⟨D,hD,hd⟩ := hJ (ε/4) (by positivity) hx
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,twice_near (W:=W) (φ:=φ) (m:=m) (B:=B) he]
    with N h₁ hn L v hl hu n hs b p z hp hz ht₁ ht₂ hk hk'
  intro u hρ
  obtain ⟨hc,hf⟩ := h₁ v hl hu b p z (hn v n hl hs.2 b p hp ht₁ hk) (hn v n hl hs.2 b z hz ht₂ hk') u hρ
  refine ⟨hc,?_⟩
  intro c h k hw i hi
  filter_upwards [hf c h k hw i hi] with r hr h₀
  exact hr h₀ n hs

end Gauge
end Critical.Shield.Method.Vary
