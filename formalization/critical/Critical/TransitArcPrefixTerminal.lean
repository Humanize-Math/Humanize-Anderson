import Critical.TransitArcPrefixSheet
import Critical.TransitArcEndMoments
import Critical.TransitArcFirstMoments
import Critical.TransitArcPrefixMesh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcEndsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {H H' D₁ ε : ℝ}

theorem Preamble.increase (h : v.Preamble p z c k i r N D₁ ε H) (hu : H ≤ H') :
    v.Preamble p z c k i r N D₁ ε H' := by
  obtain ⟨A,R,ht,h₁,h₂⟩ := h.prices
  exact ⟨⟨A,R,ht,h₁,h₂.trans hu⟩,h.one.trans hu,h.small,h.original,h.initial⟩

theorem FirstMoments.margin (h : v.FirstMoments p z c k i r N D₁ ε H)
    (hn : 1 ≤ N) (hl : N ≤ scale j)
    (hm : ‖matrix p z (segmentAt k i r) - anchor p z k i‖ ≤ ((scale j)^4)⁻¹) :
    2048*‖trajectory p z k i r - anchor p z k i‖ ≤ ε := by
  have hp := zero_lt_one.trans_le hn
  have hs : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hn]⟩
  have hh : scale j ≤ (scale j)^4 := le_self_pow₀ (hn.trans hl) (by norm_num)
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2048)).trans (le_trans ?_ h.error)
  rw [← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2048)
    (Real.sqrt_pos.mpr hp) (hs.trans (hl.trans hh))).trans
    (div_le_div_of_nonneg_right (by linarith only [h.large,sq_nonneg h.C]) (Real.sqrt_nonneg _))

theorem prefix_terminal
    (h : Sector law₀ (v.prefixTable y p z c k i r) (anchor p z k i)
      (Meter.arcWeight N j p z k) N D₀ ξ ε H)
    (he : Meter.EndMoments law₀ (v.prefixSeries y p z c k i) (τ (-y))
      (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
      (Meter.arcWeight N j p z k) ε N)
    (hd : 0 < D₀) (hD' : D₀ ≤ D₁) (hn : 0 < N) (hH : 1 ≤ H)
    (hm : 2048*‖trajectory p z k i r - anchor p z k i‖ ≤ ε)
    (hv : let S := v.prefixTable y p z c k i r
          |N*(S.data law₀ (anchor p z k i) (normalizedDirection N j p z k)
            (Meter.arcWeight N j p z k) N).v S.n| ≤ H) :
    Meter.EndTests law₀ (v.prefixSeries y p z c k i) (τ (-y))
      (trajectory p z k i) r (anchor p z k i) (normalizedDirection N j p z k)
      (v.prefixPulse y p z c k i r) (Meter.arcWeight N j p z k) N D₁ ε H := by
  have hu := h.band.high
  have h₁ := h.lower
  have h₂ := h.upper
  simp only [Meter.Table.data,prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)]
    at hu h₁ h₂ hv
  exact he.tests hu hd hD' hn h₁ h₂ h.margin hm hv ((normalizedDirection_bound hn j p z k).trans hH)

end Gauge
end Critical.Shield.Method.Vary
