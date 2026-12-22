import Critical.TransitArcMassSpeed
import Critical.TransitArcMassSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMassRegularInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {d u₀ u₁ : ℝ}

theorem massWeight_speed {x : ℝ} (hn : 0 < N) (hl : N ≤ M) (hs : 0 < σ)
    (hj : C < J) (hd : massWeight M * |x| ≤ C*σ) :
    |σ⁻¹*x*(Real.exp (-M))^2| < J/N^(1/50:ℝ) := by
  have hh : N^(1/50:ℝ) ≤ M^(1/50:ℝ) := Real.rpow_le_rpow hn.le hl (by norm_num)
  rw [lt_div_iff₀ (by positivity : 0 < N^(1/50:ℝ)),abs_mul,abs_mul,abs_inv,abs_of_pos hs,
    abs_of_nonneg (sq_nonneg (Real.exp (-M))),mul_assoc σ⁻¹,mul_assoc σ⁻¹,inv_mul_lt_iff₀ hs,mul_comm σ J]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hj hs)
  exact (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ |x| * (Real.exp (-M))^2)).trans (le_trans (le_of_eq (by unfold massWeight;ring)) hd)

theorem ShortMass.speed (h : v.ShortMass D₀ R T κ C) (hC : 0 ≤ C) (hj : C < J)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 0 < N) (hl : N ≤ scale j)
    (hw : 0 < Meter.arcWeight N j p z k)
    (hf : v.Line (physicalLine j p z c k i) r (lineSlope j p z k i r)) :
    cellMassSpeed (scale j) N J (Meter.arcWeight N j p z k/N) (physicalLine j p z c k i) r :=
  massWeight_speed hn hl (div_pos hw hn) hj ((h.deriv_bound e w ht hc hd hi hr hf.mass).trans
    (mul_le_mul_of_nonneg_left (naturalSize_part hn hl p z k) hC))

def MassWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R T κ : ℝ) : Prop :=
  ∀ D₀ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ (g : Gauge W φ m B (scale j)),
    g.ShortMass D₀ R T κ C

theorem BoardTests.mass_windows [StandardBorelSpace Ω] [Nonempty Ω]
    (h : BoardTests W φ m B A κ) (hb : β ≤ 1/100000000)
    (hclip : OffBall.Clipping W φ (crudePrice m.half+2) (B/2))
    (hcore : ∀ᶠ H in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J H N)
    (he : ∀ᶠ J in atTop, ∀ᶠ N in atTop, EdgeRange W φ m.half B J A N)
    (hR : 0 < R) (hv : 2*R ≤ A) (ht : 0 < T) :
    MassWindows W φ m.half B R T κ := by
  intro D hD
  obtain ⟨C,hC,h⟩ := (h.survey hb he).short hb hclip hcore hR hv ht D hD
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with j hj
  cases j with
  | zero => omega
  | succ j => exact hn j (by omega)

end Gauge
end Critical.Shield.Method.Vary
