import PaperAlignment.SecantWindowRates

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantStepsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

def SecantPanels (v : Gauge W φ m B L) (f : ℝ → State) (r : ℝ) (e : State)
    (K C U : ℝ) : Prop :=
  ∃ (h : v.Room (-L,f r,0)) (Γ I : Type) (_ : MeasurableSpace Γ)
    (d : FlatTape h Γ I) (z : Bounds),
    K ≤ d.plan.C ∧ d.plan.C ≤ C ∧ v.SecantBlockTests f r d z e U

variable {hb : β ≤ 1/100000000}

theorem secantJet_kinetic (p z : State) (c : ℝ → ℝ) (k i : ℕ) (r : ℝ)
    (hn : 0 < N) (hs : 0 < arcSize N p z k) :
    ‖kinetic (secantJet p z c k i r N)‖ ≤ arcSize N p z k/N := by
  change ‖(arcSize N p z k/N) • secantDirection N p z k‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (div_pos hs hn).le]
  exact mul_le_of_le_one_right (div_pos hs hn).le (secantDirection_bound hn p z k)

theorem SecantOpening.panels (o : v.SecantOpening T N J)
    (h : v.ZeroMassTrack J R T p z c) (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N)
    (hl : N ≤ L) (hw : 0 < arcSize N p z k)
    (hf : v.Line (line₀) r (secantSlope p z k i r))
    (fr : v.FreeLevel ((line₀) r))
    (hw₀ : v.WalkWindow J K C hb) (hK : 1 ≤ K) (hQ : 1 ≤ Q)
    (hC : 400*C*(1024/β^2) ≤ 1601*Q)
    (hd : v.SecantPanels (line₀) r (secantJet p z c k i r N) K C (Q*(arcSize N p z k/N))) :
    v.SecantWalk ((line₀) r) (secantJet p z c k i r N) C (Q*(arcSize N p z k/N)) := by
  obtain ⟨h₀,Γ,I,mi,d,z₀,hk,hc,ht⟩ := hd
  have hp := zero_lt_one.trans_le hn
  have hs := div_pos hw hp
  have h₁ := secant_slope (Chord.safe_ends hx hz v.pos) w.region.range w.region.small
    o.rates.small hi hr hp hl hw
  have h₂ := secantDirection_bound hp p z k
  have hv := secant_velocity_price (f := line₀) (r := r) hn hs (show (1:ℝ) ≤ 1 from le_rfl) h₁ h₂
  rw [one_mul] at hv
  refine h.walk (d:=d) hi hr (hf.arc_direction (arcMatrix_derivative hp hw i r))
    fr hw₀.large hb hw₀.tiny (hK.trans hk) hQ hs.le hv (secantJet_kinetic p z c k i r hp hw)
    ?_ ?_ hw₀.length hw₀.start hk hw₀.time hc ht
  · linarith only [hc,hw₀.smooth]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 400)) (by positivity)).trans hC


end Gauge
end Critical.Shield.Method.Vary
