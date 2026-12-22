import PaperAlignment.TargetPaper
import PaperAlignment.MassInput
import PaperAlignment.TargetStationary

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetOpenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem twice_near_distance {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, N ≤ (n:ℝ)+1 → 2*(n:ℝ)^(-ε) ≤ N^(-(ε/4)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (half_pos he)).eventually (eventually_ge_atTop (2:ℝ)))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (M+1)]
    with N hn hn' n hl
  have hp : (0:ℝ) < n := by linarith only [hn,hl]
  have hN : 0 < N := by linarith only [hn]
  have hs : N ≤ (n:ℝ)^2 := by nlinarith only [hn,hl,sq_nonneg ((n:ℝ)-1)]
  have hh := Real.rpow_le_rpow_of_nonpos hN hs (by linarith only [he] : -(ε/4) ≤ 0)
  rw [←Real.rpow_natCast_mul hp.le,show (↑(2:ℕ):ℝ)* -(ε/4) = -(ε/2) by push_cast;ring] at hh
  refine le_trans ?_ hh
  have ht := mul_le_mul_of_nonneg_right
    (hM (n:ℝ) (by linarith only [hl,hn'])) (by positivity : 0 ≤ (n:ℝ)^(-ε))
  rwa [← Real.rpow_add hp,show ε/2 + -ε = -(ε/2) by ring] at ht

def HasChords (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ A : ℝ, 5*R ≤ A ∧
     ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, v.ChordStrip J R A T

def OpenFlows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ε : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop, ∃ D > (0:ℝ),
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
      ∀ b p z : State,
      CouplingMatrix β L p → CouplingMatrix β L z →
      ‖kinetic b - kinetic p‖ ≤ 2*(n:ℝ)^(-ε) → ‖kinetic b - kinetic z‖ ≤ 2*(n:ℝ)^(-ε) →
        ∀ u : ℝ, |u| < R →
        (∃ c, v.TargetTrack J R T u p z c ∧
          ∀ t ∈ Icc (0:ℝ) 1,
            let f := fun y => Chord.atMass p z (t,y)
            v.lastHeight (f (c t)) = (f (c t)).2.1^2 * u ∧
            ∀ y : ℝ, Inside L (f y) → MeanPath.Interior (v.sample (f y)) P R u → y = c t) ∧
        ∀ c : ℝ → ℝ, v.TargetTrack J R T u p z c →
        ∀ k : ℕ, ∀ i < k, ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
          v.CoordStability N b p z c k i n r (D*N^(-δ))

theorem TargetTracks.no_cap (h : TargetTracks W φ m B δ ξ)
    (hc : HasChords W φ m B) (he : 0 < ε) (hx : 2*ξ+δ ≤ ε/4) :
    OpenFlows W φ m B δ ε := by
  filter_upwards [h,hc] with R hR hc
  filter_upwards [hR,hc] with T ht hc
  filter_upwards [ht,hc] with J hJ ⟨A,_,hw⟩
  obtain ⟨D,hD,hd⟩ := hJ (ε/4) (by positivity) hx
  refine ⟨D,hD,?_⟩
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp hw
  filter_upwards [hd,twice_near_distance he,eventually_ge_atTop (65536:ℝ),eventually_ge_atTop L₀]
    with N h₁ hn hN h₀ L v hl hu n hs b p z hp hz hk hk'
  have w := hL L (h₀.trans hl) v
  obtain ⟨a,ha⟩ := w.refill hp (hN.trans hl) (hk.trans (hn n (hl.trans hs.2)))
  obtain ⟨a',ha'⟩ := w.refill hz (hN.trans hl) (hk'.trans (hn n (hl.trans hs.2)))
  intro u hρ
  obtain ⟨hc,hf⟩ := h₁ v hl hu b (a,p.2) (a',z.2) ha ha' u hρ
  refine ⟨hc,?_⟩
  intro c h k i hi
  by_cases hw : 0 < arcSize N p z k
  case neg =>
    obtain ⟨d,_,hh⟩ := hc
    filter_upwards with r hr
    exact stationary_coords (d:=d) (by linarith only [hN]) hi hr hw h (fun t ht => (hh t ht).2)
  filter_upwards [hf c h k hw i hi] with r hr h₀
  exact hr h₀ n hs

end Gauge
end Critical.Shield.Method.Vary
