import Critical.SpatialRestartMacroRestore
import Critical.SpatialRestartMacroAlarm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace Room
open Cubic.Warm Even Even.Pieces Board
open Alarm.OffBall
variable {F D₁ c t H : ℝ} {i l : ℕ} {p : Ends}

variable [StandardBorelSpace Ω]
/-- The restarted face can depend on the comparison radius.  Both observables
are tested with the same radius and the same cutout around the first point. -/
def QuietWindow (h : s.Room w) (d l : ℕ) (X : (ℕ → Ω) → ℂ) (p : Ends)
    (N θ θ' c F t H D₁ : ℝ) : Prop :=
  ∀ R ≥ zone N F θ (radiusTime t), R < D₁*A*Real.exp t →
    80*A^(θ'/2)*Real.exp t ≤ R →
    ∃ i ≤ l, s.grid.t l ≤ A^(2*d)*s.grid.t i ∧
      let S := h.safe l ∩ {z | Rest h i l p.1 (A^3*Real.exp t) z}
      let T := Cubic.Warm.reach N*H/(radiusTime t)^3/4 * Cubic.Warm.loss N c F (radiusTime t) R
      (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict S) 4 X T) ∧
      Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
        (fun z => X z.1 - X z.2) (T/4)

omit [StandardBorelSpace Ω] in
theorem terminal_zone {θ' : ℝ} (hn : 1 ≤ N) (ha : N ≤ A) (hb : A ≤ 2*N)
    (ht : θ' ≤ θ) (hu : θ ≤ 1) (hθ : 0 ≤ θ)
    (hf : 160 ≤ F) (hr : zone N F θ (radiusTime t) ≤ R) :
    80*A^(θ'/2)*Real.exp t ≤ R := by
  have hn' := zero_le_one.trans hn
  have hh : A^(θ'/2) ≤ 2*N^(θ/2) := by
    refine (Real.rpow_le_rpow_of_exponent_le (hn.trans ha) (by linarith only [ht] :
      θ'/2 ≤ θ/2)).trans ?_
    have he := Real.rpow_le_rpow (hn'.trans ha) hb (by positivity : 0 ≤ θ/2)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn'] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by linarith only [hu] : θ/2 ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity))
  rw [zone,radiusTime,Real.sqrt_sq (Real.exp_pos _).le] at hr
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hr
  have hx := Real.log_nonneg hn
  have hy := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ N^(θ/2)+Real.log N)
  linarith only [hh,hy,hx]

theorem terminal_inner (m : Method q.setup) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (_ : l < s.grid.k) {t : ℝ} (_ : t ∈ s.grid.arc l)
      (_ : h.Activation l (Real.exp (-β*A))) {N θ θ' c F H D₁ : ℝ},
      1 ≤ N → N ≤ A → A ≤ 2*N → θ' ≤ θ → θ ≤ 1 → 0 ≤ θ →
      160 ≤ F → 0 < c → c*D₁ ≤ β/128 → 0 ≤ H →
      ∀ {X : (ℕ → Ω) → ℂ} {p : Ends},
        Capped ((ν₀).restrict (h.safe l)) 8 X (Real.exp (β*A/128)*H/(radiusTime t)^3) →
        h.QuietWindow d l X p N θ θ' c F t H D₁ →
        InnerWindow W (h.safe l) X p N θ c F (radiusTime t)
          (Cubic.Warm.reach N*H/(radiusTime t)^3/2) (D₁*A*Real.exp t) := by
  filter_upwards [terminal_faults (W:=W) (φ:=φ) (B:=B) m d,
    eventually_ge_atTop (2048/β)] with A hc ha s w h l hl t ht hp N θ θ' c F H D₁
      hN hNA hA hθ' hu hθ hf h₁ h₂ hH X p hX hQ
  have hβ : 2048 ≤ β*A := by linarith only [(div_le_iff₀ q.beta).mp ha]
  have hs := h.safe_meas hl.le
  have both (R : ℝ) (hr : zone N F θ (radiusTime t) ≤ R) (hx : R < D₁*A*Real.exp t) :
      let T := Cubic.Warm.reach N*H/(radiusTime t)^3/4 * Cubic.Warm.loss N c F (radiusTime t) R
      (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict (h.safe l)) 4 X (T+T)) ∧
        Capped ((twins W (Metric.closedBall p.1 R)).restrict (h.safe l ×ˢ h.safe l)) 4
          (fun z => X z.1 - X z.2) (T/4+T/4) := by
    intro T
    obtain ⟨i,_,hi,hf₁,hf₂⟩ := hQ R hr hx (terminal_zone hN hNA hA hθ' hu hθ hf hr)
    obtain ⟨E,hE,hm,he⟩ := hc h hl ht hp hi p.1
    have hsub : h.safe l ∩ Eᶜ ⊆ h.safe l ∩ {z | Rest h i l p.1 (A^3*Real.exp t) z} :=
      fun z hz => ⟨hz.1,he z hz.2⟩
    have hm' := terminal_margin hN s.pos hβ h₁ h₂ (by linarith only [hf] : 0 ≤ F) hH hx.le
    refine ⟨fun hd => Twin.restored (A:=β*A) hX hs hE hsub ?_ (hf₁ hd) ?_,
      Twin.restored_pair (hm:=(OffBall.rawInfo W (Metric.closedBall p.1 R)).le)
        hX hs hE hsub hm hf₂ hm'⟩
    · exact (le_mul_of_one_le_left measureReal_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hm
    · unfold T
      linarith only [hm',mul_nonneg hX.pos (Real.exp_pos (-(β*A/32))).le]
  constructor
  · intro R hr hx hd
    exact ((both R hr hx).1 hd).mono (by linarith only [])
  · intro R hr hx
    exact (both R hr hx).2.mono (by linarith only [])

end Room
end Gauge
end Critical.Shield.Method.Vary
