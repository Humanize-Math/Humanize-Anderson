import Critical.TransitArcGreenStage
import Critical.TransitArcGreenIndex
import Critical.TransitArcGreenBare
import Critical.TransitArcGreenHidden
import Critical.TransitArcGreenCover
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenCompactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}


open Critical.Collar
open Board.Green
variable {k n : ℕ} {x : UnitTorus} {z z' : ℕ → Ω} {r a b F D₁ : ℝ}
local notation "PT" => UnitTorus × UnitTorus

variable [StandardBorelSpace Ω] {ρ : ℝ}

open Critical.Collar.Profile

theorem compact_kernel (hk : k < s.grid.k) (hy : y ∈ s.grid.arc k)
    (hw : A ≤ -w.1) (hA : 16 ≤ A) (hl : layouts.choose ≤ A)
    (hπ : 2*Real.pi < A) (hd : 8*m.dependency ≤ A) (hφ : 8*m.d.φ.radius ≤ A)
    (hb : 0 < b) (hu : b ≤ 1) (ht : (h.contact hk.le hy).S = b^2)
    (hr : ρ + s.buffer ≤ b/A^12) (hτ : s.startTime ≤ (b/A^10)^2) (hD : 0 ≤ D₁)
    (x : UnitTorus) :
    let c := h.contact hk.le hy
    ∀ᵐ z ∂Board.insideRefresh W x ρ, h.Quiet k 24 x z.1 → h.Quiet k 24 x z.2 →
      ColumnTest c z.1 s.startTime b D₁ → ColumnTest c z.2 s.startTime b D₁ →
      ∀ p : PT, ‖physicalHeatSmoothedKernel (cold c) (c.field z.1-c.field z.2) p‖ ≤
        localFee D₁ * (A⁻¹)^4 / b^6 := by
  intro c
  have ha : 1 ≤ A := by linarith only [hA]
  have hp := s.pos
  have h₀ := s.grid.pos k
  have hu₀ : s.grid.t k ≤ b^2 := (h.shot_before hk hy).trans_eq ht
  have ht' : b^2 ≤ 2*s.grid.t k := ht.ge.trans ((h.shot_after hk hy).trans
    ((s.grid.step k hk).2.trans (mul_le_mul_of_nonneg_right
      (by linarith only [q.setup.step,q.setup.small]) h₀.le)))
  obtain ⟨hl₁,hl₂,hl₃,hl₄,hl₅,hl₆,hl₇,hl₈,hl₉⟩ :=
    lengths hA hπ hl hb hu h₀ ht'
  obtain ⟨hr₁,hr₂,hr₃⟩ := scale_cover hA hb h₀ ht' hr
  have hk₀ : 0 < k := Nat.pos_of_ne_zero fun he => by
    have hg := hτ.trans_lt hl₉
    rw [he,s.grid.start] at hg
    exact lt_irrefl _ hg
  have hR : ρ + m.padding φ h.data.i s.grid 0 < b/A^10 :=
    (add_le_add_left (h.bare_inside hw) ρ).trans_lt hr₁
  have hm := h.stage_exterior (x:=x) (n:=24) hk.le hk₀ hR (coverRadius s ρ)
    (fun i hi => h.hidden_cover hw hd hφ (hi.trans hk) ρ)
    (fun i hi => hr₂ _ (Real.sqrt_le_sqrt (s.grid.increasing hi hk.le)))
    (fun i _ hf => hr₃ _ (finer ha hb (s.grid.pos _) hu₀ hf))
  obtain ⟨j,hj,hj',hc⟩ := short_stage hk.le hb hu₀ hτ
  filter_upwards [hm] with z hz h₁ h₂ h₃ h₄ p
  have he := h.green_stage (b:=b) (F:=A) hk.le hy hj hc (by positivity) hl₁ hl₂ hl₃ hl₄ hj'
    ha hD (by rw [ht];exact hl₆.le) (by rw [ht];exact hl₇) hl₅ (hτ.trans hl₈) h₂ (hz h₁ h₂) h₃ h₄ p
  refine he.trans_eq ?_
  rw [ht,←pow_mul]

end Room
end Gauge
end Critical.Shield.Method.Vary
