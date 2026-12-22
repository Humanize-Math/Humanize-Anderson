import Critical.TransitArcBackSurvey
import Critical.TransitArcMassSegment
import Critical.TransitArcBackCover
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackPieceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem ShortTerminal.piece_bound (h : v.ShortTerminal D₀ R T κ C)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hu : u₀ ∈ Icc (0:ℝ) 1) (hv : u₁ ∈ Icc (0:ℝ) 1)
    (ha : |u₁-u₀| * Secant.weight (scale j) (firstChange j p z) (secondChange p z) ≤
      Real.exp (-(3*κ)*scale j)) :
    v.TerminalPath (fun t => curve j p z (piece u₀ u₁ t,c (piece u₀ u₁ t)))
      (C*(|u₁-u₀| * naturalSize j p z)) := by
  have hb : β ≤ 1 := by linarith only [q.short]
  have hi (t : ℝ) (hh : t ∈ Icc (0:ℝ) 1) :=
    cutNode_read e w hb hh (c:=c) (e.safe w hb ht (lt_add_one T) (t,c t)
      ⟨hh,Ioo_subset_Icc_self (hd _ hh).1⟩).toInside
  have hu' := hi _ hu
  have hv' := hi _ hv
  have he : Ends β D₀ j (cutNode j p z c u₀) (cutNode j p z c u₁) :=
    ⟨by rw [hu'.1]; exact e.time_close hu,by rw [hv'.1]; exact e.time_close hv,
      by rw [hu'.2]; exact e.matrix_close hu,by rw [hv'.2]; exact e.matrix_close hv⟩
  obtain ⟨h₁,h₂⟩ := price_piece hu' hv'
  obtain ⟨K,hK⟩ := hc
  obtain ⟨L,hL⟩ := piece_lip u₀ u₁
  have hb' (t : ℝ) (hh : t ∈ Icc (0:ℝ) 1) := hd _ (piece_mem hu hv hh)
  have he' := h he (h₁.trans_le ha) ⟨_,hK.comp hL⟩ (fun t ht =>
    ⟨(hb' _ ht).1,by rw [piece_curve hu' hv']; exact (hb' _ ht).2⟩)
  simpa only [piece_curve hu' hv',h₂,Function.comp_apply] using he'

theorem TerminalPath.pieces {g : Gauge W φ m B M} {U Y : ℝ} (hY : 0 < Y)
    (h : ∀ a ∈ Icc (0:ℝ) 1, ∀ b' ∈ Icc (0:ℝ) 1, a < b' → b'-a < Y →
      g.TerminalPath (b ∘ piece a b') (|b'-a| * U)) :
    g.TerminalPath b U := by
  refine ae_small_intervals hY ?_
  intro a ha b' hb hlt hs
  filter_upwards [h a ha b' hb hlt hs] with t ht ht' e he
  have hd : HasDerivAt (piece a b') (b'-a) t := by
    simpa only [one_mul,piece] using (((hasDerivAt_id' t).mul_const (b'-a)).const_add a)
  exact TerminalControl.unscale (sub_pos.mpr hlt).ne' (ht ht' _ (he.scomp t hd))

end Gauge
end Critical.Shield.Method.Vary
