import Critical.TransitHeatBoard
import Critical.TransitHeatSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def heatWidth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) :=
  (prepare_window W φ q B hb K (Room.heatReserve_pos m).le).choose

/-- A single exceptional set and a finite list per level suffice for
all choices of directions, all sites and all annular responses. The
hypotheses refer to the scalar reading on the rolling mesh only. -/
theorem rolling_boards (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    {b : ℝ} (hb : 0 < b) (hw : heatWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, 1 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y)
      (_g : Gauge W φ m B (-w.1)) (h : s.Room w),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ → y ≤ -β*(-w.1) → s.BeforeShot w y R →
      (∀ᶠ u in 𝓝 w, s.Room u) →
      ∃ bad : Set (ℕ → Ω), MeasurableSet bad ∧ (ν₀).real bad ≤ Real.exp (-H*A) ∧
        ∀ j < s.grid.firstFace y, ∀ hj : j < s.grid.k,
          A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (j+1) → h.Board hj bad f n := by
  obtain ⟨C,_,h₁⟩ := (prepare_window W φ q B hb K (Room.heatReserve_pos m).le).choose_spec
    (m := m) hw hl d
  filter_upwards [rolling_survey W φ m hB d hH hc hT hh hδ hu] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨n,hn,h₂⟩ := hJ
  refine ⟨n,hn,?_⟩
  intro f hf
  let e := f+2+2*(4*n)
  filter_upwards [h₁ e n,h₂ e,account W φ m B,eventually_ge_atTop (8*(2+1+B+1)+2),
    Room.local_discount (W := W) (φ := φ) (B := B) m (2*n+1) e ((e+2)*(6*n+7))]
    with A ha ha' hq hA hr' s w y p g h hP hF hy hs hW
  obtain ⟨ε,D,κ,l,hε,hp⟩ := ha s
  obtain ⟨he,hc⟩ := ha' s p g h hP hF hy hs
  rcases Nat.eq_zero_or_pos (s.grid.firstFace y) with h₀|h₀
  · exact ⟨∅,MeasurableSet.empty,measureReal_empty.trans_le (Real.exp_pos _).le,
      fun j hj => False.elim (Nat.not_lt_zero j (hj.trans_eq h₀))⟩
  let k := s.grid.firstFace y - 1
  refine ⟨_,h.measurable_scatter k n e,hc k (Nat.sub_lt h₀ zero_lt_one),?_⟩
  intro j hj hj' ht
  have he' : h.Activation (j+1) (Real.exp (-β*A)) := fun i hi => he i (hi.trans_le hj)
  have hk : j ≤ k := Nat.le_sub_one_of_lt hj
  exact h.board hj' (hq s) hA hW he' hb hε hp (hr' hj') hk hf ht


end Gauge
end Critical.Shield.Method.Vary
