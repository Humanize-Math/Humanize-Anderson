import Critical.TransitHeatQuietMotion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatQuietTailInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Alarm.OffBall Shot.Backheat
open Trajectory (direction)
variable [StandardBorelSpace Ω] [Nonempty Ω]

def Listed (s : Gauge W φ m B A) (w : Input) (R : ℝ) (f n : ℕ) : Prop :=
  ∀ {y : ℝ} (_p : s.Shot y) (h : s.Room w), -A/100 ≤ y → y ≤ 0 →
    s.BeforeShot w y (2*R) → h.LateCells (s.grid.firstFace y) (Real.exp (-β*A)) →
      RawRead h y f n

theorem listed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : Clipping W φ (scatterPrice m+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    {b : ℝ} (hb : 0 < b) (hw : heatWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, 2 ≤ f → ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input},
      w ∈ Plate β J A → (∀ᶠ u in 𝓝 w, s.Room u) → Listed s w R f n := by
  filter_upwards [late_motion W φ m hB d hc hT hh hδ hu hb hw hl hg] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨n,hn,h₁⟩ := hJ
  refine ⟨n,hn,?_⟩
  intro f hf
  filter_upwards [h₁ f hf] with A he s w hP hW y p h hx hy hs hlate
  exact he s p h hP hx hy hs hW hlate

/-- The mask derivative contributes an additional error. The exponential
factor here compensates for the multiplier permitted in TailMean and TailHeat. -/
def restartPrice (v : State) (β A D : ℝ) :=
  D + Real.exp (-2*A) + Real.exp (-(A/32)) * Room.driftCost (direction v) β A

theorem restartPrice_eq (v : State) (β A D : ℝ) :
    Real.exp (A/32)*restartPrice v β A D = rawPrice v β A D := by
  rw [restartPrice,rawPrice,mul_add,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

variable {v : State} {f n : ℕ} {R K : ℝ}

theorem RawTailMean.tail (e : s.RawTailMean w v N R K f n) (hl : Listed s w R f n)
    (hu : β ≤ 1/100000000) (hN : N ≤ A) (hv : ‖direction v‖ ≤ Real.exp (8*A)) :
    s.TailMean w v N R (restartPrice v β A K) := by
  intro L hL p hs h he
  obtain ⟨hc,hm⟩ := e L hL p hs h he
  have hn := s.pos.trans_le hL.1
  have hx : -A/100 ≤ -β*L := by
    linarith only [mul_le_mul_of_nonneg_right hu hn.le,hL.2,hN,s.pos]
  have hy : -β*L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) hn.le
  obtain ⟨U,ha,_,hp⟩ := hl p h hx hy hs hc p hv hm
  exact ⟨U,Real.exp (A/32),ha,by rw [restartPrice_eq]; exact hp,(Real.exp_pos _).le,le_rfl⟩

theorem RawTailHeat.tail (e : s.RawTailHeat w v N R K f n) (hl : Listed s w R f n)
    (hu : β ≤ 1/100000000) (hN : N ≤ A) (hn : 0 < N) (hb : -w.1 ≤ 2*N)
    (hv : ‖direction v‖ ≤ Real.exp (8*A)) :
    s.TailHeat w v N R (restartPrice v β A K) := by
  intro p hs h he
  have hx : -N/100 ≤ -β*(-w.1) := by
    linarith only [mul_le_mul_of_nonneg_left hb q.beta.le,mul_le_mul_of_nonneg_right hu hn.le,hn]
  obtain ⟨U,_,ha,hp⟩ := hl p h (by linarith only [hN]) (by linarith only [hn]) hs
    (h.before_cells hx) p hv (e p hs h he)
  exact ⟨U,Real.exp (A/32),ha,by rw [restartPrice_eq]; exact hp,(Real.exp_pos _).le,le_rfl⟩

end Gauge
end Critical.Shield.Method.Vary
