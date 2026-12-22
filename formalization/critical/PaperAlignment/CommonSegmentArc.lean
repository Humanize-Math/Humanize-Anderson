import PaperAlignment.CommonSegmentClock
import Critical.TransitArcScalarSeed

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

def secantMove (N : ℝ) (p z : State) (k : ℕ) : Fast :=
  GridLine.part k • Secant.normalize N (clock z-clock p) (kinetic z-kinetic p)

theorem secant_move (hn : 0 < N) (hw : 0 < arcSize N p z k) :
    |(secantMove N p z k).1| ≤ N*(arcSize N p z k/N) ∧
    (secantMove N p z k).2 = (N*(arcSize N p z k/N)) • secantDirection N p z k := by
  rw [show N*(arcSize N p z k/N) = arcSize N p z k by field_simp]
  constructor
  · change |GridLine.part k * (clock z-clock p)| ≤
      |GridLine.part k * (clock z-clock p)| + N*‖GridLine.part k • (kinetic z-kinetic p)‖
    exact le_add_of_nonneg_right (by positivity)
  rw [secantDirection,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
  rfl

local notation "f₀" => secantPath p z c k i
local notation "α₀" => kinetic ((f₀) r)
local notation "g₀" => Prod.fst (Prod.snd ((f₀) r))
local notation "L₀" => secantDirection N p z k
local notation "W₀" => arcSize N p z k
local notation "σ₀" => (W₀)/N

theorem exact_secant_clock
    (e : Chord.Ends β D₀ L p z) (w : Window D₀ T L) (hb : β ≤ 1)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 0 < N) (hw : 0 < W₀)
    (hs : HasDerivAt (fun t => ((f₀) t).2.1) l r)
    (hx : N*(g₀)^2 ∈ Icc (2:ℝ) 64) (ha : ‖α₀‖ ≤ Meter.radius) :
    Meter.scalarClock N (α₀) (L₀) ((g₀)^2) (2*(g₀)*l/(σ₀)) * (W₀) =
      (secantMove N p z k).1 := by
  let v₀ := 2*(g₀)*l/(σ₀)
  let a := (α₀)
  let b₀ := (g₀)^2
  have hσ : 0 < (σ₀) := div_pos hw hn
  have hg : 0 < b₀ := pos_of_mul_pos_right
    ((by norm_num : (0:ℝ) < 2).trans_le hx.1) hn.le
  have hbox : (N*b₀,a) ∈ Meter.box 65 :=
    first_box (by norm_num) hx (by rw [sub_self,abs_zero]; norm_num) ha
  have hl : HasDerivAt (fun t => N*((f₀) t).2.1^2) ((σ₀)*(N*v₀)) r := by
    have hu : (σ₀)*(N*v₀) = N*(2*(g₀)*l) := by
      unfold v₀
      field_simp
      ring
    rw [hu]
    simpa only [Nat.cast_ofNat,show 2-1=(1:ℕ) by decide,pow_one] using (hs.pow 2).const_mul N
  have hd : HasDerivAt (Meter.chordBare N p z k i) ((σ₀) • (N*v₀,(L₀))) r :=
    hl.prodMk (arcMatrix_derivative hn hw i r)
  have he := Meter.chordBare_response hn (by norm_num : (0:ℝ) < 65) e w hb hi hr hbox
  rw [hd.deriv] at he
  change N • Meter.tangent (N*b₀,a) ((σ₀) • (N*v₀,(L₀))) = secantMove N p z k at he
  rw [map_smul,smul_comm N (σ₀),Meter.ideal_response (by norm_num : (0:ℝ) < 65) hn hg hbox] at he
  rw [← he,Prod.smul_fst,smul_eq_mul]
  change variation (Meter.leading a) (Meter.leadingMark a (L₀)) b₀ v₀/N * (W₀) = _
  unfold a b₀ v₀
  ring

#print axioms exact_secant_clock
end Gauge
end Critical.Shield.Method.Vary
