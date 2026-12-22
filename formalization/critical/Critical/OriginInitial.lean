import Critical.OriginPlate
import Critical.OriginDirections

/-! Initial block at an actual physical state. Test the residual in
the length direction after removing the leading Wick contraction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Return

namespace Gauge


variable (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (e : Bounds)

def initialSpectrum : Velocity MatrixData →ₗ[ℝ] (Grid 4 → ℝ) :=
  (s.scheduled p hu (Nat.zero_le _)).spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0)

def InitialInputs (C a b : ℝ) : Prop :=
  let T := s.measurements p hu hw e
  let g := w.2.1.2.1
  let α := N^(1/2000:ℝ)
  let M := g*N^(-1/50:ℝ)
  Partials (T.m 0) (T.b 0) C g (1/20) ∧
  Columns (e.D 0) a b g (C*M) C ∧
  Directions (e.F 0) (s.initialSpectrum p hu hw) (initialMode φ w N A θ b)
    a b g (α*g*M) (1/20) ∧
  Columns (e.U 0) a b g (α*g^3*M) (α*g^3)

theorem initial_of_inputs (h : Regime C N θ) (hp : w ∈ Plate β J A)
    (hv : ModeWindow φ C N) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2) (hi : s.InitialInputs p hu hw e C a b) :
    let T := s.measurements p hu hw e
    let z := h.geometry p hg hq
    T.Initial (z.budget h.ready) z.size a b := by
  obtain ⟨hs,hd,hf,hc⟩ := hi
  have hn := zero_lt_one.trans p.positive
  have hy := (Plate.modes hp hv p hg hq hb).2.1
  have hm : 0 ≤ w.2.1.2.1*N^(-1/50:ℝ) := by positivity
  have he : N^(1/2000:ℝ)/2*w.2.1.2.1^2*N^(-1/50:ℝ) =
      N^(1/2000:ℝ)*w.2.1.2.1*(w.2.1.2.1*N^(-1/50:ℝ))/2 := by ring
  rw [he] at hy
  refine initial_of_columns hm hs hd ?_ hc
  exact Directions.mean hf (s.measure_matrix p hu hw e (Nat.zero_le _)) hy

/-- After matching the actual measured mass, the residual constant
mode is small already before invoking any estimate of a derivative
of the heat kernel. -/
theorem matched_mass (hp : w ∈ Plate β J A) (hv : ModeWindow φ C N)
    (hl : Tangent.Origin.Window φ J C N)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hr : Remainders (initialTerms φ w N A θ) ((s.measurements p hu hw e).m 0)
      ((s.measurements p hu hw e).b 0) C (root N) w.2.1.2.1 (stretch N A θ (-w.1)))
    (ha : |a| ≤ 2*C*Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1 ^ 2)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hf : (s.measurements p hu hw e).m 0 (1,a,b,0) = 0) :
    let τ := Tangent.Radii.radius N A θ 0 ^ 2
    s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 ∧
      |τ*initialMode φ w N A θ b 0 - a| ≤ w.2.1.2.1^2*N^(-1/50:ℝ) := by
  have hn := zero_lt_one.trans p.positive
  have hs := (Plate.origin hp hl hu p hg hq).1
  have he := (hr.mass a b ha hb).trans (Terms.err_mass hs)
  rw [hf,zero_sub,abs_neg] at he
  refine ⟨?_,?_⟩
  · rw [s.measure_mass p hu hw e (Nat.zero_le _)] at hf
    exact (mul_eq_zero.mp hf).resolve_left (sq_pos_of_pos (p.pos (Nat.zero_le _))).ne'
  · rw [(Plate.modes hp hv p hg hq hb).2.2 a,← square hn]
    exact he

end Gauge
end Critical.Shield.Method.Vary
