import Critical.OriginMaskLayer

/-! The activity charge for the actual derivative of every
earlier insertion of the gauge. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMaskActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Shot

def transferSlope (q : Plan β) :=
  (Alarm.matrix_transfer (by have := q.setup.pos; positivity : 0 < 10*q.setup.δ)
    (by unfold heatCost; positivity : 0 ≤ heatCost)).choose

def maskPrice (m : Method q.setup) :=
  4*amplification m*(20000*volumeGreen (10*q.setup.δ) (transferSlope q))^2

theorem maskPrice_nonneg (m : Method q.setup) : 0 ≤ maskPrice m :=
  mul_nonneg (mul_nonneg (by norm_num) (amplification_nonneg m)) (sq_nonneg _)

def alarmCell (l : ℕ) (i : Fin (s.grid.tiles l).n) :=
  m.readMask W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 l i

def bill (σ : ℝ) (l : ℕ) (z : ℕ → Ω) :=
  ∑ i, (h.alarmCell l i).indicator (fun _ => maskPrice m*(1+amplification m)^l*σ^4) z

theorem charged (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ : ℝ}
    (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hs : 0 < σ) (hu : σ ≤ 1) (hπ : 2*Real.pi*σ ≤ 1) (ht : (h.contact hj.le hy).S = σ^2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (z : ℕ → Ω) (hz : h.good j z) (l : ℕ) (hl : l < j) :
    let a := h.contact hj.le hy
    let v := scalarMove σ
    ‖secondQuad (s.update l (h.maskRate l z v (h.jet v s.surface l z)))
      (fun i => (waveAt a z i : H)) k‖ ≤ h.bill σ l z := by
  intro a v
  obtain ⟨p,he,hp⟩ := h.face_medium hj hy z hs ht
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  obtain ⟨hκ,hκ'⟩ := (Alarm.matrix_transfer hd (by unfold heatCost; positivity : 0 ≤ heatCost)).choose_spec
  have hv : p.Transfer σ (transferSlope q) := hκ' hs hu hπ h.cube p hp
  have hsym (i : I) (hi : squareSum (periodicFrequency 1 i) ≤ 128) : a.a.ω i ≤ 256 :=
    (h.cube.upper i).trans (by
      change 3/2*(1+squareSum (periodicFrequency 1 i)) ≤ 256
      linarith only [hi])
  have hr : Real.sqrt (s.grid.t (l+1)) ≤ σ := Real.sqrt_le_iff.mpr ⟨hs.le,
    (s.grid.increasing hl hj.le).trans ((s.grid.onArc hj.le hy).before.trans_eq ht)⟩
  let D := gateRate m switch_exists.choose * s.grid.t (l+1) *
    ((1+amplification m)^l * (1/σ^2))
  have hD : 0 ≤ D := by
    have := gateRate_nonneg m switch_exists.choose_spec.1.le
    have := amplification_nonneg m
    have := s.grid.pos (l+1)
    unfold D
    positivity
  have hq := h.scalar_mask hw σ z (hl.trans hj)
    ⟨hz.1,fun i hi => hz.2 i (hi.trans_le hl)⟩
  have hY : q.setup.M/s.grid.t (l+1)*
      (4*D*(20000*volumeGreen (10*q.setup.δ) (transferSlope q))^2*σ^6) =
      maskPrice m*(1+amplification m)^l*σ^4 := by
    have := s.grid.pos (l+1)
    unfold D maskPrice amplification
    field_simp
    ring
  exact insertion_estimate a z (s.grid.pos (l+1)) s.rolling_good.2.1.1 hr hs hu hk ht
    hsym hd hκ hv he (s.grid.tiles l) (h.maskRate l z v (h.jet v s.surface l z))
    q.setup.nonneg hD hq hY (h.alarmCell l) (h.silent l z v _)

end Room
end Gauge
end Critical.Shield.Method.Vary
