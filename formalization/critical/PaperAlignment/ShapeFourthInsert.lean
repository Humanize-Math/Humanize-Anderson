import PaperAlignment.ShapeChordSignedSignal
import PaperAlignment.ShapeChordDynamics
import PaperAlignment.ShapeAlarmFourthFlat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segFourthInsert : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1


open Tangent.Origin Tangent.Match Tangent.Radii
open Outer.Start Outer.Modulation
variable {σ g t K C R a b M : ℝ} {Y : MatrixData}

open TwoLoop.Physical Outer Outer.Residual
open Gauge.Room RollingNoise.Six Outer.Residual.Touch
open Shield.Alarm.OffBall.Collar
local notation "D₀" => h.shapeJet φ ψ 0 1
local notation "X₀" => allowance β A
local notation "ν₁" => Seed.product P

variable {p h}
theorem signed_inserted_fourth (r : p.ShapeFlight h φ ψ C R σ t)
    (f : p.FlatShot h σ t) (d : p.ChordZone h σ) :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2) (signedInserted p h) := by
  have hz := r.zones
  have hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖(D₀) z‖) (X₀*1) := by
    refine (r.slope.operator.lower (by decide : 256 ≤ 512)).mono
      (by rw [mul_one];exact r.payment) (.of_forall fun z => ?_)
    have he : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
    simp [Room.shapeJet, he]
  have hh := d.chord_weight hz (v := 0) zero_le_one
    (by change ‖(0:MatrixData)‖ ≤ 1; simp) hk
  rw [r.time] at hh
  have hp := f.room
  let s := F.pinned r₀
  have hσ : Real.sqrt (s.grid.t (k₀)) ≤ σ := Real.sqrt_le_iff.mpr
    ⟨hp.le,(s.grid.onArc p.bound p.arc).before.trans_eq r.time⟩
  have hl : σ ≤ A^2*σ/4 := by
    have hu : 4 ≤ A^2 := by nlinarith only [f.length]
    linarith only [mul_le_mul_of_nonneg_right hu hp.le]
  have h₀ := zero_le_one.trans hz.big
  have ht (z) : Travels (h.chordEarlier (k₀) 0 (D₀) z) σ := by
    intro u l b hb
    rw [chordEarlier,ContinuousLinearMap.sum_apply]
    refine Finset.sum_induction _ (fun g => Inside g u (l+σ))
      (fun _ _ hg hg' => hg.add hg') ?_ ?_
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx _
      exact hx
    · intro i hi
      have hu := (Real.sqrt_le_sqrt (s.grid.increasing (Finset.mem_range.mp hi) p.bound)).trans hσ
      exact (insert_support s i _ hb).1.mono (add_le_add_left hu l)
  have hc := Outer.Block.Mark.of_charge (by positivity)
    (pow_le_one₀ (inv_nonneg.mpr h₀) (inv_le_one_of_one_le₀ hz.big)) hl (d.support 0 (D₀)) ht hh hp
  have hq := (hc.fourth hp f.unit f.flat f.flat).increase hp.le
    (insertion_rate f.large hz.big hp zero_le_one f.ratio)
  rw [mul_one (t^(-127:ℤ)/σ^2)] at hq
  refine (hq.extend (h.safe_meas p.bound)).transfer (.of_forall fun z => ?_)
  funext k
  have heq : (F.pinned r₀).grid = F.grid := rfl
  by_cases he : z ∈ E₀ <;>
    simp [heq,signedInserted,he,Outer.Block.entry,signedInsertion,wave_formula]

end ShapeGauges
end Critical.Shield.Method.Vary
end
