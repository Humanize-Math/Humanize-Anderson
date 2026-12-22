import Critical.AnnulusFreeCrudeRead
import Critical.AnnulusFreeCrudeModel
import Critical.TangentDuoCrudeSlices
import Critical.TangentDuoSpinAccept
import Critical.SpatialRestartOrbitTerminalCalibration
import Critical.TangentDuoCalibration
import Critical.TangentDuoSafe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeJumpsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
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


open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}


namespace Board

open Alarm.OffBall Alarm.Selection FlatBoard
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem crude_forward {r g : ℝ} (hr : 0 < r) (hg : 0 < g) (e : State) :
    ‖forward r g (readingVelocity r g e)‖ = ‖e‖ := by
  rw [Gauge.reading_forward hr hg]
  simp [Prod.norm_def]

theorem SensorSetup.crude_jumps {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ δ : ℝ}, 0 < θ → 0 < δ → ∀ M D₀ : ℝ,
    ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M) (b : FlatBoard d.room.self_of_nhds θ D₀),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ e : State,
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      (∀ i, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.CrudeJump K hi X δ ‖e‖) ∧
      (∀ i ≤ b.grid.part.count, b.CrudeJump K i Y δ ‖e‖) := by
  have hc' : 0 ≤ crudePrice m := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [
    spin_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hgauge,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    Room.jump_sums g hB family hT hh hδ hβ] with R hcal hs hj
  filter_upwards [hcal,ht.eventually hs,hj] with J hcal hs hj
  intro θ δ ht' hδ' M D₀
  have hp := div_pos hδ' (show (0:ℝ) < 3 by norm_num)
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (hcal.and (hs.and
    ((terminal_size W φ m B hnorm (by linarith only [hh])).and
      ((Gauge.account W φ m B).and (crude_budget D₀ ht' hp)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ),
    retention W φ m B hh,charged_moment W φ m B hh,
    crude_budget M ht' hp,hj hδ'] with N hT hN hr hm hb hj
  intro A x s d b hw hg hq hrun e X Y
  let h := d.room.self_of_nhds
  have hA := s.pos
  have hA' := hN.trans d.fit.low
  have hh₀ : A/2 ≤ -(-A,x,(0:State)).1 := by
    change A/2 ≤ - -A
    linarith only [hA]
  have hw' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hw.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨hcal,hs,hsize,hacc,hb'⟩ := hT' A (hT.trans d.fit.low)
  have hden {t : ℝ} (p : s.Shot t) (ht : t < -β*A) : x.2.1/4 ≤ |p.denominator h| :=
    hcal h d.room hw hq' hrun p ht
  specialize hs h hs' hrun
  specialize hr d hh₀ hs₀
  obtain ⟨hj,hj'⟩ := hj d hw hg hrun
  have hu (j : ℕ) (h : j ≤ Tangent.Radii.count N A θ) :
      Real.log (Tangent.Radii.radius N A θ j) < -β*A := (d.radius_upper h).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hβ hA.le,hA])
  have hs₁ : d.SafeCost := by
    intro j h
    apply hs
    rw [← b.grid.last]
    exact s.grid.first_le ((hu j h).le.trans (b.grid.last.ge.trans
      (s.flat_shot b.grid b.grid.part.count).arc.2))
  constructor
  · intro i hi
    have hf : ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ Real.exp (13*A)*‖e‖ := by
      rw [crude_forward (d.fit.pos (Nat.zero_le _)) hg e]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
    exact hj hi X (d.crude_slices hb hi X hg (norm_nonneg e)
      (fun j _ h => hden (s.scheduled d.fit d.small h) (hu _ h))
      (d.crude_read hi hr hs₁ (hm d hh₀ hs₀ X hf) hf hN (norm_nonneg e)))
  intro i hi
  let r := Tangent.Radii.radius A A θ 0
  have hf : ‖forward r x.2.1 Y‖ = ‖e‖ := crude_forward (b.grid.fit.pos (Nat.zero_le _)) hg e
  have hz : ∀ j, b.EarlierSize j Y (forward r x.2.1 Y)
      (Shot.factor A r x.2.1 Y) ‖e‖ (2*historyExponent m+60) := by
    by_cases hn : forward r x.2.1 Y = 0
    · exact b.spin_quiet_size hn (norm_nonneg _)
    have h₁ : |Shot.factor A r x.2.1 Y| ≤ ‖e‖ := by
      rw [abs_of_pos (Shot.factor_pos _ _ _ _)]
      exact (balancing_norm (w:=(-A,x,0)) hA.le hn).trans_eq hf
    exact hsize b (norm_nonneg e) hs₀ (X:=Y)
      (hf.le.trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))) h₁
  exact hj' b hi Y (b.crude_slices hb' hi Y hg (norm_nonneg e)
    (fun j hx => hden (s.flat_shot b.grid j) (b.terminal_before (hx.trans_le hi)))
    (b.crude_read hi hA' hz (norm_nonneg _) (hacc s) hr.report hs))

end Board
end Gauge
end Critical.Shield.Method.Vary
