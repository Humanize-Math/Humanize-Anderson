import Critical.MeterHalfRay

/-! The selected first variation is only evaluated at the base point.
Only one reference schedule per strip and one boundary map per point
are used, with all observation times permitted by nearby sites. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Trajectory (Rules velocities direction)
open Trajectory.Chart (moveCost)
open Lifts (MatrixData)
variable {C b : ℝ} {r : Rules}

open Trajectory (activeStrip stateBox LocalRay)

theorem Pivot.wide_rays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {r : Rules}, r.c ≤ 1/16 → 184*(1+C)*64 ≤ r.K →
    ∀ (a : Pivot C N) (ρ : State), a.hit ρ →
    ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → ∀ {w : Input}, A ≤ -w.1 →
    (∀ᶠ u in 𝓝 w, s.Room u) → ∀ {y : ℝ}, -2*β*A ≤ y → ∀ p : s.Shot y, a.Transfers ρ w p →
      LocalRay (s.view y) w (direction (a.move ρ)) (cost r N/4) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Gauge.account W φ m B)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (Gauge.Shot.checked W φ m hc)
  obtain ⟨T,ht⟩ := hc
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,eventually_ge_atTop V,
    eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop (32*(4*(1+C))*(1+8/β)^2),
    eventually_ge_atTop C] with N hT hU' hV' hk hN hC'
  intro r hr hr' a ρ he A s ha w hw h₀ y hy p hp
  let r' : Rules := {r with K := r.K/4, size := by linarith only [hC,hr']}
  have ht' := a.terminal ρ he hC' ha h₀ hp
  have hh : p.Checked w (direction (a.move ρ)) (cost r' A) := by
    refine ht'.checked h₀ hu (by positivity) hr (hN.trans ha) le_rfl hy (hk.trans ha) ?_
    intro h
    have hl : h.data.i.length = -w.1 := record_length h.pos w.2.1
    have hb := ht h.data.i (hT.trans (ha.trans (hw.trans hl.ge))) h.data.size.strength
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    rw [show Gauge.crudePrice m+2+1 = Gauge.crudePrice m+3 by ring]
    exact mul_le_mul_of_nonpos_left (hw.trans hl.ge)
      (by linarith only [Gauge.crudePrice_ge m,abs_nonneg m.badRate])
  have hm := hV A (hV'.trans ha) p h₀.self_of_nhds hw hh
  rw [show cost r N / 4 = cost r' N by unfold cost; dsimp only [r']; ring]
  have hs : cost r' A ≤ cost r' N :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr r'.rate.le))) (by linarith only [r'.size])
  intro V hV
  exact p.local_ray h₀ (hm.balanced (hU A (hU'.trans ha) s) h₀) V (hs.trans_lt hV)

end Critical.Shield.Method.Vary
