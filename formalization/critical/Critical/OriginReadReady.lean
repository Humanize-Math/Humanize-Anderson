import Critical.OriginReadTape

/-! Locality and decay for the sliding microscopic grid use the
same bottom time for all values of the movable physical parameters. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orReadReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

theorem read_padding (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hu : h.data.i.ε^2 ≤ time (-y)) :
    m.padding φ h.data.i s.grid j ≤ max φ.radius 2 * Real.sqrt (time (-y)) := by
  let u := s.grid.onArc hj.le hy
  have he : s.grid.t (j+1) ≤ 2^2*time (-y) :=
    (s.grid.drift _ hj).2.trans (mul_le_mul (by linarith only [q.setup.small]) u.before
      (s.grid.pos _).le (by norm_num))
  have hh : Real.sqrt (s.grid.t (j+1)) ≤ 2*Real.sqrt (time (-y)) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,Real.sq_sqrt (time_pos _).le];exact he⟩
  apply max_le
  · rw [mul_comm]
    exact mul_le_mul (le_max_left _ _) ((Real.le_sqrt h.data.i.positive.le
      (time_pos _).le).mpr hu) h.data.i.positive.le (φ.radius_nonneg.trans (le_max_left _ _))
  · rw [mul_comm]
    refine le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) m.d.small) ?_
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

theorem read_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B : ℝ) :
    ∃ D U C κ : ℝ, 8 ≤ D ∧ 0 < U ∧ 0 ≤ C ∧ 0 < κ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w), A ≤ -w.1 →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      h.data.i.ε^2 ≤ time (-y) → (time (-y))^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
      let r := Real.sqrt (time (-y))
      let a := h.readTape hj.le hy
      SeparateTape (Seed.product P) (m.restoredTape W φ h.data.i s.grid j) (D*r) ∧
      Frame a r (replayCost q 2 B*A) C κ ∧ Responsive a r U D κ := by
  obtain ⟨d,U,v,hd₀,hU,hv,h₁⟩ := flexible_actions hprof
  have hb : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,c,hC,hc,h₂⟩ := rapid_actual (Ω := Bool) q.setup.beta hb
  let D := max 8 (max d (max φ.radius 2))
  have hd : 8 ≤ D := le_max_left _ _
  refine ⟨D,U,C,min c v,hd,hU,hC,lt_min hc hv,?_⟩
  filter_upwards [h₁,small_sections q.setup.beta,eventually_ge_atTop (1:ℝ),fits q.setup (2*Real.pi)]
    with A hN hn h₀ hf
  intro s w h hA j hj y hy hu hx r a
  let u := s.grid.onArc hj.le hy
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hu',hπ⟩ := hn _ u.short
  have hr : 0 ≤ replayCost q 2 B := abs_nonneg _
  have ht₀ : s.grid.t j ≤ r^2 := u.before.trans_eq he
  refine ⟨Residual.separate φ W h.data.i m s.grid hj ((h.read_padding hj hy hu).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hw.le)),
    ⟨hw,he,mul_nonneg hr (zero_le_one.trans h₀),hC,
      h.read_bound hA hj.le hy h₀ hx,?_,?_⟩,?_⟩
  · intro z x r₀ f₀ hf₀
    exact Alarm.propagate h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 j hw.le hj (Real.sqrt_le_sqrt u.before) z hf₀
  · intro z x f hf₀ R hR
    let l := fun _ : Bool => z
    have hg : (a.duo l).G true = a.G z := ((a.duo l).inverse true).unique (a.inverse z)
    have hc' : Decay.Prepared (a.b.V z) r heatCost :=
      tape_cost_closed h.data.i m s.grid B h.data.c h.data.kinetic h.symbol
        s.rolling_good.2.1.1 j s.width s.rolling_good j hj.le hw ht₀ z
    have hh := h₂ hw hu' hπ h.cube (a.duo l) rfl he true hc' hf₀ R
    rw [hg] at hh
    exact hh.trans (by gcongr; exact min_le_left _ _)
  · intro R hR z t x hes f hf₀
    have h₃ : d*r ≤ R := (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hw.le).trans hR
    have hpos := (mul_pos (zero_lt_one.trans_le hd₀) hw).trans_le h₃
    have ht₁ : r^2 ≤ 2*s.grid.t (j+1) := he.symm.trans_le (u.after.trans (mul_le_mul
      (by linarith only [q.setup.small]) (s.grid.step j hj).1 (s.grid.pos _).le (by norm_num)))
    have hfit : Fits q.setup A ⌊A⌋₊ (2*Real.pi) := by
      have hh := hf (record s.pos 0).i (record_length s.pos 0).ge
      rwa [record_length] at hh
    rw [he]
    refine (hN h.data.i s.grid h.data.kinetic h.cube s.rolling_good.2.1.1 s.width
      s.rolling_good hfit rfl h.standard j hj (h.read_clip j) hw ht₀ ht₁ h₃ hes f hf₀).trans ?_
    gcongr
    exact min_le_right _ _

end Room
end Gauge
end Critical.Shield.Method.Vary
