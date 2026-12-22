import Critical.TransitSparseLimit
import Critical.TransitSparseMatched

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseCrudeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room Spatial

theorem pulse_ready (z : ℕ → Ω) :
    Decay.Prepared ((h.contact p.bound p.arc).b.V z) (Real.exp y) Method.heatCost := by
  obtain ⟨hl,_,_⟩ := Spatial.face_times (a:=h.indexed) (t:=y) (j:=s.grid.firstFace y) ⟨p.bound,p.arc⟩
  exact h.indexed_ready (restore W z) p.bound (Real.exp_pos _)
    ((div_le_self (s.grid.pos _).le (one_le_pow₀ h.indexed_plan.one)).trans hl)

theorem pulse_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ},
      s.Shot y → s.Room w → Spatial.Small (2*Real.exp y) := by
  filter_upwards [Spatial.face_small q.beta] with A he s w y p h
  have hh : Real.exp y ≤ Real.exp (-β*A) :=
    (Spatial.face_times (a:=h.indexed) (t:=y) (j:=s.grid.firstFace y) ⟨p.bound,p.arc⟩).2.2
  exact he.shrink (by positivity) (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))

theorem global_shade (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (p : s.Shot y) (h : s.Room w), ∀ z, Shade p h c (Real.exp (A/20)) z := by
  obtain ⟨c,D,hc,hD,hf⟩ := heatAtom_far (ℕ → Ω) q.beta
  refine ⟨c,hc,?_⟩
  filter_upwards [pulse_small W φ m B,pulse_costs q.beta hc le_rfl hD] with A hs he s w y p h z
  intro l hl ht x b
  have hn := s.rolling_good.2.1.1
  have h₀ : (1:ℝ) ≤ (⌊A⌋₊:ℝ) := by exact_mod_cast Nat.one_le_of_lt (by exact_mod_cast hn : 0 < ⌊A⌋₊)
  have heq : (h.contact p.bound p.arc).S = (Real.exp y)^2 := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hi : s.grid.t (l+1) ≤ Real.exp y^2 :=
    (s.grid.increasing (show l+1 ≤ s.grid.firstFace y from hl) p.bound).trans
      ((s.grid.onArc p.bound p.arc).before.trans_eq heq)
  have hu := (hs p h).shrink (Real.exp_pos _) (by linarith only [Real.exp_pos y])
  have hL : s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hn)).mpr
      (hi.trans ((pow_le_one₀ (Real.exp_pos _).le hu.unit).trans (one_le_pow₀ h₀)))
  have hb := (he hu.pos hu.unit ht hn (Nat.floor_le s.pos.le)).2
  filter_upwards [hf hu h.cube (h.contact p.bound p.arc) z rfl heq (pulse_ready p h z) (s.grid.pos _) hn hL hi x]
    with u hh
  intro hud
  refine hh.trans ((hb x u b hud).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [s.pos]

theorem Shade.mono {c c' D D' : ℝ} {z : ℕ → Ω}
    (h₁ : Shade p h c D z) (hc : c' ≤ c) (hD : 0 ≤ D) (hh : D ≤ D') :
    Shade p h c' D' z := by
  intro l hl ht x b
  filter_upwards [h₁ l hl ht x b] with u hu
  intro he
  exact (hu he).trans (mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hc)
      (div_nonneg dist_nonneg (Real.exp_pos _).le))) hh hD (Real.exp_pos _).le)

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
