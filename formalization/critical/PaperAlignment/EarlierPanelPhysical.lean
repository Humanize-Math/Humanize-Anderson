import PaperAlignment.EarlierPanelIdle
import PaperAlignment.EarlierPanelSeparation

/-! The supported older-boundary term at every radius in a block, including arbitrary separation and the null tangent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X





open Tangent.Match


theorem earlier_panel_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m) (hh : 103 < m.H)
    (B M K₂ θ Z : ℝ) (n : ℕ) (g : TrueRule q) (hZ : 30 ≤ Z) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) {H : ℝ},
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ (p : PT) {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → EarlierSupported t p u H := by
  filter_upwards [earlier_panel_separation W φ m B family g.hκ,
    earlier_panel_residual W φ m B M K₂ θ Z n g hZ,
    eventually_ge_atTop (10:ℝ),reserve_even (by decide : 0 < 128) W φ m B hh]
    with N h₁ h₂ h₃ h₄
  intro A C y J s w d k hk hr hw hx hl hu hs X e t H hX p u hd
  have hH := (norm_nonneg _).trans hX
  by_cases hv₀ : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact earlier_supported_idle t p hH hv₀
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres : d.ThermalReserve 256 := h₄ d hw' hv
  obtain ⟨Y,hY,hy⟩ := h₂ d hk hr hres hl hu hs X e t
  refine earlier_supported_live t p hX hv₀ (earlier_panel_cover t p hH ?_ Y hY hy)
  intro a
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have he := hi.trans hk.le
  let f := largePower θ (chosenPower Z) (2*n)
  have hA := h₃.trans d.fit.low
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  obtain ⟨ha,hb,_⟩ := candidate_range d.fit hr hk hA hl hu hs a
  have hc : Real.exp y / Tangent.Radii.radius N A θ i ≤ A^f := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Nat.floor_le s.pos.le) f)
    rw [div_le_iff₀ (d.fit.pos he),mul_comm]
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hn) f)).mp ha
  have hX' := hX.trans (le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) s.pos.le)))
  have hscale := (balancing_norm (w:=w) s.pos.le hv₀).trans hX'
  exact h₁ d hr hw' hv X hX' hscale hk hi (t.panel a) hZ
    (one_le_pow₀ (d.fit.positive.le.trans d.fit.low)) hl hc hb p hd

#print axioms earlier_panel_physical
end Board
end Gauge
end Critical.Shield.Method.Vary