import Critical.TransitArcReplayHistory

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcReplayCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Meter.Trace.Growth


open VaryMatrix
open scoped ContinuousMap

namespace Room
variable {s} (h : s.Room (-N,x,0)) {x' : State} (h' : s.Room (-N,x',0)) {n l : ℕ}

local notation "Tape₀" => Critical.Shield.Method.Tape

local notation "τₗ" => s.grid.t (l+1)
local notation "δ₀" => 10*q.setup.δ
local notation "par" => fun x : State => ((-N,x,0) : ℝ × State × State)


private def scaledMultiplier (b : C(UnitTorus,ℝ)) (hb : ∀ x, |b x| ≤ 1) :
    Decay.Multiplier (Screen.multiplication b) where
  m x := b x
  meas := (Complex.continuous_ofReal.comp b.continuous).measurable
  bound x := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hb x
  acts f := torusMultiplication_coe
    ⟨fun x => (b x : ℂ),Complex.continuous_ofReal.comp b.continuous⟩ f

local notation "w₀" => Real.sqrt (s.grid.t (n+1))
local notation "n₀" => (⌊N⌋₊:ℝ)

private theorem update_prepared (hn : n < s.grid.k) (hl : l ≤ n)
    (b : C(UnitTorus,ℝ)) (hb : ∀ x, |b x| ≤ 1) :
    Decay.Prepared (s.update l b) w₀ (Decay.fee q.setup.M n₀) := by
  intro ψ k g hs
  have hw : 0 < w₀ := Real.sqrt_pos.mpr (s.grid.pos _)
  have he : 1 ≤ n₀ := by
    exact_mod_cast Nat.le_floor (by norm_num; linarith only [s.large] : (1:ℕ) ≤ N)
  have hu : τₗ/n₀^2 ≤ w₀^2 := by
    rw [Real.sq_sqrt (s.grid.pos _).le]
    exact (div_le_self (s.grid.pos _).le (one_le_pow₀ he)).trans
      (s.grid.increasing (Nat.succ_le_succ hl) hn)
  refine Decay.insertion g q.setup.nonneg (s.grid.pos (l+1))
    (div_pos (s.grid.pos _) (sq_pos_of_pos s.rolling_good.2.1.1))
    rfl ?_ (Seed.χ_measurable _) (Seed.χ_range _) (scaledMultiplier b hb)
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  rw [mul_comm,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (mul_nonneg (by norm_num) g.nonneg) hw.le) hs

theorem desk_chord_cost (hn : n < s.grid.k) (hl : l ≤ n+1) (z : Tape₀ n) {d : ℝ}
    (hb : ∀ k ≤ n, ∀ y, |d| * |h'.deskMask n k z y - h.deskMask n k z y| ≤ 1) :
    Decay.Prepared ((d:ℂ) • ((h'.play n l).V z - (h.play n l).V z)) w₀ heatCost := by
  have hp := s.rolling_good.2.1.1
  have hM := q.setup.nonneg
  have hh := (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (hl.trans hn)).trans s.grid.count)
      (show 0 ≤ 64*q.setup.M/n₀^2 by positivity)).trans s.width.loss
  have hv : 0 ≤ heatCost := by unfold heatCost; positivity
  have hc : (l:ℝ)*Decay.fee q.setup.M n₀ ≤ heatCost :=
    le_trans (le_of_eq (by unfold Decay.fee heatCost; ring))
      (mul_le_of_le_one_right hv hh)
  suffices hh₀ : Decay.Prepared ((d:ℂ) • ((h'.play n l).V z - (h.play n l).V z)) w₀
      ((l:ℝ)*Decay.fee q.setup.M n₀) by
    intro ψ k g h₁
    exact hh₀.mono hc g h₁
  clear hh hc
  induction l with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    apply Decay.Prepared.locality
    intro ψ u
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,map_smul,map_sub]
    exact congrArg ((d:ℂ) • ·) (congrArg₂ (· - ·)
      (base_commutes h'.data.i B h'.data.c h'.data.kinetic n z (unitTorusExponentialWeight ψ) u)
      (base_commutes h.data.i B h.data.c h.data.kinetic n z (unitTorusExponentialWeight ψ) u))
  | succ k ih =>
    have hk := Nat.le_of_succ_le_succ hl
    intro ψ k' g h₁
    have hu := update_prepared hn hk (d • (h'.deskMask n k z - h.deskMask n k z))
      (fun y => by
        rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,abs_mul]
        exact hb k hk y) g h₁
    rw [map_smul,map_sub,← Complex.coe_smul] at hu
    rw [h'.desk_evolve,h.desk_evolve,add_sub_add_comm,smul_add,Nat.cast_succ,add_mul,one_mul,mul_add]
    exact (ih (Nat.le_of_succ_le hl) g h₁).add hu

end Room
end Gauge
end Critical.Shield.Method.Vary
