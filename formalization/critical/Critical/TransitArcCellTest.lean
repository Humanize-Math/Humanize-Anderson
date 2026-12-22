import Critical.TransitArcInitialFields
import Critical.TransitArcCellDelta

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellFourthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


theorem cell_cost {v a : ℝ} (hn : 0 < N)
    (hv : |v| ≤ J / Real.sqrt N) (ha : |a| ≤ J / Real.sqrt N) (D : ℝ) :
    512*(8*D^2*v^2+a^2) ≤ cellFee D J / N := by
  have hh {x : ℝ} (h : |x| ≤ J / Real.sqrt N) : x^2 ≤ J^2/N := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs,div_pow,Real.sq_sqrt hn.le] at hu
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hh hv) (by positivity)) (hh ha))
    (by norm_num : (0:ℝ) ≤ 512)).trans_eq (by unfold cellFee; ring)

structure FirstCell (M N J : ℝ) (x : State) : Prop where
  inside : Inside M x
  strength : |x.2.1| ≤ J/Real.sqrt N
  mass : |(x.1-1)*(Real.exp (-M))^2| ≤ J/Real.sqrt N

structure FirstCellStep (M N J : ℝ) (x x' : State) (d : ℝ) : Prop where
  strength : |d*(x.2.1-x'.2.1)| ≤ J/Real.sqrt N
  mass : |d*(x.1-x'.1)*(Real.exp (-M))^2| ≤ J/Real.sqrt N

variable {h : Gauge W φ m B M}

theorem FirstCell.test (hx : FirstCell M N J x) (h : Gauge W φ m B M) (hn : 0 < N)
    (hi : Real.exp (-M)*(2*(φ.radius+3)) < 1) :
    CellTest P₀ (h.gridPhase 0 x).V (Real.exp (-M)) (cellFee (cellNoise φ) J / N) :=
  ⟨(h.gridPhase 0 x).meas,fun {_} hf =>
    (h.first_fourth hx.inside hi hf).price (cell_cost hn hx.strength hx.mass _)⟩

theorem FirstCellStep.test (hh : FirstCellStep M N J x x' d)
    (h : Gauge W φ m B M) (hx : Inside M x) (hx' : Inside M x') (hn : 0 < N)
    (hi : Real.exp (-M)*(2*(φ.radius+3)) < 1) :
    CellTest P₀ (cellDiff d (h.gridPhase 0 x).V (h.gridPhase 0 x').V)
      (Real.exp (-M)) (cellFee (cellNoise φ) J / N) := by
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  refine ⟨fun f => ?_,fun {_} hf =>
    (h.first_diff_fourth hx hx' d hi hf).price (cell_cost hn hh.strength hh.mass _)⟩
  exact ((continuous_const (y := (d:ℂ))).smul (continuous_id (X := H₀))).measurable.comp
    (((h.gridPhase 0 x).meas f).sub ((h.gridPhase 0 x').meas f))

theorem first_cell {T : ℝ} (hn : 1 ≤ N) (hl : N ≤ M) (hu : M ≤ 2*N)
    (hx : Inside M x) (hc : x.1 ∈ Ioo (low M T) (high M T)) (hT : T ≤ J) (hJ : 800 ≤ J) :
    FirstCell M N J x := by
  have hp := zero_lt_one.trans_le hn
  refine ⟨hx,(first_range hp hl hu hx).1.trans
    (div_le_div_of_nonneg_right hJ (Real.sqrt_nonneg _)),?_⟩
  have ht : |x.1-1| ≤ Link.width T M := by
    unfold low high at hc
    exact abs_le.mpr ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
  rw [abs_mul,abs_of_nonneg (sq_nonneg (Real.exp (-M)))]
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
  rw [Link.width,div_mul_cancel₀ _ (sq_pos_of_pos (Real.exp_pos _)).ne']
  have he : Real.sqrt N ≤ M := (Real.sqrt_le_iff.mpr
    ⟨hp.le,by nlinarith only [hn]⟩).trans hl
  exact (div_le_div_of_nonneg_right hT (hp.trans_le hl).le).trans
    (div_le_div_of_nonneg_left (by linarith only [hJ]) (Real.sqrt_pos.mpr hp) he)

end Gauge
end Critical.Shield.Method.Vary
