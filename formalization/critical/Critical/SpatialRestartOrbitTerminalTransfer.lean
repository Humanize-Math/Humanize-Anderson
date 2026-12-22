import Critical.SpatialRestartOrbitTerminalQuiet
import Critical.TransitArcGreenLocalized

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


/-- Both rows use the perturbation computed at the right endpoint. -/
def TurnPrices (i : ℕ) (X : Column) (H κ : ℝ) : Prop :=
  (∀ u : Atom, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 128 (b.turnReport i X u) (A^(1/100:ℝ)*H)) ∧
  ∀ p : Atom,
    let ν := ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))).restrict (b.turnFailure i κ p)
    (∀ u : Atom, Capped ν 128 (b.turnReport i X u) (A^(-1/5:ℝ)*H)) ∧
    Capped ν 128 (b.terminalEntry (i+1) X p) (A^(-1/5:ℝ)*H/2)

theorem terminal_transfer (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hc : 0 ≤ c) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} {X : Column} {H : ℝ},
      i < b.grid.part.count → 1 ≤ θ*Real.log A → θ ≤ 1/50000 → 0 ≤ H →
      b.EarlierSize (i+1) X (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) (Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) H c →
      b.TurnPrices i X H g.κ →
      ∀ p : Atom, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 128 (b.insertionRow i X p) (A^(-1/5:ℝ)*H/2) →
      Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 128 (b.transferRow i X p) (Board.reserve A H) := by
  obtain ⟨F,γ,hF,hγ,hw⟩ := Room.warm_half_legs q
  filter_upwards [Gauge.account W φ m B,Green.tiny_bill (c+13) hγ F,
    (Real.tendsto_exp_atTop.eventually
      ((eventually_ge_atTop (1/β)).and (eventually_ge_atTop (4/β^2)))),
    eventually_ge_atTop (8/β),Green.ready g] with A ha ht hf hβ hg
  intro s w h θ D₀ b i X H hi hl hu hH hs hp x hj
  have hA := (div_le_iff₀' q.beta).mp hβ
  have hcc : 0 ≤ c+13 := by positivity
  have hco := b.turn_coarse i X hs (ha s) hf.2 hH
  obtain ⟨h₁,h₂⟩ := hp
  obtain ⟨h₃,h₄⟩ := h₂ x
  refine b.terminal_blend i X x hi hl hu hA g hg hH
    (Green.allowance_le hcc s.pos.le) (Real.exp_pos _).le
    (Green.allowance_pay hH hg.1 le_rfl (le_refl _)) hco h₁
    (b.turnFailure_meas i g.κ x) ?_ h₃ h₄ hj
  filter_upwards [ae_restrict_mem (b.turnFailure_meas i g.κ x).compl] with z hz
  refine b.turn_clear g i (ha s) hf.1 hcc hF.le ht ?_ hz
  intro z x
  let r := s.flat_shot b.grid (i+1)
  have hh := b.front_slender hi hA
  change Alarm.Thermal.Slender (- -b.grid.atTime (i+1)) at hh
  rw [neg_neg] at hh
  exact hw h r.bound r.arc hh z x


open Alarm.OffBall
variable {χ ρ u₀ v₀ : ℝ} {D₁ : ℕ}

section
omit [StandardBorelSpace Ω] [Nonempty Ω]

theorem front_after (i : ℕ) :
    (b.front i).S ≤ 2*s.grid.t ((level) i) := by
  let r := s.flat_shot b.grid i
  have hp := (s.grid.onArc r.bound r.arc).after
  exact hp.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le)

theorem front_before (i : ℕ) :
    s.grid.t ((level) i) ≤ (b.front i).S := by
  let r := s.flat_shot b.grid i
  exact (s.grid.onArc r.bound r.arc).before

theorem turn_ball (i : ℕ) (hu : (b.front (i+1)).S/(b.front i).S ≤ A^(1/10000:ℝ))
    {x : UnitTorus} {z : ℕ → Ω} (hz : h.Quiet ((level) (i+1)) 1 x z) :
    z ∈ b.turnVacant i x := by
  intro l hl _ y hy
  obtain ⟨hl,hl'⟩ := Finset.mem_Ico.mp hl
  have hj : (level) (i+1) ≤ s.grid.k := (s.flat_shot b.grid (i+1)).bound
  have hp := (b.front i).positive
  have ha := s.pos
  have hA : 4 ≤ A := by linarith only [s.large]
  have hb : (b.front (i+1)).S ≤ (A/2)*(b.front i).S := by
    refine (div_le_iff₀ hp).mp (hu.trans ?_)
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith only [hA] : 1 ≤ A)
      (by norm_num : (1/10000:ℝ) ≤ 1/2)).trans ?_
    rw [←Real.sqrt_eq_rpow]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt ha.le]
    nlinarith only [hA]
  have hc : s.grid.t ((level) (i+1)) ≤ A^1*s.grid.t (l+1) := by
    rw [pow_one]
    have he := s.grid.increasing (hl.trans (Nat.le_succ l)) (show l+1 ≤ s.grid.k from hl'.trans_le hj)
    refine (((b.front_before _).trans hb).trans
      (mul_le_mul_of_nonneg_left (b.front_after i) (by positivity))).trans ?_
    rw [←mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left he ha.le
  have h₂ : (A/2)^2*Real.sqrt (b.front (i+1)).S ≤ A^2*Real.sqrt (s.grid.t ((level) (i+1))) := by
    have hh := b.front_after (i+1)
    rw [div_pow,show (2:ℝ)^2=4 by norm_num,div_mul_eq_mul_div,
      div_le_iff₀ (by norm_num),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (b.front _).positive.le,mul_pow,Real.sq_sqrt (s.grid.pos _).le]
    linarith only [hh,s.grid.pos ((level) (i+1))]
  exact hz l hl' hc y (hy.trans (add_le_add h₂ le_rfl))

def TurnPressure (i : ℕ) (κ ρ c : ℝ) (D : ℕ) : Prop :=
  ∀ y : UnitTorus, ∀ S : Set (ℕ → Ω),
    MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] S →
    ∀ x : UnitTorus, (ν₀).real (b.turnHigh i κ x ∩ S) ≤
      Real.exp (-greenRate D A*A)/4 * (ν₀).real S + Real.exp (-(256*(c+2))*A)/4

theorem turn_conditional (i : ℕ)
    (hu : (b.front (i+1)).S/(b.front i).S ≤ A^(1/10000:ℝ))
    (hc : h.RawCells ((level) (i+1)) χ c)
    (hr : ∀ l < (level) (i+1), s.grid.t ((level) (i+1)) ≤ A^1*s.grid.t (l+1) →
      max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) (p : Atom)
    (y : UnitTorus) {Z : Set (ℕ → Ω)}
    (he : MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] Z)
    (ht : ∀ x : UnitTorus, (ν₀).real (b.turnHigh i κ x ∩ Z) ≤ u₀*(ν₀).real Z + v₀) :
    let a := 2*((((level) (i+1)):ℝ)*(2*(A^(1+2:ℕ)+2)+1)^4)
    (ν₀).real (b.turnFailure i κ p ∩ Z) ≤
      (2*u₀+a*Real.exp (-χ*A))*(ν₀).real Z + (2*v₀+a*Real.exp (-c*A)) := by
  intro a
  let k := (level) (i+1)
  have hk : k ≤ s.grid.k := (s.flat_shot b.grid (i+1)).bound
  have hv (x : UnitTorus) : (ν₀).real ((b.turnVacant i x)ᶜ ∩ Z) ≤
      k*((2*(A^(1+2:ℕ)+2)+1)^4*(Real.exp (-χ*A)*(ν₀).real Z + Real.exp (-c*A))) := by
    refine le_trans ?_ (h.conditional_quiet hk hc 1 x y he hr)
    refine measureReal_mono ?_
    rintro z ⟨hz,hD⟩
    exact ⟨fun h => hz (b.turn_ball i hu h),hD⟩
  rw [turnFailure, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
    Set.union_inter_distrib_right]
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (ht p.1) (ht p.2)))
    ((measureReal_union_le _ _).trans (add_le_add (hv p.1) (hv p.2)))).trans_eq ?_)
  dsimp only [a,k]
  ring

def TurnPieces (i : ℕ) (X : Column) (ρ H c : ℝ) (D : ℕ) : Prop :=
  let μ := ((ν₀).restrict (h.safe ((level) (i+1))))
  let a := A^D*H
  let g := Real.exp (c*A)*H
  let r := (A^36)⁻¹*H
  ∀ p : Atom, GreenPieces W μ ρ (b.turnReport i X p) a g r ∧
    GreenPieces W μ ρ (b.terminalEntry (i+1) X p) a g r

end

theorem turn_localized (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} {X : Column} {κ ρ u H c : ℝ},
      (b.front (i+1)).S/(b.front i).S ≤ A^(1/10000:ℝ) →
      h.RawCells (s.grid.firstFace (b.grid.atTime (i+1))) χ u → 256*(c+2)+1 ≤ u →
      (∀ l < s.grid.firstFace (b.grid.atTime (i+1)),
        s.grid.t (s.grid.firstFace (b.grid.atTime (i+1))) ≤ A^1*s.grid.t (l+1) →
          max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) →
      b.TurnPressure i κ ρ c D → 0 ≤ H → b.TurnPieces i X ρ H c D →
      (∀ p : Atom, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1)))))
        128 (b.turnReport i X p) (A^(1/100:ℝ)*H)) → b.TurnPrices i X H κ := by
  filter_upwards [green_window_price q hχ D,green_fee D,eventually_ge_atTop (2:ℝ)] with A hv hf ha
  intro s w h θ D₀ b i X κ ρ u H c ht hc hu hr hP hH hY hprev
  let j := s.grid.firstFace (b.grid.atTime (i+1))
  let μ := (ν₀).restrict (h.safe j)
  have hj : j ≤ s.grid.k := (s.flat_shot b.grid (i+1)).bound
  obtain ⟨hl,he⟩ := hv ((Nat.cast_le.mpr hj).trans s.grid.count)
  have he' := he hu
  have pay := green_piece_price ha le_rfl hH
  refine ⟨hprev,?_⟩
  intro p
  have aux (Y : (ℕ → Ω) → ℂ) (hY : GreenPieces W μ ρ Y
      (A^D*H) (Real.exp (c*A)*H) ((A^36)⁻¹*H)) :
      Capped (μ.restrict (b.turnFailure i κ p)) 128 Y (A^(-1/5:ℝ)*H/2) := by
    refine Capped.mono ?_ pay
    refine hY.restrict (κ:=greenRate D A) (A:=A) (H:=256*(c+2)) Measure.restrict_le_self
      (b.turnFailure_meas i κ p) ?_ ?_
    · intro y S hS
      refine (b.turn_conditional i ht hc hr p y hS (hP y S hS)).trans ?_
      unfold greenVolume at hl he'
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) ?_
      · linarith only [hl]
      linarith only [he']
    refine (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 7^4)).trans (hf hH)
    have hpos := s.pos
    unfold Even.fee
    positivity
  refine ⟨?_,aux _ (hY p).2⟩
  intro x
  have h₁ := aux _ (hY x).1
  exact h₁.mono (by linarith only [h₁.pos])

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
