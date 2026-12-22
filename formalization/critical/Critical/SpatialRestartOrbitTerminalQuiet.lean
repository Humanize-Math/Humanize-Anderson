import Critical.SpatialRestartOrbitTerminalGreen

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalQuietInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "UV" => UnitTorusL2
local notation "head₁" => s.grid.firstFace y
variable {v : Input} {a ε γ : ℝ} {k : ℕ}

theorem weight_front (hs : b.EarlierSize k X v a H c)
    (r : s.Shot y)
    (hc : s.Account (Real.exp (2*A)))
    (hr : (4/β^2) ≤ Real.exp A)
    (hH : 0 ≤ H) :
    Capped ν₀ 128 (fun z => (h.contact r.bound r.arc).S * ‖b.earlierMark k X v a r z‖) (Real.exp ((c+13)*A)*H) := by
  let T := h.contact r.bound r.arc
  have hp := s.pos
  have h₄ : 4 ≤ A := by linarith only [s.large]
  have hK : 0 ≤ kineticCost s := kineticCost_nn s
  have hu : T.S ≤ 1 := h.observation_time r.bound r.arc
  have hS := T.positive
  have hβ := q.beta
  obtain ⟨Z,hZ,hz⟩ := hs.2 _ r.bound
  have hv : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp (c*A)*H :=
    le_trans ((norm_snd_le v.2.1.2).trans
      ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))) hs.1
  have hconst := Bound.constant (p:=128) (μ:=ν₀) (x:=‖Trajectory.Body.kinetic v.2.1‖)
    ((Real.norm_of_nonneg (norm_nonneg _)).le.trans hv)
  have hg := hconst.add hZ.norm (by decide)
  have hk : kineticCost s + 1 ≤ Real.exp ((10+1)*A) :=
    (add_le_add le_rfl (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 10*A))).trans
      (bill_price hc le_rfl)
  have h₃ : 3 ≤ Real.exp A := by linarith only [h₄,Real.add_one_le_exp A]
  let L := (4/β^2) * (kineticCost s + 1)
  have hL : 0 ≤ L := by unfold L; positivity
  refine (hg.capped.weighted hL ?_).mono ?_
  · filter_upwards [hz] with z hz
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ T.S * ‖b.earlierMark k X v a r z‖)]
    have hb := Reading.sandwich_budget T z hu (h.bounded r.bound (restore W z))
      v.2.1 (b.earlierJet k X v a (head₁) z)
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    unfold L
    rw [←mul_assoc,mul_div_cancel₀ _ hS.ne',mul_assoc (4/β^2) (kineticCost s + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Trajectory.Body.kinetic v.2.1‖ + ‖Z z‖)]
    have hz' := hz.trans (le_abs_self (Z z))
    rw [Real.norm_eq_abs]
    unfold kineticCost at hK ⊢
    nlinarith only [hK,norm_nonneg (Trajectory.Body.kinetic v.2.1),hz',
      mul_nonneg hK (norm_nonneg (b.earlierJet k X v a (head₁) z)),
      mul_le_mul_of_nonneg_left hz' hK]
  have hs₀ : Real.exp (c*A)*H + 2*(Real.exp (c*A)*H) ≤ Real.exp A*(Real.exp (c*A)*H) := by
    linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ Real.exp (c*A)*H)]
  refine (mul_le_mul (mul_le_mul hr hk (by positivity) (Real.exp_pos _).le) hs₀
    (by positivity) (by positivity)).trans_eq ?_
  simp only [← mul_assoc,← Real.exp_add]
  ring_nf


theorem turn_coarse (i : ℕ) (X : Column)
    (hs : b.EarlierSize (i+1) X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H c)
    (hc : s.Account (Real.exp (2*A))) (hr : 4/β^2 ≤ Real.exp A)
    (hH : 0 ≤ H) :
    Bound ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (fun z => (b.front i).S * ‖b.afterTurn i X z‖) (Real.exp ((c+13)*A)*H) :=
  ((b.weight_front hs (s.flat_shot b.grid i) hc hr hH).mono_measure
    Measure.restrict_le_self).bound
    (aestronglyMeasurable_const.mul (b.turn_meas i X).norm)

omit [StandardBorelSpace Ω] [Nonempty Ω]

private theorem turn_vanish (h : s.Room w) {z : ℕ → Ω} {x : UnitTorus}
    {i j : ℕ} (hij : i ≤ j) {v : UnitTorusDomain} (hv : Screen.Supported v (testing R x))
    (hθ : ∀ l ∈ Finset.Ico i j, s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2 < ε)
    (hg : h.Vacant z x R ε i j) :
    (s.potentialAt j w z-s.potentialAt i w z) (v:UV) = 0 := by
  induction hij with
  | refl => simp
  | @step l hl ih =>
    have hh : Finset.Ico i l ⊆ Finset.Ico i (l+1) :=
      Finset.Ico_subset_Ico_right (Nat.le_succ _)
    have hu := ih (fun k hk => hθ k (hh hk)) (fun k hk => hg k (hh hk))
    have hj : l ∈ Finset.Ico i (l+1) := Finset.mem_Ico.mpr ⟨hl, Nat.lt_succ_self _⟩
    rw [h.evolve,add_sub_right_comm,ContinuousLinearMap.add_apply,hu,zero_add]
    exact quiet_insert s l (h.mask l z) hv (hg l hj (hθ l hj))

def turnVacant (j : ℕ) (x : UnitTorus) : Set (ℕ → Ω) :=
  {z | h.Vacant z x ((A/2)^2*Real.sqrt (b.front (j+1)).S)
      (2*(b.front (j+1)).S) ((level) j) ((level) (j+1))}

theorem turnVacant_meas (j : ℕ) (x : UnitTorus) :
    MeasurableSet (b.turnVacant j x) :=
  h.vacant_meas _ _ _ _ _

set_option maxHeartbeats 85000 in
private theorem turn_patch (j : ℕ)
    {z : ℕ → Ω} {x : UnitTorus} (hv : z ∈ b.turnVacant j x)
    {u : UnitTorusDomain}
    (hu : Screen.Supported u (testing ((A/2)^2*Real.sqrt (b.front (j+1)).S) x)) :
    ((b.front (j+1)).b.V z - (b.front j).b.V z) (u:UV) = 0 := by
  change ((Room.stage h ((level) (j+1))).V (restore W z) -
    (Room.stage h ((level) j)).V (restore W z)) (u:UV) = 0
  rw [← h.potential,← h.potential]
  refine turn_vanish (i:=(level) j) (j:=(level) (j+1)) (z:=z) (ε:=2*(b.front (j+1)).S)
    h (b.terminal_levels (Nat.le_succ _)) hu ?_ hv
  intro l hl
  let r := s.flat_shot b.grid (j+1)
  have ht := (s.grid.increasing (show l+1 ≤ (level) (j+1) from (Finset.mem_Ico.mp hl).2)
    r.bound).trans (s.grid.onArc r.bound r.arc).before
  have hp := (b.front (j+1)).positive
  have hA : 1 ≤ (⌊A⌋₊:ℝ) := by
    have := Nat.lt_floor_add_one A
    linarith only [s.large,this]
  exact ((div_le_self (s.grid.pos _).le (one_le_pow₀ hA)).trans ht).trans_lt
    (lt_mul_of_one_lt_left hp (by norm_num))

theorem turn_insert (j : ℕ)
    {z : ℕ → Ω} {x : UnitTorus} (hv : z ∈ b.turnVacant j x)
    {F : ℝ} (hw : WarmLeg (b.front (j+1)) z x (A/2) F γ) :
    let a := b.front (j+1)
    let o := b.front j
    ‖Reading.inserted a o z x‖ ≤
      a.base*(‖a.b.V z-o.b.V z‖*(F/a.S*Real.exp (-(γ*(A/2)^2)))) := by
  intro a o
  obtain ⟨_,u,hu,he⟩ := hw
  let T := a.b.V z-o.b.V z
  have hq : T (u:UV) = 0 := b.turn_patch j hv hu
  have hh : Reading.pulse a x = (a.base:ℂ) • normalPulse a x := by
    rw [normalPulse,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ a.base_pos.ne',
      Complex.ofReal_one, one_smul]
    rfl
  change ‖T (a.G z (Reading.pulse a x))‖ ≤ _
  rw [hh,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg a.base_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ a.base_pos.le
  rw [← sub_zero (T _),←hq,←map_sub]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))


def turnHigh (i : ℕ) (κ : ℝ) (x : UnitTorus) : Set (ℕ → Ω) :=
  {z | A^(-1/3:ℝ) < Green.pressure (b.front i) z x (Real.exp (b.grid.atTime (i+1))) κ}

theorem turnHigh_meas (i : ℕ) (κ : ℝ) (x : UnitTorus) :
    MeasurableSet (b.turnHigh i κ x) :=
  measurableSet_lt measurable_const (Green.pressure_meas _ _ _ _)

def turnFailure (i : ℕ) (κ : ℝ) (p : Atom) : Set (ℕ → Ω) :=
  (b.turnHigh i κ p.1 ∪ b.turnHigh i κ p.2) ∪
    ((b.turnVacant i p.1)ᶜ ∪ (b.turnVacant i p.2)ᶜ)

theorem turnFailure_meas (i : ℕ) (κ : ℝ) (p : Atom) :
    MeasurableSet (b.turnFailure i κ p) :=
  ((b.turnHigh_meas i κ p.1).union (b.turnHigh_meas i κ p.2)).union
    ((b.turnVacant_meas i p.1).compl.union (b.turnVacant_meas i p.2).compl)

theorem turn_potential (k : ℕ) (ha : s.Account (Real.exp (2*A)))
    (z : ℕ → Ω) : ‖(b.front k).b.V z‖ ≤ Real.exp (8*A) := by
  let p := s.flat_shot b.grid k
  refine (h.bounded p.bound (restore W z)).trans (ha.spread.trans_eq ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  ring_nf

theorem turn_clear (g : Green.Scheme β heatCost) (i : ℕ)
    (ha : s.Account (Real.exp (2*A))) (hf : 1/β ≤ Real.exp A)
    (hc : 0 ≤ c) {F : ℝ} (hd : 0 ≤ F)
    (ht : 2*Real.exp (8*A)*F*Real.exp (-(γ*(A/2)^2)) ≤ Green.allowance c A)
    (hw : ∀ z x, WarmLeg (b.front (i+1)) z x (A/2) F γ)
    {p : Atom} {z : ℕ → Ω} (hz : z ∉ b.turnFailure i g.κ p)
    (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
    let a := b.front (i+1)
    let o := b.front i
    Green.Small a o z x (Real.exp (-a.s)) g.κ g.L (A^(-1/3:ℝ)) (Green.allowance c A) := by
  intro a o
  have hh : z ∉ b.turnHigh i g.κ x ∧ z ∈ b.turnVacant i x := by
    simp only [turnFailure, Set.mem_union,Set.mem_compl_iff,not_or,not_not] at hz
    rcases Set.mem_insert_iff.mp hx with h|h
    · rw [h]; exact ⟨hz.1.1,hz.2.1⟩
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨hz.1.2,hz.2.2⟩
  have hp : Green.pressure o z x (Real.exp (-a.s)) g.κ ≤ A^(-1/3:ℝ) := by
    change Green.pressure o z x (Real.exp (- -b.grid.atTime (i+1))) g.κ ≤ _
    rw [neg_neg]
    exact not_lt.mp hh.1
  let r := s.flat_shot b.grid i
  have hb : o.S ≤ 1 := h.observation_time r.bound r.arc
  have h₁ : o.S ≤ a.S := by
    dsimp only [a,o]
    rw [b.front_time,b.front_time]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (b.grid.ordered (Nat.le_succ i)) (by norm_num))
  have h₂ : ‖a.b.V z-o.b.V z‖ ≤ 2*Real.exp (8*A) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (b.turn_potential (i+1) ha z)
      (b.turn_potential i ha z))
  have h₃ := Green.modest (by linarith only [s.large] : 2 ≤ A) hf hb (b.turn_potential i ha) z
  exact Green.small_of_insert g.lower h₁ hb (by linarith only [s.large]) le_rfl hc h₃ h₂ hp hd ht
    (b.turn_insert i hh.2 (hw z x))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
