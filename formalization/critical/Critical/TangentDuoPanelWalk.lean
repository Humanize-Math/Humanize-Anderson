import Critical.TangentDuoPanelReading
import Critical.TangentDuoPanelMotion
import Critical.TangentDuoPanelStages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelWalkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelWalkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

variable {p' b₀ r : ℕ}
local notation "σ₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "τ" => s.startTime

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_earlier (hl : l ∈ b.faces j)
    (ht : s.grid.t (l+1) ≤ A^o*s.grid.t 0) (hi : i ≤ j) :
    (level) i < s.grid.k ∧ s.grid.t ((level) i+1) ≤ A^o*s.grid.t 0 ∧
    (b.corner i).S ≤ A^o*τ := by
  have hf := (b.terminal_levels hi).trans (Finset.mem_Ico.mp hl).1
  have hk : l+1 ≤ s.grid.k := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (j+1)).bound
  have hu : s.grid.t ((level) i + 1) ≤ s.grid.t (l+1) := by
    clear ht hl
    induction l,hf using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact (ih (Nat.le_of_succ_le hk)).trans (s.grid.step (l+1) hk).1
  refine ⟨lt_of_lt_of_le (Nat.lt_succ_of_le hf) hk,hu.trans ht,?_⟩
  have he := (s.flat_shot b.grid i).arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hf))
  rw [Mesh.logPoint,min_eq_left hk] at he
  rw [s.grid.start] at ht
  rw [b.corner_time]
  exact ((Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mp
    ((Real.le_log_iff_exp_le (Real.sqrt_pos.mpr (s.grid.pos _))).mp he)).trans ht

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_begin_depth (hj : j < b.grid.part.count) (hl : l ∈ b.faces j)
    (ht : s.grid.t (l+1) ≤ A^o*s.grid.t 0) : j + 1 ≤ layers θ o := by
  have hA := s.pos
  have ha := Real.log_pos b.grid.fit.positive
  have hθ := b.grid.fit.power
  have hh : (j:ℝ)*(θ*Real.log A) ≤ b.grid.atTime j - b.grid.atTime 0 := by
    clear ht hl
    induction j with
    | zero => simp
    | succ j ih =>
      have hz := b.grid.ratio (Nat.lt_of_succ_lt hj)
      obtain ⟨hx,_⟩ := hz
      rw [FlatGrid.scale,FlatGrid.scale,←Real.exp_sub,Real.rpow_def_of_pos hA,Real.exp_le_exp] at hx
      push_cast
      linarith only [hx,ih (Nat.lt_of_succ_lt hj)]
  have he : τ ≤ (b.grid.scale 0)^2 := by
    have hu := (s.grid.onArc (s.flat_shot b.grid 0).bound (s.flat_shot b.grid 0).arc).before
    change s.grid.t _ ≤ RealAxis.HeatSymbol.time (-b.grid.atTime 0) at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) (s.flat_shot b.grid 0).bound).trans hu)
  have he' := (b.panel_earlier hl ht (i:=j) le_rfl).2.2.trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  rw [b.corner_time,FlatGrid.scale,FlatGrid.scale] at he'
  have hu := Real.log_le_log (by positivity) he'
  rw [Real.log_pow,Real.log_exp,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp] at hu
  push_cast at hu
  apply Nat.succ_le_succ
  have hx : (j:ℝ) ≤ (2*(o:ℝ)+1)/θ := by
    rw [le_div_iff₀ hθ]
    apply le_of_mul_le_mul_right _ ha
    linarith only [hh,hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) o) ha.le,ha]
  exact_mod_cast hx.trans (Nat.le_ceil _)

theorem panel_walk (hw : A ≤ -w.1) (hφ : 4*φ.radius ≤ A)
    (hm : 2*m.d.φ.radius ≤ A) (hθ : 1 ≤ θ*Real.log A)
    (hb : ∀ i < j+1, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|)
    (hu : ∀ l ≤ s.grid.k, ‖push (last) (h.channels l)‖ ≤ A/s.startTime)
    (hs : ∀ i ≤ j, (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hK : RateProbes s K)
    (hp : 128 ≤ 2*p') (hy : Even.Bound ν₀ (2*p') h.width (A^5/τ))
    (hD : shortSize s (forward (r₀) w.2.1.2.1 X) ≤ D)
    (he : 4*basisCharge*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (24*A)*D)
    (hr : ∀ i ≤ j, (1+allGain m K)^((level) i) ≤ A^r)
    (hS : ∀ i ≤ j, (b.corner i).S ≤ A^o*τ)
    (htr : ∀ i ≤ j, prefixRate m ((level) i) ≤ A^b₀)
    (hk : k ≤ j+1)
    (hl : l ≤ s.grid.k) (hL : prefixRate m l ≤ A^b₀) :
    Even.Capped ν₀ (2*p') (b.terminalValue k X (b.terminalWalk X k) l)
      (((1+transferPrice s D₀ A p' o b₀)^(k+1)*(A^(r+5)*D))/τ) := by
  have hA := s.pos
  have hτ := s.startTime_pos
  have hd := (shortSize_nn s _).trans hD
  let T := transferPrice s D₀ A p' o b₀
  have ht := transferPrice_nn s D₀ A p' o b₀
  have ht' : 1 ≤ 1+T := le_add_of_nonneg_right ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hv := rowPrice_nn s D₀ A o
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    let L := (1+T)^k*(A^(r+5)*D)
    have hℓ : 0 ≤ L := by unfold L; positivity
    have hu' : A^(r+5)*D ≤ L := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht')
    have hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p') ((b.terminalWalk X k i).read t)
        (rowPrice s D₀ A o*L/σ₀) := by
      intro i hi x
      have hi' : i ≤ j := Nat.le_of_lt_succ (hi.trans_le hk)
      refine b.panel_reading hi (hs i hi') hg hK hp hy hD he (hr i hi')
        (hS _ hi') hu' ?_ x
      have hf := (s.flat_shot b.grid i).bound
      refine (ih i hi (hi.le.trans hk) hf (htr i hi')).mono ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht' hi) (by positivity)) hτ.le
    have hx := b.panel_motion hw hφ hm hθ
      (fun i hi => hb i (hi.trans_le hk)) hl (hu l hl) (by omega : p' ≠ 0) (mul_nonneg hv hℓ) hq
    refine hx.mono ?_
    have hnn := Even.pairCost_one p'
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    refine le_trans (b:=T*L/τ) (le_of_eq ?_) ?_
    · unfold T transferPrice
      ring
    rw [pow_succ',mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hℓ) hτ.le


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

