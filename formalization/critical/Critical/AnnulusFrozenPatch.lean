import Critical.AnnulusFrozenEdge
import Critical.AnnulusFrozenPulse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenPatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_patch_jump (a : Contact (ℕ → Ω) β)
    (z : ℕ → Ω) (x : PT) (V : ℕ → Op) {Q : ℕ → C(UnitTorus,ℝ)} {R E : ℝ} {M : ℕ → ℝ}
    (hu : a.S ≤ 1) (hi : i ≤ k) (hm : Frozen.Reference.Active s Q x.2 R i k M)
    (ht : Edge a z x.2 R E) (hv : ∀ l ∈ Finset.Ico i k, V (l+1) = V l + s.update l (Q l)) :
    ‖Reading.jump a z (V k-V i) x‖ ≤
      patchBill β a.S ‖V k-V i‖ E (Room.payment s i k M) := by
  obtain ⟨u,hs,hh⟩ := ht
  apply Reading.jump_right a z hu
  have hc : V k - V i = ∑ l ∈ Finset.Ico i k, s.update l (Q l) := by
    rw [← Finset.sum_Ico_sub V hi]
    refine Finset.sum_congr rfl ?_
    intro l hl
    rw [hv l hl,add_sub_cancel_left]
  have he := Frozen.Reference.patch_bound hm hs (Reading.column_budget a z hu x.2) hh hc
  exact he.trans_eq (by ring)

def frozenPointLaw (l : ℕ) := (ν₀).restrict ((h₀).frozenSafe (level s N θ l))

def frozenForce (hk : k ≤ endIndex) (X : TangentV) (l : ℕ) (z : ℕ → Ω) :=
  -(scaling w A (r₀) X) • d.frozenState hk X z l


def frozenJump (hj : j < Tangent.Radii.count N A θ) (X : TangentV) (x : PT) (z : ℕ → Ω) : ℂ :=
  Reading.jump (d.frozenSite (j:=j+1) hj) z
    (d.frozenForce (k:=j+1) hj X (level s N θ (j+1)) z -
      d.frozenForce (k:=j+1) hj X (level s N θ j) z) x

def frozenSpent (hj : j < Tangent.Radii.count N A θ) (z : ℕ → Ω) (X : TangentV) :=
  ‖d.frozenForce (k:=j+1) hj X (level s N θ (j+1)) z -
    d.frozenForce (k:=j+1) hj X (level s N θ j) z‖

def frozenActive (hj : j < Tangent.Radii.count N A θ) (X : TangentV) (z : ℕ → Ω) (x : UnitTorus) (M' : ℕ → ℝ) :=
  Frozen.Reference.Active s (fun l => (h₀).frozenRate l z (passing w A (r₀) X)
      (d.frozenState (k:=j+1) hj X z l)) x
    (A^2*Real.sqrt (d.frozenSite (j:=j+1) hj).S) (level s N θ j) (level s N θ (j+1)) M'

def frozenBill (hj : j < Tangent.Radii.count N A θ) (X : TangentV) (z : ℕ → Ω) (E W₀ : ℝ) : ℝ :=
  patchBill β (d.frozenSite (j:=j+1) hj).S (d.frozenSpent hj z X) E
    (scaling w A (r₀) X * W₀)

theorem frozen_jump_patch (hj : j < Tangent.Radii.count N A θ) (hr : Regime C N θ) (x : PT) :
    ∀ᵐ (z : ℕ → Ω) ∂d.frozenPointLaw (j+1), ∀ (M' : ℕ → ℝ) (E : ℝ),
      d.frozenActive hj X z x.2 M' →
      Edge (d.frozenSite (j:=j+1) hj) z x.2 (A^2*Real.sqrt (d.frozenSite (j:=j+1) hj).S) E →
      ‖d.frozenJump hj X x z‖ ≤ d.frozenBill hj X z E
        (Room.payment s (level s N θ j) (level s N θ (j+1)) M') := by
  let i := level s N θ j
  let k := level s N θ (j+1)
  have hi : i ≤ k := d.level_le hj (Nat.le_succ j) hr
  have hd := d.frozen_evolution (k:=j+1) (i:=i) hj X (by linarith only [s.large])
    (s.scheduled d.fit d.small hj).bound le_rfl
    (fun a ha => d.level_le hj.le (Nat.le_of_lt_succ ha) hr)
  filter_upwards [hd] with z hz
  intro M' E hm hE
  let a := d.frozenSite (j:=j+1) hj
  have ha : a.S ≤ 1 := under ((d.radius_upper (show j+1 ≤ endIndex from hj)).trans
    (by linarith only [s.pos]))
  have h₃ := frozen_patch_jump a z x (d.frozenState (k:=j+1) hj X z) ha hi hm hE hz
  have hc : 0 ≤ scaling w A (r₀) X := (Shot.factor_pos A (r₀) w.2.1.2.1 X).le
  rw [frozenJump,frozenBill,frozenSpent,frozenForce,frozenForce,←smul_sub,Reading.jump_scale,norm_mul,
    Complex.norm_real,norm_smul,norm_neg,Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left h₃ hc).trans_eq ?_
  unfold patchBill
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
