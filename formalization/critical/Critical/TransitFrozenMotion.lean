import Critical.AnnulusEvenNormalize
import Critical.TransitFrozenSquare
import Critical.TransitFrozenPropagate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
namespace Room.RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} (d : h.RawMotion j Γ I)

def frozen : ℕ → (ℕ → Ω) → Operator :=
  h.frozenResponse (coord (j+1)) d.perturb (d.offset : Measure Γ)

theorem frozen_later (ha : 1 ≤ A) {i l k : ℕ} (hk : k ≤ s.grid.k) (hl : l ≤ k)
    (hu : ∀ a ∈ Finset.Ico i l, d.off (a+1)) :
    ∀ᵐ z ∂(ν₀).restrict (h.frozenSafe k),
      h.FrozenFollows z 0 (fun a => d.frozen a z) i l := by
  have he := h.frozen_propagates (coord (j+1)) d.perturb (d.offset : Measure Γ)
    (i:=i) (hl.trans hk) (fun a ha' => d.silent ha (hu a ha'))
  refine ae_mono (Measure.restrict_mono ?_ le_rfl) he
  intro z hz hbad
  apply hz
  rcases hbad with hbad|hbad
  · exact Or.inl hbad
  obtain ⟨a,ha',ha''⟩ := Set.mem_iUnion₂.mp hbad
  exact Or.inr (Set.mem_iUnion₂.mpr
    ⟨a,Finset.mem_range.mpr ((Finset.mem_range.mp ha').trans_le hl),ha''⟩)

end Room.RawMotion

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




/-- The mask observations use the frozen reference. The base potential,
auxiliary directions, and all linear readings of the tape are unchanged. -/
def frozenMotion (hk : k ≤ endIndex) (X : TangentV) := (d.motion hk X).frozen

def frozenScaled (hk : k ≤ endIndex) (X : TangentV) (l : ℕ) (z : ℕ → Ω) :=
  scaling w A (r₀) X • d.frozenMotion hk X l z

theorem frozen_high {p : ℕ} (hn : p ≠ 0) (hk : k ≤ endIndex) (X : TangentV) {D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (coord (endLevel+1)) l‖ ≤ C)
    (hb : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p) ((d.walk X k i).read t)
      (D / scaling w A (r₀) X))
    (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ (2*p) (d.frozenScaled hk X l) (C * annularGain A p * D) := by
  let c := scaling w A (r₀) X
  have hv : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let u := d.motion hk X
  let b := scan (d.walk X k) N θ k
  have he : Even.Bound ν₀ (2*p) (u.perturb.average (u.offset : Measure UnitTorus))
      (annularGain A p*(D/c)) :=
    b.average_even W ((h₀).channels (endLevel)) (ρ:=(u.offset:Measure UnitTorus))
      (u.pairs.stencil (endLevel)) hn (div_nonneg hd hv.le)
      (fun i t => hb i.1.1 i.1.1.isLt (place i t))
  have hr : ∀ᵐ z ∂ν₀, ‖d.frozenScaled hk X l z‖ ≤
      c*C*‖u.perturb.average (u.offset : Measure UnitTorus) z‖ := by
    refine .of_forall fun z => ?_
    change ‖c • u.frozen l z‖ ≤ _
    rw [_root_.norm_smul c (u.frozen l z),Real.norm_of_nonneg hv.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((((h₀).frozenNoise (coord (endLevel+1)) l z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((h₀).frozenNoise_bound (coord (endLevel+1)) hl z).trans (hg l hl))
        (norm_nonneg _))) hv.le
  refine (he.capped.weighted (mul_nonneg hv.le hc) hr).mono ?_
  exact le_of_eq (by field_simp; ring)

theorem frozen_ceiling {p : ℕ} (hn : p ≠ 0) (hk : k ≤ endIndex) (X : TangentV)
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (coord (endLevel+1)) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (ha : annularGain A p ≤ Real.exp (13*A)) (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ (2*p) (d.frozenScaled hk X l)
      (Real.exp ((historyExponent m+39)*A)*scaling w A (r₀) X) := by
  have hc : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hp : 0 ≤ (β/2)^2 * Shot.speed m A :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hd := mul_nonneg (Real.exp_pos (10*A)).le hc.le
  refine (d.frozen_high hn hk X hp hd hg ?_ l hl).mono ?_
  · intro i _ t
    rw [mul_div_cancel_right₀ _ hc.ne']
    exact d.row_ceiling _ _ _ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hv ha
    (annularGain_nn _ _) (Real.exp_pos _).le) hd).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
