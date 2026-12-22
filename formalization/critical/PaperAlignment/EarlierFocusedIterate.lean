import PaperAlignment.EarlierProbeCharge
import PaperAlignment.EarlierFocusedState

/-! Iterate the actual insertion costs at each prefix, allowing a nonzero starting level. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedIterateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000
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
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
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

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}


variable {Q U : ℕ → C(UnitTorus,ℝ)} {S : ℝ}

def focusPart (s : Gauge W φ m B A) (l j : ℕ) (Q : ℕ → C(UnitTorus,ℝ)) :=
  ∑ r ∈ Finset.Ico l j, s.update r (Q r)

theorem simultaneousCharges.iterate
    (h : simultaneousCharges s x y (Finset.Ico l (obs)) H Q U)
    (hH : H.card ≤ n)
    (hR : 0 < R) (hS : 1200^n*R ≤ S) (hA : S ≤ A^3*Real.exp y)
    (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (hstep : ∀ j ∈ H, l ≤ j → j < s.grid.firstFace y →
      ∀ r, R ≤ r → 1200*r ≤ S →
      ∀ D, 0 ≤ D →
      EarlierOn x (1200*r) (focusPart s l j U - focusPart s l j Q) D →
      earlierWeight s x r j (Q j) (U j) ≤ C*(Z+D)) :
    let T := (1+n*C)^n*Z
    innerCharge s x R (Finset.Ico l (obs)) Q U ≤ T ∧
    ∀ j ≤ s.grid.firstFace y, EarlierOn x R (focusPart s l j U - focusPart s l j Q) T := by
  intro T
  have hh : R ≤ A^3*Real.exp y :=
    (le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1200))).trans (hS.trans hA)
  let J := Finset.Ico l (obs) ∩ H
  let a := fun j r => earlierWeight s x r j (Q j) (U j)
  have hi : J.card ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans hH
  have hc₀ : innerCharge s x R (Finset.Ico l (obs)) Q U ≤ T := by
    rw [h R hh]
    refine (le_add_of_nonneg_left hZ).trans
      (earlier_probe_iteration (a:=a) hi hR hZ hC ?_ (le_refl R) hS)
    intro j hj r hr hs
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hj).1
    apply hstep j (Finset.mem_inter.mp hj).2 hl hu r hr hs
      (innerCharge s x (1200*r) (J ∩ Finset.range j) Q U) innerCharge_nonneg
    unfold J
    rw [← h.prefix hu.le (hs.trans hA)]
    exact innerCharge_test
  refine ⟨hc₀,?_⟩
  intro j hj v hv
  apply (innerCharge_test (s:=s) (Q:=Q) (U:=U) (D:=Finset.Ico l j) (x:=x) (R:=R) v hv).trans
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hc₀) (norm_nonneg _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,(Finset.mem_Ico.mp hr).2.trans_le hj⟩
  exact fun r _ _ => mul_nonneg (div_nonneg q.setup.nonneg (s.grid.pos _).le) (earlierPeak_above _ _ _).1

@[simp] theorem focusPart_zero (s : Gauge W φ m B A) (l j : ℕ) :
    focusPart s l j (fun _ => 0) = 0 := by
  simp [focusPart]

end Board
end Gauge
end Critical.Shield.Method.Vary