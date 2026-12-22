import PaperAlignment.PowerLensMildMotion
import PaperAlignment.PowerLensTrialBudget
import PaperAlignment.PowerLensMildCells
import PaperAlignment.EarlierNearPointwise
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMild256iEarlierTrialBudget1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}
open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ
open Alarm.OffBall
variable {i l : ℕ}
variable {K₀ : ℝ}

variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_256 (huσ : σ ≤ 1) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ {i k : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ →
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Capped ν₀ 256 (d.shortAnnularEntry hσ e i k X u)
        (2*(Real.exp ((historyExponent m+56)*A)*H)) := by
  filter_upwards [trial_jump_short_global_moments hσ W φ m B hh huσ] with N hf
  intro A θ M s w d ha hw X H hv i k hi hk t e u
  have he := d.shortAnnularEntry_eq hσ e hi hk X u
  have hm := ((hf d ha hw X hv hk e u).capped.sub (hf d ha hw X hv (hi.trans hk) e u).capped (by decide))
  rw [←two_mul] at hm
  exact hm.major (he.mono fun _ h => (congrArg norm h).le)

theorem mild_zero_motion (huσ : σ ≤ 1) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ {i k : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ →
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Capped ν₀ 256 (d.shortAnnularEntry hσ e i k X u)
        (2*(Real.exp ((historyExponent m+56)*A)*H)) := by
  filter_upwards [jump_short_global_moments hσ W φ m B hh huσ] with N hf
  intro A θ M s w d ha hw X H hv i k hi hk t e u
  have he := d.shortAnnularEntry_eq hσ e hi hk X u
  have hm := ((hf d ha hw X hv hk e u).capped.sub (hf d ha hw X hv (hi.trans hk) e u).capped (by decide))
  rw [←two_mul] at hm
  exact hm.major (he.mono fun _ h => (congrArg norm h).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildPointwiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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

namespace Room

variable (h : s.Room w)
local instance ulMildPointwiseiEarlierNearPointwiseMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildPointwiseiEarlierNearPointwiseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


variable {D m₀ : ℝ} {p : Atom} {v u : Directions n} {z' : ℕ → Ω}



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
theorem mild_motion_sides (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ) (hc : D ≤ κ*(m₀/2))
    (b : Seed.Cover r) (u : (ℕ → Ω) → Directions n)
    (p : Atom) (hu : ∀ i, Bound μ d (fun w => crudeCell b i (u w)) Y) :
    ∃ U : (ℕ → Ω) → ℝ,
      Bound μ d U ((G*Real.exp (-(D/2))) * (packing (κ/2) * Y)) ∧
      ∀ z z', h.MildLocalJump hσ n k z a κ r G → h.MildLocalJump hσ n k z' a κ r G →
      (∀ t : Directions n, ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z t) p -
        Reading.shortJump a hσ z' (h.jointRate (coord n) k z' t) p‖ ≤ G * ‖t‖ * Real.exp (-D)) →
      (∀ i, dist (b.center i) p.1 ≤ m₀*r/2 → crudeCell b i (u z) = crudeCell b i (u z')) →
      ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z (u z)) p -
        Reading.shortJump a hσ z' (h.jointRate (coord n) k z' (u z')) p‖ ≤ U z + U z' := by
  let c (i : Fin b.n) := Real.exp (-(κ/2)*(dist (b.center i) p.1/r))
  have hc' (i) : 0 ≤ c i := (Real.exp_pos _).le
  have hf (i) : Bound μ d (fun w => c i * ‖crudeCell b i (u w)‖) (c i * Y) := by
    simpa only [Real.norm_of_nonneg (hc' i)] using (hu i).norm.scale (c i)
  let F := G*Real.exp (-(D/2))
  have hF : 0 ≤ F := by unfold F; positivity
  have hs := (Bound.sum (C:=fun i => c i * Y) (T:=fun i w => c i * ‖crudeCell b i (u w)‖)
    hd Finset.univ (fun i _ => hf i)).scale F
  rw [Real.norm_of_nonneg hF,← Finset.sum_mul] at hs
  refine ⟨_,hs.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (crudeCell_weight b hr hr' (by positivity : 0 < κ/2) p.1) (hu (b.label p.1)).pos) hF),?_⟩
  intro z z' hz hz' ht he
  rw [mild_motion_split hσ b h k z,mild_motion_split hσ b h k z',← Finset.sum_sub_distrib,
    smul_eq_mul,smul_eq_mul,← mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [←mul_add]
  exact mild_motion_gradient_change hσ hG hr hk.le hc hz hz' ht _
    (motion_supported hr b i (u z)) (motion_supported hr b i (u z')) (he i)

end Room
end Gauge
end Critical.Shield.Method.Vary
end

