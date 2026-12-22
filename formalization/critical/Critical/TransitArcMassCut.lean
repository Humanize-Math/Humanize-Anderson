import Critical.TransitArcMassPath
import Critical.AlarmAlignPack
import Critical.FastWaveLine

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMassCutInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {d u₀ u₁ t : ℝ}

def cutNode (j : ℕ) (p z : Record.Box) (c : ℝ → ℝ) (t : ℝ) :=
  pack j (curve j p z (t,c t)) p

theorem cutNode_read (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hb : β ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : Inside (scale j) (curve j p z (t,c t))) :
    Record.Box.clock j (cutNode j p z c t) = Link.time j p z t ∧
      (cutNode j p z c t).coordinates = matrix p z t := by
  have hh : state j (cutNode j p z c t) = curve j p z (t,c t) := pack_id hi p
  refine ⟨?_,congrArg kinetic hh⟩
  have hy := clock_eq (scale_pos j) _ (state_inside j (cutNode j p z c t))
  rw [state_record] at hy
  rw [← e.actual_clock w hb t (c t) ht]
  conv_rhs => rw [← hh]
  rw [Trajectory.Body.clock,state_matrix,← hy]
  rfl

def piece (u v t : ℝ) := u+t*(v-u)

theorem piece_mem (hu : u₀ ∈ Icc (0:ℝ) 1) (hv : u₁ ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : piece u₀ u₁ t ∈ Icc (0:ℝ) 1 := by
  have hh : piece u₀ u₁ t = (1-t)*u₀+t*u₁ := by unfold piece; ring
  rw [hh]
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu.1) (mul_nonneg ht.1 hv.1),
    (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hu.2)
      (mul_le_of_le_one_right ht.1 hv.2)).trans_eq (sub_add_cancel _ _)⟩

theorem piece_lip (u v : ℝ) : ∃ H : ℝ≥0, LipschitzWith H (piece u v) := by
  refine ⟨⟨|v-u|,abs_nonneg _⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,Real.dist_eq,piece,piece,add_sub_add_left_eq_sub,
    ← sub_mul,abs_mul,mul_comm]
  exact le_rfl

theorem piece_curve {p' z' : Record.Box}
    (h₀ : Record.Box.clock j p' = Link.time j p z u₀ ∧ p'.coordinates = matrix p z u₀)
    (h₁ : Record.Box.clock j z' = Link.time j p z u₁ ∧ z'.coordinates = matrix p z u₁)
    (t d : ℝ) : curve j p' z' (t,d) = curve j p z (piece u₀ u₁ t,d) := by
  have ht : Link.time j p' z' t = Link.time j p z (piece u₀ u₁ t) := by
    simp only [Link.time,h₀.1,h₁.1,piece]
    ring
  have hm : matrix p' z' t = matrix p z (piece u₀ u₁ t) := by
    ext k
    simp only [matrix,h₀.2,h₁.2,piece,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [curve,ht,hm]

end Gauge
end Critical.Shield.Method.Vary
