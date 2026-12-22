import Critical.TransitArcReplaySlice

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayCutInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayCutSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

structure ReplayInsertion (V W : Op) (y : UnitTorus) (w A : ℝ) : Prop where
  bound : ‖V‖ ≤ A
  common : LocalMatch V W y w
  support : ∀ f, Inside f y w → Inside (V f) y (2*w)

def replayCut (p : Cover w) (i : Fin p.n) (V S T : Op) :=
  Drop.cut p i V (S unitVector) (T unitVector)

variable {S' T' : Op}

theorem ReplayInsertion.test (h : ReplayInsertion V W (p.center i) w A)
    (hw : 0 < w) (hF : 0 ≤ F) (hs : ReplayLocal S S' (p.center i) w A F)
    (ht : ReplayLocal T T' (p.center i) w A F) :
    |replayCut p i V S T| ≤ A^3 ∧
    |replayCut p i V S T-replayCut p i W S' T'| ≤ 2*A^3*F := by
  have ha := (norm_nonneg _).trans h.bound
  let g := slice p i (T unitVector)
  let g' := slice p i (T' unitVector)
  have hg : Inside g (p.center i) w := slice_inside _ _ _
  have hg' : Inside g' (p.center i) w := slice_inside _ _ _
  have hb : ‖V g‖ ≤ A*A :=
    (V.le_of_opNorm_le h.bound _).trans (mul_le_mul_of_nonneg_left
      ((slice_norm _ _ _).trans (replay_unit_le ht.left)) ha)
  have he : ‖V g-V g'‖ ≤ A*(A*F) := by
    rw [← map_sub]
    exact (V.le_of_opNorm_le h.bound _).trans
      (mul_le_mul_of_nonneg_left (ht.slice_change hw hF) ha)
  change |(⟪S unitVector,V g⟫_ℂ).re| ≤ _ ∧
    |(⟪S unitVector,V g⟫_ℂ).re - (⟪S' unitVector,W g'⟫_ℂ).re| ≤ _
  constructor
  · exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul (replay_unit_le hs.left) hb (norm_nonneg _) ha).trans_eq (by ring)))
  rw [← h.common g' hg',← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ ⟪S' unitVector,V g⟫_ℂ _).trans ?_)
  rw [← inner_sub_left,← inner_sub_right,norm_inner_symm]
  exact (add_le_add ((hs.pairing _ (h.support g hg)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul (replay_unit_le hs.right) he
      (norm_nonneg _) ha))).trans_eq (by ring)

end Critical.LinearFlow.Meter
