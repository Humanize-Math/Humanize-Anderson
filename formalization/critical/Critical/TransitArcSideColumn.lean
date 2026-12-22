import Critical.TransitArcSidePair

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcSideColumnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcSideColumnSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

theorem side_column (b : ReplayPair d d' G G' a L w t δ B X u)
    (g : ReplayPair e e' G G' a L w t δ B X u)
    (v : ReplayRate δ B C κ) (hc : C ≤ X) (hr : 0 ≤ R)
    (hd : LocalMatch (d.V z) (e.V z') (p.center i) (R/2))
    (he : LocalMatch (d'.V z) (e'.V z') (p.center i) (R/2)) :
    |replayColumn p i d d' a L t u z| ≤ X^25 ∧
    |replayColumn p i d d' a L t u z - replayColumn p i e e' a L t u z'| ≤
      X^25*replayTail κ R w := by
  let m := sideSample d e z z'
  let m' := sideSample d' e' z z'
  have h₀ : LocalMatch (m.V false) (m.V true) (p.center i) (R/2) := hd
  have h₁ : LocalMatch (m'.V false) (m'.V true) (p.center i) (R/2) := he
  have hh := ((side_pair b g z z').localized v hc hr h₀ h₁).2.2
  have hx := hh.cell_bounds b.width replayTail_pos.le
  have hs : replayQuotient m m' a L t u true = replayQuotient e e' a L t u z' := by
    unfold m m' replayQuotient reaction
    rw [side_true (b.kinetic.trans g.kinetic.symm),side_true (b.kinetic'.trans g.kinetic'.symm)]
  change |replayColumn p i m m' a L t u false| ≤ X^25 ∧
    |replayColumn p i m m' a L t u false-replayColumn p i m m' a L t u true| ≤ _ at hx
  unfold replayColumn at hx
  rw [hs] at hx
  exact hx

theorem side_factor (b : ReplayPair d d' G G' a L w t δ B X u) (ht : w^2 = t)
    (hi : 1/t ≤ X) :
    (refSum t a 0)^2/w^2 * X^25 ≤ X^79/2 := by
  have hx := b.pos
  have hw := b.width
  subst t
  have he : 4/w^6 ≤ 4*X^3 := by
    refine le_trans (b := 4*(1/(w^2))^3) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 3) (by norm_num))
    ring
  refine (mul_le_mul_of_nonneg_right ((short_factor hw b.unit b.safe.small).trans he)
    (pow_nonneg hx.le 25)).trans ?_
  have h₀ := pow_le_pow_right₀ b.one (by decide : 29 ≤ (79:ℕ))
  linarith only [h₀,mul_le_mul_of_nonneg_right b.large (show 0 ≤ X^28 by positivity),
    show 0 ≤ X^28 by positivity]

end Critical.LinearFlow.Meter
