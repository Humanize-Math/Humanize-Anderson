import Critical.TransitArcShortResponse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShortTestInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcShortTestSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

def LocalAction (V : Op) (y : UnitTorus) (w H : ℝ) : Prop :=
  ∀ f, Inside f y w → Inside (V f) y (2*w) ∧ ‖V f‖ ≤ H/w^2*‖f‖

theorem short_test (hw : 0 < w) (hh : 0 ≤ H)
    (hs : LocalUnit S (p.center i) w H) (ht : LocalUnit T (p.center i) w H)
    (hv : LocalAction V (p.center i) w H) :
    |replayCut p i V S T| ≤ w^6*H^3 := by
  let f := slice p i (T unitVector)
  have he := hv f (slice_inside p i _)
  have hf := he.2.trans (mul_le_mul_of_nonneg_left (ht.slice_bound hw hh) (by positivity))
  change |(⟪S unitVector,V f⟫_ℂ).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_inner_symm]
  refine (hs _ he.1).trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem short_factor (hw : 0 < w) (hu : w ≤ 1) (ha : ‖a‖ ≤ 1/8) :
    (refSum (w^2) a 0)^2/w^2 ≤ 4/w^6 := by
  have ht := sq_pos_of_pos hw
  have h₀ : refSymbol a 0 = 1 := by
    simp [refSymbol,matrixSymbol,matrixForm,periodicFrequency]
  have hb : refSum (w^2) a 0 ≤ 2/(w^2) := by
    rw [refSum,refShift,h₀,div_eq_mul_inv]
    linarith only [correctionSymbol_le_inv_time ht zero_lt_one,
      one_le_inv₀ ht |>.mpr (pow_le_one₀ hw.le hu)]
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (refSum_pos ht ha _).le hb 2) ht.le).trans_eq ?_
  field_simp
  ring

theorem short_read (hw : 0 < w) (hu : w ≤ 1) (ha : ‖a‖ ≤ 1/8) (hh : 0 ≤ H)
    (hs : LocalUnit (replayQuotient d d' a L t u z) (p.center i) w H)
    (he : w^2 = t) :
    |replayRead p i d d' a L t u z| ≤ 64*H := by
  subst t
  rw [replayRead,replay_read,mul_div_right_comm,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (refSum (w^2) a 0)^2/w^2)]
  have hf := (hs _ (replay_inside hw p i unitVector)).trans
    (mul_le_mul_of_nonneg_left (slice_unit p i hw) (by positivity))
  refine (mul_le_mul (short_factor hw hu ha) ((Complex.abs_re_le_norm _).trans hf)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

end Critical.LinearFlow.Meter
