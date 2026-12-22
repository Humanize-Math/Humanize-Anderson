import Critical.TransitEndPrism
import Critical.TransitPointArc

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndFaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a b : Contact Y δ) (z : Y)
variable {τ M E F C : ℝ} {hτ : 0 < τ}

/-- Transport a test with an exact heat preimage across a partial insertion.
Only the applied increment must admit a preimage up to a small tail. -/
theorem move_prefilter (ha : τ ≤ a.S/16) (hb : τ ≤ b.S/16)
    {f : UnitTorusL2} (hf : Prefilter hτ C 0 f)
    (hu : Prefilter hτ M E ((a.b.V z - b.b.V z) (a.G z f))) :
    Prefilter hτ (C+(M+(2/a.S+2/b.S)*columnSize a C)) E (returned a b z f) ∧
      ‖a.G z f‖ ≤ columnSize a C := by
  have hc : ‖f‖ ≤ C := by
    obtain ⟨g,hg,hg'⟩ := hf
    rw [sub_eq_zero.mp (norm_le_zero_iff.mp hg')]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))).trans hg
  have hg : ‖a.G z f‖ ≤ columnSize a C :=
    ((a.G z).le_opNorm _).trans (mul_le_mul (show ‖a.G z‖ ≤ a.S/δ from
      (a.solve z).choose_spec.2) hc (norm_nonneg _) (div_nonneg a.positive.le a.pos.le))
  refine ⟨?_,hg⟩
  rw [returned,increment,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply (a.a.L _)]
  exact (hf.sub (hu.add ((corr_prefilter a hτ ha hg).sub
    (corr_prefilter b hτ hb hg)))).mono (by exact le_of_eq (by ring))
      (by exact le_of_eq (by ring))

theorem input_restart (he : a.b.ref.D = b.b.ref.D)
    {f : UnitTorusL2} (hp : Prefilter hτ M E (returned a b z f)) (hf : ‖a.G z f‖ ≤ F)
    (v : State) (V U : UnitTorusOperator) :
    let T := sandwich b z v U
    a.base^2 * |(⟪sandwich a z v V f,f⟫_ℂ).re| ≤
      b.base^2 * (Real.sqrt (Shot.energy hτ T) * M^2 + ‖T‖ * (E*(2*M+E))) + ‖V-U‖ * F^2 := by
  intro T
  have hr := congrArg norm (restart a b z he v V U f f)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),norm_inner_symm] at hr
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans
    (hr.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hp.bound hp T) (sq_nonneg _)
  · refine (norm_inner_le_norm _ _).trans ?_
    have h := ((V-U).le_opNorm _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
    exact (mul_le_mul hf h (norm_nonneg _) ((norm_nonneg _).trans hf)).trans_eq (by ring)

end Shot
namespace Room
open Shot

variable {i : ℕ} (h : s.Room w) (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V U : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "τ₀" => s.grid.t (j+1)

theorem insert_restart {τ M E C : ℝ} {hτ : 0 < τ} (hc : τ ≤ τ₀/16)
    (hd : τ ≤ s.grid.t (i+1)/16)
    {f : UnitTorusL2} (hf : Prefilter hτ C 0 f)
    (hu : Prefilter hτ M E ((s.potentialAt j w z-s.potentialAt i w z) ((c₀).G z f))) :
    let T := sandwich (d₀) z v.2.1 U
    let F := columnSize (c₀) C
    let L := C+(M+(2/(c₀).S+2/(d₀).S)*F)
    |h.insertedRate hj z v V f| ≤
      ((d₀).base^2 * (Real.sqrt (Shot.energy hτ T) * L^2 + ‖T‖ * (E*(2*L+E))) +
        ‖V-U‖ * F^2)/τ₀ := by
  intro T F L
  have he : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage j).trans (h.kinetic_stage i).symm
  rw [h.potential,h.potential] at hu
  rw [← h.face_time hj] at hc
  rw [← h.face_time hi] at hd
  obtain ⟨hp,hq⟩ := move_prefilter (c₀) (d₀) z hc hd hf hu
  rw [insertedRate,abs_div,abs_of_pos (s.grid.pos _),abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right (input_restart (c₀) (d₀) z he hp hq v.2.1 V U)
    (s.grid.pos _).le

end Room

end Gauge
end Critical.Shield.Method.Vary
