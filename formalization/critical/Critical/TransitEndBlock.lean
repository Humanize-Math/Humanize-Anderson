import Critical.TransitPointMoment
import Critical.PivotCenterBounds
import Critical.AnnulusTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndBlockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}


/-- No quantitative bound is needed to show that the block envelope has
a finite value. It suffices that the unsmoothed velocity has a finite
128th moment at this one cutoff. -/
theorem blockNorm_finite (ht : MemLp (p.blockRow h a X U) 128 ν) :
    p.blockNorm h a X U ≠ ⊤ := by
  let H := physicalHeatVector (L := 1) (warm_pos (a₀).positive)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous H from continuous_physicalHeatVector _).continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_univ _))
  let M := (a₀).S^3*C^2
  have hm : 0 ≤ M := mul_nonneg (pow_nonneg (a₀).positive.le _) (sq_nonneg _)
  have he := ht.norm.const_mul M
  refine ne_top_of_lt (lt_of_le_of_lt (iSup_le fun t => eLpNorm_mono fun z => ?_) he.2)
  rw [blockEntry,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (a₀).positive.le _),Real.norm_of_nonneg (mul_nonneg hm (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (pow_nonneg (a₀).positive.le _)).trans ?_
  have h₁ := (p.blockRow h a X U z).le_opNorm (H t.2)
  have h₂ := mul_le_mul (hC t.1 (mem_univ _)) (h₁.trans
    (mul_le_mul_of_nonneg_left (hC t.2 (mem_univ _)) (norm_nonneg _))) (norm_nonneg _) hc
  exact (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (a₀).positive.le 3)).trans_eq (by unfold M; ring)

end Gauge.Shot

open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)

namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
    {y a : ℝ} {p : s.Shot y} {h : s.Room w}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The trial noise motion and its regularity at a fixed cutoff. -/
structure EndBlock (p : s.Shot y) (h : s.Room w) (a : ℝ) where
  U : Tangent.Match.Velocity MatrixData → (ℕ → Ω) → UnitTorusOperator
  meas : ∀ X, AEStronglyMeasurable (U X) ((ν₀).restrict (h.safe (s.grid.firstFace y)))
  moment : ∀ X, MemLp (p.blockRow h a X (U X)) 128 ((ν₀).restrict (h.safe (s.grid.firstFace y)))

namespace EndBlock
variable (b : EndBlock p h a)

/-- The last iteration tests the actual response. All earlier entries of
the majorant, including the initial columns, are left unchanged. -/
def close (J : ℕ) (e : Bounds) : Bounds :=
  { e with D := fun j X =>
      if j = J then max (e.D j X) (p.blockNorm h a X (b.U X)).toReal else e.D j X }

theorem before {j J : ℕ} (hj : j < J) (e : Bounds) :
    (b.close J e).D j = e.D j := by
  ext X
  simp only [close,if_neg hj.ne]

theorem points (J : ℕ) (e : Bounds) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    {X : Tangent.Match.Velocity MatrixData} (hx : X.1 = 1) :
    p.Points h (direction (reverseVelocity a w.2.1.2.1 X)) (b.U X) ((b.close J e).D J X) := by
  refine p.points_block h hw hx (b.meas X) ?_ ?_ <;> simp only [close,if_pos rfl]
  · exact ENNReal.toReal_nonneg.trans (le_max_right _ _)
  · exact (ENNReal.ofReal_toReal (p.blockNorm_finite h (b.moment X))).ge.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end EndBlock
end Gauge
end Critical.Shield.Method.Vary
