import PaperAlignment.CommonModeBound
import Critical.ContactClusterPhysical

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

def reconstructed (y : Contact Ξ β) (hσ : 0 < σ) (hu : σ ≤ 1) (w : Ξ) (p : Pair) :=
  ((y.S^3:ℝ):ℂ)*⟪leg y.a hσ hu y.positive p.1,
    (y.G w - y.a.shortGreen y.s) (leg y.a hσ hu y.positive p.2)⟫_ℂ

theorem reconstructed_meas (y : Contact Ξ β) (p : Pair) :
    Measurable (fun w => reconstructed y hσ hu w p) := by
  simp only [reconstructed,ContinuousLinearMap.sub_apply]
  exact measurable_const.mul ((innerSL ℂ _).measurable.comp
    ((continuous_id.sub continuous_const).measurable.comp
      (y.measurable.apply_continuousLinearMap _)))

theorem reconstructed_eq (y : Contact (Space Ω) β) (w : Space Ω) (p : Pair) :
    reconstructed y hσ hu w p = paperHeatEntry y hσ hu w p :=
  (legEntry_eq y _ w p).symm

def copy (y : Contact Ξ β) (f : Bool → Ξ) : Contact (Space Bool) β where
  s := y.s
  b := {
    ref := y.b.ref
    V := fun t => y.b.V (f (t.1 0))
    symm := fun t => y.b.symm (f (t.1 0))
    meas := fun g => ((y.duo f).b.meas g).comp ((measurable_pi_apply 0).comp measurable_fst)
  }
  a := y.a
  principal := y.principal
  pos := y.pos
  gap := fun t => y.gap (f (t.1 0))

def tip (b : Bool) : Space Bool := (fun _ => b,0)

theorem read_copy (y : Contact Ξ β) (f : Bool → Ξ) (b : Bool) (p : Pair) :
    paperHeatEntry (copy y f) hσ hu (tip b) p = reconstructed y hσ hu (f b) p := by
  have he : (copy y f).G (tip b) = y.G (f b) :=
    ((copy y f).inverse (tip b)).unique (y.inverse (f b))
  rw [← reconstructed_eq,reconstructed,he]
  rfl

theorem rows_local (hσ : 0 < σ) (hu' : σ ≤ 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β),
      y.a = matrixHeat G hG → y.S = w^2 → LocalRows (leg y.a hσ hu' y.positive) w C γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := leg_rows (Ω := Ω) (β := β) hσ hu'
  let κ := γ/2/(2*Real.pi+1)
  have hk : 0 < κ := by unfold κ; positivity
  have he : κ*(2*Real.pi+1) = γ/2 := div_mul_cancel₀ _ (by positivity)
  have hl : 2*Real.pi*κ ≤ γ/2 := by linarith only [hk,he]
  have hr : 2*κ/3 ≤ γ/2 := by linarith only [hk,he,mul_pos Real.pi_pos hk]
  refine ⟨C*Real.exp κ,2*κ/3,by positivity,by positivity,?_⟩
  intro w hw hu hp G hG y ha ht
  apply localRows_of_weight hw hu hk
  intro x
  exact (h hw hu hp hk hl hr hG y ha ht x x).1.trans_eq (by ring)
end Comparison
end Critical.Shield.Reset
