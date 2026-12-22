import Critical.TransitArcSigned
import Critical.TransitArcIsoRange
import Critical.AnnulusTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance visitReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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
open TwoLoop.Physical TwoLoop.Return LinearFlow
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (s.grid.firstFace y)
open Lens Lens.Annular LinearFlow.Meter

theorem visit_frequency {k : Grid 4} (hk : lowProbe k) : massiveFrequency 1 k ≤ 129 := by
  rcases hk with rfl | ⟨i,j,hk|hk⟩
  · have hh : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,periodicFrequency,squareSum]
    rw [hh]
    norm_num
  · rw [hk]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]
  · have hi (d : Grid 4) : massiveFrequency 1 (-d) = massiveFrequency 1 d := by
      simp only [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,
        Int.cast_neg,mul_neg,neg_mul,neg_sq]
    rw [hk,hi]
    change 1 + squareSum (periodicFrequency 1 (Difference.direction i j)) ≤ _
    linarith only [Difference.direction_bound i j]

variable {k : Grid 4}

theorem visit_symbol (ht : t₀ ≤ 1) (hk : lowProbe k) :
    |refSum t₀ 0 k| ≤ 195/t₀ := by
  have hx : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  have he := Mass.pos y
  have hv : t₀ * refSymbol 0 k ≤ 194 := by
    refine (mul_le_of_le_one_left (refSymbol_pos hx k).le ht).trans ?_
    have h₁ : refSymbol 0 k ≤ 3/2*massiveFrequency 1 k :=
      (cube (0,0,0) hx).upper k
    linarith only [h₁,visit_frequency hk]
  have hq : refShift t₀ 0 k ≤ 1/t₀ :=
    (correctionSymbol_le_inv_time he (refSymbol_pos hx k)).trans_eq (one_div _).symm
  rw [abs_of_pos (refSum_pos he hx k),refSum,le_div_iff₀ he]
  linarith only [hv,(le_div_iff₀ he).mp hq]

theorem visit_time (y : ℝ) : RealAxis.HeatSymbol.time (-y) = radiusTime y := by
  unfold RealAxis.HeatSymbol.time
  rw [neg_neg]
  rfl

def harmonicFunctional (k : Grid 4) (z : ℕ → Ω) : Operator →L[ℝ] ℝ :=
  (-(refSum t₀ 0 k)^2) • Annular.entry ((c₀).fixedG z (torusOperatorMode 1 k))

def harmonicMotion (U : (ℕ → Ω) → Operator) : Prop :=
  ∃ d : MotionData s U,
    (∀ k, lowProbe k → d.Read (p.harmonic k w) (p.harmonicFunctional h k)) ∧
    d.Read (fun z => p.harmonicFluctuation w z ^ 2 / 2)
      (fun z => p.harmonicFluctuation w z • p.harmonicFunctional h 0 z)

def harmonicForm (y : ℝ) (k : Grid 4) :=
  (refSum (radiusTime y) 0 k)^2 • Annular.entry (torusOperatorMode 1 k)

def harmonicLinear (k : Grid 4) :
    Sensor (c₀).fixedG (p.harmonic k w) (fun _ => harmonicForm y k) := by
  refine (Annular.reference (c₀) h.near q.short).linear (torusOperatorMode 1 k)
    (refSum t₀ 0 k)⁻¹ ((refSum t₀ 0 k)^2)
    ((torusOperatorMode_orthonormal 1).norm_eq_one _) ?_
  intro z
  have hx : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  rw [p.harmonic_eq k h,visit_time,mul_sub,pow_two,show refSum t₀ 0 k * refSum t₀ 0 k *
    (refSum t₀ 0 k)⁻¹ = refSum t₀ 0 k from mul_inv_cancel_right₀ (refSum_pos (Mass.pos y) hx k).ne' _,← pow_two]
  rfl

theorem harmonic_superpose (k : Grid 4) (z : ℕ → Ω) (T : Operator) :
    p.harmonicFunctional h k z T = harmonicForm y k (MotionData.sandwich ((c₀).fixedG z) T) :=
  (Annular.reference (c₀) h.near q.short).map_direction (torusOperatorMode 1 k) ((refSum t₀ 0 k)^2)
    (D:=p.harmonicFunctional h k) (fun _ => rfl) z T

theorem harmonic_unit (p : s.Shot y) {k : Grid 4} (hk : lowProbe k) :
    ‖harmonicForm y k‖ ≤ (195/t₀)^2 := by
  refine (Elliptic.scalar (torusOperatorMode 1 k) ((refSum t₀ 0 k)^2)
    ((torusOperatorMode_orthonormal 1).norm_eq_one _)).trans ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (visit_symbol p.shot_unit hk) 2

variable {d : MotionData s U}
theorem harmonic_reduced (a : (d.inverse (c₀).fixedG).Annuli)
    (e : a.Evolves (c₀).fixedG M) (hm : 0 ≤ M)
    (hK : meanPrice (β/2)/t₀*(195/t₀)^2*M ≤ a.K) : p.harmonicMotion h U := by
  have hu : 1 ≤ meanPrice (β/2)/t₀ :=
    (le_div_iff₀ (Mass.pos y)).mpr (by rw [one_mul];exact p.shot_unit.trans (mean_price (half_pos q.beta)))
  refine ⟨d,fun k hk => d.restore_read (c₀).fixedG (a.observe (p.harmonicLinear h k) e
    (fun _ => p.harmonic_unit hk) ?_) (p.harmonic_superpose h k),?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hu) hm).trans hK
  · let c := (p.harmonicLinear h 0).centered (∫ z, p.harmonic 0 w z ∂ν₀)
    refine d.restore_read (c₀).fixedG (a.observe c e (K:=meanPrice (β/2)/t₀*(195/t₀)^2) ?_ hK) ?_
    · intro z
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (zero_le_one.trans hu)
        (sq_nonneg _)) ?_
      intro T
      rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (p.iso_center_range h p.shot_unit z)
        (((harmonicForm y 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (p.harmonic_unit (Or.inl rfl)) (norm_nonneg _)))
        (norm_nonneg _) (zero_le_one.trans hu)
    · intro z T
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,p.harmonic_superpose h]
      rfl

theorem FixedTransport.harmonic {p : s.Shot y} {h : s.Room w}
    (ht : p.FixedTransport h U) (hA : transportStart (β/2) ≤ A)
    (hy : -A ≤ y) : p.harmonicMotion h U := by
  obtain ⟨d,a,hk,he⟩ := ht
  exact p.harmonic_reduced h a he (Real.exp_pos _).le ((mul_le_mul_of_nonneg_right
    (mode_price hA hy) (Real.exp_pos _).le).trans hk)

end Shot

end Gauge
end Critical.Shield.Method.Vary
