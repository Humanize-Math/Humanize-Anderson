import Critical.AnnulusLinear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularDirectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter

open Lens

def sampleLinear : Sensor (c₀).fixedG (p.sample w)
    (fun _ => ((refValue y)^2)⁻¹ • Annular.entry (torusOperatorMode 1 (0:Grid 4))) := by
  refine (Lens.Annular.reference (c₀) h.near q.short).linear
    (torusOperatorMode 1 (0:Grid 4)) (refValue y) ((refValue y)^2)⁻¹
    ((torusOperatorMode_orthonormal 1).norm_eq_one _) ?_
  · intro z
    rw [p.value h,div_eq_inv_mul]
    rfl

def modeForm (w : Input) (y : ℝ) (k : Grid 4) :=
  (refSum (radiusTime y) (kinetic w.2.1) k)^2 • Annular.entry (torusOperatorMode 1 k)

def modeLinear (k : Grid 4) :
    Sensor (c₀).G (p.observedMode k w) (fun _ => modeForm w y k) := by
  refine (model (c₀)).linear (torusOperatorMode 1 k) (refSum t₀ (kinetic w.2.1) k)⁻¹ ((refSum t₀ (kinetic w.2.1) k)^2)
    ((torusOperatorMode_orthonormal 1).norm_eq_one _) ?_
  · intro z
    rw [p.mode_read h]
    change (refSum t₀ (kinetic w.2.1) k)^2 * obs k (reaction (c₀).b t₀ (kinetic w.2.1) z) - refSum t₀ (kinetic w.2.1) k = _
    rw [p.reaction_eq h,mul_sub,pow_two,show refSum t₀ (kinetic w.2.1) k * refSum t₀ (kinetic w.2.1) k * (refSum t₀ (kinetic w.2.1) k)⁻¹ = refSum t₀ (kinetic w.2.1) k from
      mul_inv_cancel_right₀ (refSum_pos (Mass.pos y) (room_small h).le k).ne' _]
    rfl

variable {d : MotionData g U}

theorem sample_reduced (a : (d.inverse (c₀).fixedG).Annuli)
    (e : a.Evolves (c₀).fixedG M) (hK : |((refValue y)^2)⁻¹| * M ≤ a.K) : p.Annular w U := by
  apply annular_of_read d
  refine d.restore_read (c₀).fixedG (a.observe (p.sampleLinear h) e (fun _ =>
    Elliptic.scalar (torusOperatorMode 1 (0:Grid 4)) ((refValue y)^2)⁻¹
      ((torusOperatorMode_orthonormal 1).norm_eq_one _)) hK) ?_
  apply (Annular.reference (c₀) h.near q.short).map_direction (torusOperatorMode 1 (0:Grid 4))
  intro z
  rw [sampleFunctional,gradient,p.state_eq h]
  rfl

theorem mode_superpose (k : Grid 4) (z : ℕ → Ω) (T : Operator) :
    p.modeFunctional h k z T = modeForm w y k (MotionData.sandwich ((c₀).G z) T) :=
  (model (c₀)).map_direction (torusOperatorMode 1 k) ((refSum t₀ (kinetic w.2.1) k)^2)
    (D:=p.modeFunctional h k) (fun _ => rfl) z T

theorem mode_unit (p : g.Shot y) (h : g.Room w) {k : Grid 4} (hk : lowProbe k) :
    ‖modeForm w y k‖ ≤ (195/t₀)^2 := by
  refine (Elliptic.scalar (torusOperatorMode 1 k) ((refSum t₀ (kinetic w.2.1) k)^2)
    ((torusOperatorMode_orthonormal 1).norm_eq_one _)).trans ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (thermal_symbol h p.shot_unit hk) 2

theorem mode_reduced (a : (d.inverse (c₀).G).Annuli)
    (e : a.Evolves (c₀).G M) (hm : 0 ≤ M)
    (hK : meanPrice β/t₀*(195/t₀)^2*M ≤ a.K) : p.thermalMotion h U := by
  have hu : 1 ≤ meanPrice β/t₀ :=
    (le_div_iff₀ (Mass.pos y)).mpr (by rw [one_mul];exact p.shot_unit.trans (mean_price q.beta))
  refine ⟨d,fun k hk => d.restore_read (c₀).G (a.observe (p.modeLinear h k) e
    (fun _ => p.mode_unit h hk) ?_) (p.mode_superpose h k),?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hu) hm).trans hK
  · let c := (p.modeLinear h 0).centered (∫ z, p.observedMode 0 w z ∂ν₀)
    refine d.restore_read (c₀).G (a.observe c e (K:=meanPrice β/t₀*(195/t₀)^2) ?_ hK) ?_
    · intro z
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (zero_le_one.trans hu)
        (sq_nonneg _)) ?_
      intro T
      rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (p.center_range h p.shot_unit z)
        (((modeForm w y 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (p.mode_unit h (Or.inl rfl)) (norm_nonneg _)))
        (norm_nonneg _) (zero_le_one.trans hu)
    · intro z T
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,p.mode_superpose h]
      rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
