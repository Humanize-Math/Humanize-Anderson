import PaperAlignment.ShapeJumpFork
import PaperAlignment.ShapeMovedDepth
import Critical.AnnulusFrozenCubeRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpCubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpCubeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpCubeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


attribute [local instance] Room.dual
local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "s₀" => (F₀.pinned rₛ)

def shapeRow (hj : j ≤ endIndex) (X : TangentV) :=
  fedRow ((s₀).scheduled d.fit d.small hj) (h₀) (fedValue d hj X (level (s₀) N θ j)) (r₀) X

def shapeSample (hj : j ≤ endIndex) (X : TangentV) (x : PT) (z : ℕ → Ω) :=
  Reading.report (d.site hj).positive (d.shapeRow hj X z) x

theorem shapeLaw (hj : j ≤ endIndex) :
    (d₀).law j = d.pointLaw j := by
  change d.pointLaw (min j (endIndex)) = _
  rw [min_eq_left hj]

theorem shapeReport (hj : j ≤ endIndex) (X : TangentV) (x : PT) :
    (d₀).sample j X x = d.shapeSample hj X x := by
  funext z
  change Reading.report (shapeCell d.room d.fit d.small j).positive
    (Shot.sandwich (shapeCell d.room d.fit d.small j) z (directionAt (r₀) w.2.1.2.1 X).2.1
      (shiftedMotion d.room N θ (upperValue d) j X z)) x = _
  rw [shape_site d hj,shiftedMotion,min_eq_left hj,upperValue_eq d hj X]
  rfl

theorem shapeRow_mem (hj : j ≤ endIndex) (X : TangentV) :
    AEStronglyMeasurable (d.shapeRow hj X) (d.pointLaw j) := by
  let p := (s₀).scheduled d.fit d.small hj
  exact (fedRow_mem p (h₀) d.room (fedValue d hj X (level (s₀) N θ j))
    (responseValue_mem d hj X (motionRows d X j) p.bound) (r₀) X).1

theorem shapeEntry (hj : j ≤ endIndex) (X : TangentV) (x : PT) :
    Even.Bound (d.pointLaw j) 128 (d.shapeSample hj X x) ((charge₀).D j X) := by
  rw [←d.shapeLaw hj,←d.shapeReport hj X x]
  refine ⟨ENNReal.toReal_nonneg,physical_sample_meas d hj X x,?_⟩
  change eLpNorm _ ((128:ℕ):ℝ≥0∞) _ ≤ ENNReal.ofReal ((d₀).depth j X).toReal
  rw [ENNReal.ofReal_toReal (old_depth d hj X)]
  norm_num only [Nat.cast_ofNat]
  exact le_iSup (fun t => eLpNorm ((d₀).sample j X t) 128 ((d₀).law j)) x

theorem shapeRowCap (hj : j ≤ endIndex) (X : TangentV) {D E : ℝ}
    (ht : Even.Capped ν₀ 128 (inputJet (h₀) (r₀) X (level (F₀.pinned rₛ) N θ j)) D)
    (hu : Even.Capped ν₀ 128 (fedValue d hj X (level (F₀.pinned rₛ) N θ j)) E) :
    Even.Capped ν₀ 128 (d.shapeRow hj X)
      ((4/β^2 / (d.site hj).S)*(kineticCost (s₀)*‖forward (r₀) w.2.1.2.1 X‖+(D+E))) := by
  let v := forward (r₀) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := (F₀.pinned rₛ).scheduled d.fit d.small hj
  have hs : (d.site hj).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [(F₀.pinned rₛ).pos]))
  have hp := (d.site hj).positive
  refine (ht.add hu (by decide)).affine (by decide)
    (mul_nonneg (kineticCost_nn (F₀.pinned rₛ)) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  refine (Reading.sandwich_budget (d.site hj) z hs
    ((h₀).bounded p.bound (restore W z)) v.2.1 (inputJet (h₀) (r₀) X (level (F₀.pinned rₛ) N θ j) z + fedValue d hj X (level (F₀.pinned rₛ) N θ j) z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn (F₀.pinned rₛ))) le_rfl) (by positivity)

theorem shapeCenter (hj : j ≤ endIndex) (X : TangentV) (x : PT) {D : ℝ}
    (ht : Even.Capped ν₀ 128 (d.shapeRow hj X) D) :
    let a := d.site hj
    let T := d.shapeRow hj X
    Even.Bound (d.pointLaw j) 128
      (fun z => Reading.report a.positive ((∫ b, T b ∂ν₀) - T z) x)
      (2 * (charge₀).D j X + Real.sqrt ((ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D)) := by
  intro a T
  let p := (F₀.pinned rₛ).scheduled d.fit d.small hj
  let g (U : Op) := Reading.report a.positive U x
  have he := d.shapeEntry hj X x
  have hu : a.S ≤ 1 := under ((d.radius_upper hj).trans (by linarith only [(F₀.pinned rₛ).pos]))
  have hc := Reading.report_bound.choose_spec.1
  have ha := a.positive
  have hh : Even.Capped ν₀ 128 (d.shapeSample hj X x) (Reading.report_bound.choose*a.S*D) :=
    ht.weighted (by positivity) (.of_forall fun z =>
      Reading.report_bound.choose_spec.2 ha hu (T z) x)
  have hm := hh.safe_mean ((h₀).safe_meas p.bound) he
  have hn : ‖g (∫ b, T b ∂ν₀)‖ ≤ (charge₀).D j X +
      Real.sqrt ((ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ j))ᶜ) * (Reading.report_bound.choose*a.S*D) := by
    by_cases hi : Integrable T ν₀
    · change ‖p.cubeEntry (h₀) (∫ b, T b ∂ν₀) x‖ ≤ _
      rw [p.cubeEntry_mean (h₀) _ hi]
      exact hm
    rw [integral_undef hi]
    simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
      inner_zero_right,mul_zero,norm_zero]
    exact (norm_nonneg _).trans hm
  have hz := (Even.Bound.constant (μ:=ν₀) (p:=128) hn).mono_measure
    (Measure.restrict_le_self (s:=(h₀).safe (level (F₀.pinned rₛ) N θ j)))
  convert hz.sub he (by decide) using 1
  case h.e'_8 => ring
  funext z
  change g (_ - T z) = g _ - g (T z)
  simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

attribute [local fun_prop] continuous_physicalHeatVector

theorem shapeCube (hj : j ≤ endIndex) (X : TangentV) {D : ℝ}
    (ht : Even.Capped ν₀ 128 (d.shapeRow hj X) D) (u : UnitTorus) :
    let a := d.site hj
    let T := d.shapeRow hj X
    let p := (F₀.pinned rₛ).scheduled d.fit d.small hj
    Even.Bound (d.pointLaw j) 128
      (fun z => p.cubeIntegral (h₀) (rad j) (M*Real.log N) ((∫ b, T b ∂ν₀) - T z) u)
      ((2*(|M*Real.log N|+1))^4*(2 * (charge₀).D j X + Real.sqrt ((ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D))) := by
  intro a T p
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  let c := Shot.cube (rad j) (M*Real.log N) u
  let ℓ := M*Real.log N
  let V := ∫ b, T b ∂ν₀
  let f (z : Op × (PT)) := (p.cubeEntry (h₀) (V - z.1) z.2).re
  let F (z : (ℕ → Ω) × (PT)) := f (T z.1,z.2)
  have hf : Continuous f := by
    unfold f Shot.cubeEntry physicalHeatSmoothedKernel
    fun_prop
  have hm (ν : Measure (PT)) (hν : IsProbabilityMeasure ν) :
      AEStronglyMeasurable F ((d.pointLaw j).prod ν) := by
    have hh := (d.shapeRow_mem hj X).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=ν))
    have he := (hf.comp_aestronglyMeasurable
      (hh.prodMk measurable_snd.aestronglyMeasurable))
    exact he
  letI : IsFiniteMeasure (d.pointLaw j) := by unfold pointLaw; infer_instance
  have hi := d.shapeCenter hj X (u,u) ht
  have hz := Even.Bound.set_average (ρ:=volume) (by decide : 128 ≠ (0:ℕ)) hi.pos hm
    (fun t => (d.shapeCenter hj X t ht).major (d.shapeCenter hj X t ht).measured.re
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _))) c
  have hp := d.fit.pos hj
  have hv := hz.scale ((rad j ^ 8)⁻¹)
  have he : ‖(rad j ^ 8)⁻¹‖ * (volume.real c *
      (2*(charge₀).D j X + Real.sqrt ((ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D))) ≤
      (2*(|M*Real.log N|+1))^4*(2*(charge₀).D j X +
        Real.sqrt ((ν₀).real ((h₀).safe (level (F₀.pinned rₛ) N θ j))ᶜ) *
        (Reading.report_bound.choose * a.S * D)) := by
    rw [Real.norm_of_nonneg (by positivity),←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hi.pos
    rw [inv_mul_le_iff₀ (by positivity)]
    exact Shot.cube_volume hp ℓ u
  simpa only [F,f,V,c,Shot.cubeIntegral,smul_eq_mul] using hv.mono he


end Board
end Gauge
end Critical.Shield.Method.Vary
end
