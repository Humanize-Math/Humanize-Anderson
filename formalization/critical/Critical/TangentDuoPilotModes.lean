import Critical.TangentDuoPilotPrices
import Critical.OriginBeamNoise
import Critical.TransitArcMeanRow
import Critical.TransitArcOriginStart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPilotRecoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance duoPilotRecoverTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 

open scoped ComplexConjugate
open Room
namespace Shot

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

open Outer.Residual.ThirdLocal
variable (p h)

open Cubic.Warm (leg_pos)
local notation "Lift₀" => liftOp (c₀)

def pilotWeight (s : ℝ) (i j : I) := tollWeight s i*tollWeight s j

theorem pilot_one {s : ℝ} (hs : 0 < s) (i j : I) : 1 ≤ pilotWeight s i j :=
  one_le_mul_of_one_le_of_one_le (toll_one hs i) (toll_one hs j)

theorem pilot_cool {s : ℝ} (hs : 0 < s) (i j : I) :
    Cubic.Warm.leg s i * Cubic.Warm.leg s j * pilotWeight s i j ≤ 1024 := by
  have hc (k : I) : Cubic.Warm.leg s k * tollWeight s k ≤ 32 := by
    rw [Cubic.Warm.leg,tollWeight,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (s/32*frequency k)]
  rw [pilotWeight,mul_mul_mul_comm]
  exact (mul_le_mul (hc i) (hc j) (mul_nonneg (leg_pos _ _).le
    (zero_le_one.trans (toll_one hs j))) (by norm_num)).trans (by norm_num)

theorem pilot_recover (i j : I) (z : ℕ → Ω) :
    note (c₀).field i j z =
      (((c₀).S/shortAt (c₀) i:ℝ):ℂ) * carrierAccount (c₀).S (fun _ => 1) Lift₀ i j z := by
  let a := (c₀)
  have he : Lift₀ z (e j) = a.a.shortGreen a.s (a.field z (e j)) := by
    exact Slope.lift_action a z (e j)
  have hi := Complex.ofReal_ne_zero.mpr a.positive.ne'
  have hj := Complex.ofReal_ne_zero.mpr (short_pos a i).ne'
  change ⟪e i,a.field z (e j)⟫_ℂ = ((a.S/shortAt a i:ℝ):ℂ) *
    ((a.S:ℂ)⁻¹ * ⟪e i,Lift₀ z (e j)⟫_ℂ)
  rw [he,← a.a.sym_short,a.a.shortGreen_mode,inner_smul_left,Complex.conj_ofReal,Complex.ofReal_div]
  change _ = _ * ((a.S:ℂ)⁻¹ * ((shortAt a i:ℂ) * ⟪e i,a.field z (e j)⟫_ℂ))
  field_simp
  ring

theorem pilot_refund (hu : (c₀).S ≤ 1) (i : I) :
    (c₀).S/shortAt (c₀) i ≤ 2*tollWeight (c₀).S i := by
  let a := (c₀)
  have hp := a.a.pos i
  have ht := a.positive
  have hh : (shortAt a i)⁻¹ = a.a.ω i + correctionSymbol a.S (a.a.ω i) :=
    inv_eq_of_mul_eq_one_right (cutoffGreenSymbol_mul_regularized ht hp)
  change a.S/shortAt a i ≤ 2*(1+a.S*frequency i)
  rw [div_eq_mul_inv,hh]
  refine (mul_le_mul_of_nonneg_left (add_le_add (a.a.upper i)
    (correctionSymbol_le_inv_time ht hp)) ht.le).trans ?_
  rw [mul_add,mul_inv_cancel₀ ht.ne']
  linarith only [hu]

theorem pilot_square (i j : I) (z : ℕ → Ω) :
    responsePair (c₀) (unitJet (c₀)) i j z =
      (((c₀).S:ℂ)⁻¹*⟪e i,e j⟫_ℂ + carrierAccount (c₀).S (fun _ => 1) Lift₀ i j z) +
        conj (carrierAccount (c₀).S (fun _ => 1) Lift₀ j i z) + carrierAccount (c₀).S Lift₀ Lift₀ i j z := by
  rw [responsePair,unitJet,LinearMap.smul_apply,Submodule.subtype_apply,
    wave_formula,wave_formula,inner_smul_right,inner_add_left,inner_add_right,inner_add_right]
  simp only [carrierAccount,ContinuousLinearMap.one_apply,map_mul,map_inv₀,Complex.conj_ofReal,
    inner_conj_symm]
  ring

theorem pilot_clamped (i j : I) (z : ℕ → Ω) :
    Outer.Residual.variation (c₀) (clamp h z) z (e i) (e j) =
      carrierAccount (c₀).S (fun _ => 1) (lit h.data.i B (c₀).S φ W) i j z + carrierAccount (c₀).S Lift₀ (lit h.data.i B (c₀).S φ W) i j z +
        conj (carrierAccount (c₀).S Lift₀ (lit h.data.i B (c₀).S φ W) j i z) + carrierAccount (c₀).S Lift₀ (fun z => (lit h.data.i B (c₀).S φ W) z * Lift₀ z) i j z := by
  have he : (lit h.data.i B (c₀).S φ W) z = ((c₀).S:ℂ) • clamp h z := rfl
  have hu : ((c₀).S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (c₀).positive.ne'
  rw [Outer.Residual.variation,← shifted_state,← shifted_state,wave_formula,wave_formula,map_add,
    inner_add_left,inner_add_right,inner_add_right]
  simp only [carrierAccount,ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,
    he,ContinuousLinearMap.smul_apply,inner_smul_right,inv_mul_cancel_left₀ hu,inner_conj_symm,
    clamp_symm]
  ring

structure PilotBills (C : ℝ) : Prop where
  positive : 0 ≤ C
  high : (c₀).S ≤ 1
  lift : ∀ i j, PilotPrice ν₁ (carrierAccount (c₀).S (fun _ => 1) Lift₀ i j) C
  lamp : ∀ i j, PilotPrice ν₁ (carrierAccount (c₀).S (fun _ => 1) (lit h.data.i B (c₀).S φ W) i j) C
  square : ∀ i j, PilotPrice ν₁ (carrierAccount (c₀).S Lift₀ Lift₀ i j) C
  cross : ∀ i j, PilotPrice ν₁ (carrierAccount (c₀).S Lift₀ (lit h.data.i B (c₀).S φ W) i j) C
  cubic : ∀ i j, PilotPrice ν₁ (carrierAccount (c₀).S Lift₀ (fun z => (lit h.data.i B (c₀).S φ W) z * Lift₀ z) i j) C
  slope : ∀ i j l k, PilotPrice ν₁ (carrierAccount (c₀).S (Slope.vector (c₀) l _ h.cube)
    (Slope.vector (c₀) k _ h.cube) i j) C

variable {p h} {C : ℝ}

theorem PilotBills.plain (b : p.PilotBills h C) (i j : I) :
    PilotPrice ν₁ (note (c₀).field i j) (2*pilotWeight (c₀).S i j*C) := by
  refine ((b.lift i j).scale_le (((c₀).S/shortAt (c₀) i:ℝ):ℂ) ?_).same
    (.of_forall fun z => (p.pilot_recover h i j z).symm)
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (c₀).positive.le (short_pos _ _).le)]
  exact (p.pilot_refund h b.high i).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (zero_le_one.trans (toll_one (c₀).positive i))
      (toll_one (c₀).positive j)) zero_le_two)

theorem PilotBills.mass (b : p.PilotBills h C) (i j : I) :
    PilotPrice ν₁ (responsePair (c₀) (unitJet (c₀)) i j) (3*C) := by
  refine (((((PilotPrice.const ν₁ (((c₀).S:ℂ)⁻¹*⟪e i,e j⟫_ℂ)).add (b.lift i j)).add
    (b.lift j i).conjugate).add (b.square i j)).relax (by linarith)).same
      (.of_forall fun z => (p.pilot_square h i j z).symm)

theorem PilotBills.noise (b : p.PilotBills h C) (i j : I) :
    PilotPrice ν₁ (fun z => Outer.Residual.variation (c₀) (clamp h z) z (e i) (e j)) (4*C) := by
  refine (((((b.lamp i j).add (b.cross i j)).add (b.cross j i).conjugate).add
    (b.cubic i j)).relax (by linarith)).same
      (.of_forall fun z => (p.pilot_clamped h i j z).symm)

end Shot
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPilotFormsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance duoPilotFormsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 

open scoped ComplexConjugate
open Room
namespace Shot

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

open Outer.Residual.ThirdLocal
variable (p h)

local notation "Lift₀" => liftOp (c₀)
variable {p h} {C : ℝ}

private theorem pilot_four {X : Fin 4 → Ω → ℂ} (h : ∀ i, PilotPrice P (X i) C) :
    PilotPrice P (fun z => ∑ i, X i z) (4*C) := by
  have hh (t : Finset (Fin 4)) : PilotPrice P (fun z => ∑ i ∈ t, X i z) (t.card*C) := by
    induction t using Finset.induction_on with
    | empty => simpa using PilotPrice.const P 0
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm ((t.card:ℝ)*C)]
      exact (h i).add ih
  simpa using hh Finset.univ

theorem PilotBills.energy (b : p.PilotBills h C) (v : State) (hv : ‖kinetic v‖ ≤ 1) (i j : I) :
    PilotPrice ν₁ (fun z => ⟪(correctionAt (c₀) z i:H),kineticJet v (correctionAt (c₀) z j)⟫_ℂ)
      (4*(4*C)) := by
  simp_rw [Projection.pilot_energy p h]
  refine pilot_four fun l => pilot_four fun k => ?_
  refine ((b.slope i j l k).scale _).relax (mul_le_of_le_one_left b.positive ?_)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Trajectory.Body.cube v hv l k

theorem PilotBills.matrix (b : p.PilotBills h C) (v : State) (hv : ‖kinetic v‖ ≤ 1)
    (i j : I) :
    PilotPrice ν₁ (responsePair (c₀) (kineticJet v) i j) (1040*pilotWeight (c₀).S i j*C) := by
  let a := (c₀)
  obtain ⟨M,u,hm,hM⟩ := kinetic_form h.cube (show a.a = _ from rfl)
    (Real.sqrt_pos.mpr a.positive) (Real.sq_sqrt a.positive.le).symm v hv
  have he := hm.small hM.bound i j
  have hc := b.positive
  have ht := ((b.plain i j).scale_le (affinePair a u i j : ℂ)
    ((Complex.norm_real _).le.trans ((Real.norm_eq_abs _).le.trans he))).add
      (PilotPrice.const ν₁ (plainPair u i j))
  refine ((ht.add (b.energy v hv i j)).relax ?_).same ?_
  · have hh := le_mul_of_one_le_left hc (pilot_one a.positive i j)
    change 2*256*(2*pilotWeight a.S i j*C)+0+4*(4*C) ≤ 1040*pilotWeight a.S i j*C
    linarith only [hh]
  refine .of_forall fun z => ?_
  have hs : note (angle a M) i j z =
      ⟪(correctionAt a z i:H),kineticJet v (correctionAt a z j)⟫_ℂ := by
    rw [hm.correct,correction_eq]
    exact angle_apply _ _ _ _
  rw [hm.rewrite]
  simp only [amplified,Pi.add_apply,Pi.smul_apply,Complex.real_smul,hs]
  ring

/-- A single safety-set error bound covers the three independent columns. -/
theorem PilotBills.trim {F : (ℕ → Ω) → ℂ} (b : p.PilotBills h C)
    (hg : Guard (c₀) A) (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-100*A))
    (i j : I) (hf : PilotPrice ν₁ F (1040*pilotWeight (c₀).S i j*C))
    (hu : ∀ z, ‖F z‖ ≤ Real.exp (8*A)*tollWeight (c₀).S j) (hm : Real.exp (-A) ≤ C) :
    PilotPrice ν₁ ((E₀).indicator F) (1042*pilotWeight (c₀).S i j*C) := by
  let T := tollWeight (c₀).S j
  have ht : 0 ≤ T := zero_le_one.trans (toll_one (c₀).positive j)
  have he : (ν₀).real (E₀)ᶜ*(Real.exp (8*A)*T)^2 ≤ (Real.exp (-A)*T)^2 := by
    rw [mul_pow,mul_pow,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_)
      (sq_nonneg _)
    rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hg.large])
  have ht' : T ≤ pilotWeight (c₀).S i j :=
    le_mul_of_one_le_left ht (toll_one (c₀).positive i)
  have hu' := mul_le_mul hm ht' ht b.positive
  exact (hf.outside (h.safe_meas p.bound) hu (by positivity : 0 ≤ Real.exp (-A)*T) he).relax
    (by linarith only [hu'])

theorem PilotBills.clean_lamp (b : p.PilotBills h C) (hg : Guard (c₀) A)
    (he : B/h.data.i.ε^2 ≤ Real.exp (4*A))
    (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-100*A))
    (hm : Real.exp (-A) ≤ C) (i j : I) :
    PilotPrice ν₁ ((E₀).indicator (p.directPair h (noiseMove w) i j))
      (1042*pilotWeight (c₀).S i j*C) := by
  have ht := le_mul_of_one_le_left b.positive (pilot_one (c₀).positive i j)
  refine (b.trim hg hs i j ((b.noise i j).relax (by linarith only [ht,b.positive]))
    ?_ hm).same ?_
  · intro z
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hg.state z i)
      (((clamp h z).le_of_opNorm_le ((clamp_size h z).trans he) _).trans
        (mul_le_mul_of_nonneg_left (hg.state z j) (Real.exp_pos _).le)) (norm_nonneg _)
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hg.large] :
      A+(4*A+A) ≤ 8*A)).trans (le_mul_of_one_le_right (Real.exp_pos _).le
        (toll_one (c₀).positive j))
  refine .of_forall fun z => ?_
  by_cases hz : z ∈ E₀
  · rw [indicator_of_mem hz,indicator_of_mem hz,p.direct_noise h,← p.fresh_mode h,
      (clamp_dry h (h.safe_good hz).1).2]
  simp [hz]

end Shot
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPilotColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance duoPilotColumnsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 

open scoped ComplexConjugate
open Room
namespace Shot

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

open Outer.Residual.ThirdLocal
variable (p h)

structure PilotRows (t N C : ℝ) : Prop where
  bill : p.PilotBills h C
  guard : Guard (c₀) A
  time : (c₀).S = t^2
  positive : 0 < t
  strength : 0 < w.2.1.2.1
  cap : B/h.data.i.ε^2 ≤ Real.exp (4*A)
  safe : (ν₀).real (E₀)ᶜ ≤ Real.exp (-100*A)
  enough : Real.exp (-A) ≤ C
  residual : root N^(-200:ℤ) ≤ C
  scalar : pilotChange h k₀ p.bound _ p.arc (scalarMove t) N
  noise : pilotChange h k₀ p.bound _ p.arc (noiseMove w) N
  matrix : ∀ u : MatrixData, ‖u‖ ≤ 1 → pilotChange h k₀ p.bound _ p.arc (kineticMove u) N

variable {p h}

theorem PilotRows.split (b : p.PilotRows h t N C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (X : Bloc) (hv : forward t w.2.1.2.1 X = v)
    (i j : I) (h₁ : pilotChange h k₀ p.bound _ p.arc v N)
    (h₂ : PilotPrice ν₁ ((E₀).indicator (p.directPair h v i j)) (1042*pilotWeight (c₀).S i j*C)) :
    PilotPrice ν₁ ((p.channels h t).change i j X) (1043*pilotWeight (c₀).S i j*C) := by
  have h₃ : PilotPrice ν₁ ((E₀).indicator (p.pastPair h v i j)) (root N^(-200:ℤ)) :=
    h₁ i j
  have hp := mul_le_mul_of_nonneg_right (pilot_one (c₀).positive i j) b.bill.positive
  exact ((h₂.sub h₃).relax (by linarith only [hp,b.residual])).same
    (p.split_channel h t hw X hv i j).symm

theorem PilotRows.unit (b : p.PilotRows h t N C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (i j : I) :
    PilotPrice ν₁ ((p.channels h t).change i j (0,1,0,0)) (1043*pilotWeight (c₀).S i j*C) := by
  refine b.split hw _ (scalar_forward t w.2.1.2.1) i j b.scalar ?_
  rw [p.direct_mass h b.time,Pi.neg_apply,Pi.neg_apply]
  have hp := mul_le_mul_of_nonneg_right (pilot_one (c₀).positive i j) b.bill.positive
  refine b.bill.trim b.guard b.safe i j ((b.bill.mass i j).neg.relax ?_) ?_ b.enough
  · linarith only [hp,b.bill.positive]
  intro z
  rw [Pi.neg_apply,norm_neg]
  exact b.guard.form (scalar_form h.cube rfl b.positive) (by norm_num) z i j

theorem PilotRows.dot (b : p.PilotRows h t N C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (u : MatrixData) (hu : ‖u‖ ≤ 1) (i j : I) :
    PilotPrice ν₁ ((p.channels h t).change i j (0,0,0,u)) (1043*pilotWeight (c₀).S i j*C) := by
  refine b.split hw _ (matrix_forward t w.2.1.2.1 u) i j (b.matrix u hu) ?_
  rw [p.direct_matrix h,Pi.neg_apply,Pi.neg_apply]
  refine b.bill.trim b.guard b.safe i j (b.bill.matrix (0,0,u) hu i j).neg ?_ b.enough
  intro z
  rw [Pi.neg_apply,norm_neg]
  exact b.guard.form (kinetic_form h.cube rfl b.positive b.time (0,0,u) hu) le_rfl z i j

theorem PilotRows.lamp (b : p.PilotRows h t N C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (i j : I) :
    PilotPrice ν₁ ((p.channels h t).change i j (0,0,2*w.2.1.2.1^2,0)) (1043*pilotWeight (c₀).S i j*C) := by
  exact b.split hw _ (noise_forward t b.strength) i j b.noise
    (b.bill.clean_lamp b.guard b.cap b.safe b.enough i j)

theorem PilotRows.column (b : p.PilotRows h t N C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ d l J : ℝ} (hs : 0 < σ)
    (hd : |t^2*d| ≤ J*σ) (hl : |l/w.2.1.2.1| ≤ 1600*σ) {u : MatrixData} (hu : ‖u‖ ≤ 1) (i j : I) :
    PilotPrice ν₁ ((p.channels h t).change i j (readingVelocity t w.2.1.2.1 (d,l,σ • u)))
      ((J+1601)*σ*(1043*pilotWeight (c₀).S i j*C)) := by
  have hg := b.strength
  have he : readingVelocity t w.2.1.2.1 (d,l,σ • u) =
      (t^2*d) • (0,1,0,0) + (l/w.2.1.2.1) • (0,0,2*w.2.1.2.1^2,0) + σ • ((0,0,0,u) : Bloc) := by
    apply Prod.ext; · simp [readingVelocity]
    apply Prod.ext; · simp [readingVelocity]
    apply Prod.ext <;> simp [readingVelocity]
    field_simp
    ring
  have hu₀ := (b.unit hw i j).scale_le ((t^2*d:ℝ):ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hd : ‖((t^2*d:ℝ):ℂ)‖ ≤ J*σ)
  have hl₀ := (b.lamp hw i j).scale_le ((l/w.2.1.2.1:ℝ):ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hl : ‖((l/w.2.1.2.1:ℝ):ℂ)‖ ≤ 1600*σ)
  have hk₀ := (b.dot hw u hu i j).scale_le σ
    (by rw [Complex.norm_real,Real.norm_of_nonneg hs.le] : ‖(σ:ℂ)‖ ≤ σ)
  rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  refine (((hu₀.add hl₀).add hk₀).relax (by linarith)).same ?_
  refine .of_forall fun z => ?_
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul]

end Shot
end Gauge
end Critical.Shield.Method.Vary

end

