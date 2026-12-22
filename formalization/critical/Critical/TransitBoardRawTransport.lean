import Critical.TransitMidNatural
import Critical.TangentDuoTable
import Critical.TangentFlowSpaceAllFaces
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawTransportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 120000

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

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Room.RawMotion

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] (d : h.RawMotion j Γ I) {a : ℝ}

/-- Attenuate the coefficients of the skew rotation. All Gaussian copies
and all regions of observation stay unchanged. -/
def attenuate (ha : |a| ≤ 1) : h.RawMotion j Γ I where
  offset := d.offset
  measures := d.measures
  pairs := { d.pairs with
    weight := fun x y => a*d.pairs.weight x y
    coeff := by
      intro p hp
      rw [mul_div_assoc,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (d.pairs.coeff p hp) }

theorem attenuate_raw (ha : |a| ≤ 1) (t : Γ) (z : ℕ → Ω) :
    (d.attenuate ha).perturb.raw t z = a • d.perturb.raw t z := by
  rw [Motion.raw,Motion.raw,Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [Motion.term,Motion.term,smul_smul]
  change ((-(a*d.pairs.weight p.1 p.2))/d.pairs.denom p.1) •
    (d.perturb.localY t p.1 z • d.perturb.h t p.2 -
      d.perturb.noise t p.2 z • d.perturb.primitive t p.1 z) =
    (a*((-d.pairs.weight p.1 p.2)/d.pairs.denom p.1)) • _
  rw [← mul_neg,mul_div_assoc]

theorem attenuate_response (ha : |a| ≤ 1) (l : ℕ) :
    (d.attenuate ha).response l = fun z => a • d.response l z := by
  funext z
  change h.jointRate (coord (j+1)) l z
    ((d.attenuate ha).perturb.average (d.offset : Measure Γ) z) =
      a • h.jointRate (coord (j+1)) l z (d.perturb.average (d.offset : Measure Γ) z)
  simp only [Motion.average,d.attenuate_raw ha,integral_smul,map_smul]

end Room.RawMotion

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
  (b : FlatBoard h θ D₀) {i : ℕ} {v : State}
local notation "r₀" => Tangent.Radii.radius A A θ 0

def RawTransport (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} {θ S : ℝ} {h : s.Room (-A,x,0)}
    (b : FlatBoard h θ S) (v : State) (i : ℕ),
    0 < x.2.1 → ‖((0,v,0):Input)‖ ≤ Real.exp (8*A) →
    let X := fixedColumn (Tangent.Radii.radius A A θ 0) x.2.1 v
    b.terminalRows.D i X ≤ Real.exp (-(8000000*β)*A) →
    (s.flat_shot b.grid i).MidMotion h (0,v,0)

theorem raw_transport
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, RawTransport W φ m B A := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const φ.radius
  filter_upwards [Room.RawMotion.travel_all W φ m B,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with A hs he
  intro s x θ S h b v i hg hv X hD
  have hε : h.data.i.ε * φ.radius < 1/2 := by
    rw [Room.data,record_scale]
    change Real.exp (- - -A)*φ.radius < _
    rwa [neg_neg]
  let r := Tangent.Radii.radius A A θ 0
  let a := Shot.factor A r x.2.1 X
  have hx : forward r x.2.1 X = -((0,v,0):Input) :=
    fixedColumn_eq (b.grid.fit.pos (Nat.zero_le _)) hg v
  have ha : |a| ≤ 1 := by
    rw [abs_of_pos (Shot.factor_pos _ _ _ _)]
    unfold Shot.factor
    split
    · exact le_rfl
    change max |(0:ℝ)| _ ≤ _
    rw [abs_zero,max_le_iff,hx,norm_neg]
    exact ⟨zero_le_one,(div_le_one (Real.exp_pos _)).mpr hv⟩
  let p := s.flat_shot b.grid i
  let d := (b.terminalMotion i X).attenuate ha
  have hh : d.response (s.grid.firstFace (b.grid.atTime i)) =
      b.terminalValue i X (b.terminalWalk X i) (s.grid.firstFace (b.grid.atTime i)) :=
    (b.terminalMotion i X).attenuate_response ha _
  obtain ⟨t,_,hfixed⟩ := hs h hε d p.bound p.arc
  refine ⟨_,_,⟨t,hfixed⟩,p.aligned_points h b.room hx (d.strong p.bound)
    (Real.exp_pos _).le ?_,(Real.exp_pos _).le,le_rfl⟩
  rw [hh]
  have h₀ := ENNReal.ofReal_le_ofReal hD
  rw [terminal_D_eq,observedDepth,ENNReal.ofReal_toReal (b.observedDepth_finite i X p)] at h₀
  exact h₀

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
