import Critical.TangentDuoRouteTerm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPanelIdleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
set_option maxRecDepth 3500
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus


open Tangent.Even
local notation "last" => s.grid.firstFace (-β*A)

private theorem quiet_motion {k : ℕ}
    (ho : ∀ i t, (b.terminalWalk X k i).read t =ᵐ[ν₀] 0) (l : ℕ) :
    (b.terminalMotion k X).response l =ᵐ[ν₀] 0 := by
  let V := b.terminalMotion k X
  let Y := FlatTape.sampleRows b.grid (b.terminalWalk X k)
  have he : Bound (ν₀) 128 (V.perturb.average (V.offset : Measure UnitTorus))
      (annularGain A 64*0) :=
    Y.average_even W (h.channels (last)) (ρ:=(V.offset:Measure UnitTorus))
      (V.pairs.stencil (last)) (by decide:(64:ℕ)≠0) le_rfl (by
        intro i t
        have hY : Measurable (Y.G i t) := (Y.measured i).comp
          (measurable_const.prodMk measurable_id)
        refine (Bound.zero (H:=ℝ)).major hY.aestronglyMeasurable ?_
        have hu : Y.G i t =ᵐ[ν₀] 0 := ho _ _
        filter_upwards [hu] with z hz
        simp [hz])
  rw [mul_zero] at he
  have hh : V.perturb.average (V.offset : Measure UnitTorus) =ᵐ[ν₀] 0 :=
    (eLpNorm_eq_zero_iff (p:=((128:ℕ):ℝ≥0∞)) he.measured (by simp)).mp
      (le_zero_iff.mp (by simpa using he.upper))
  filter_upwards [hh] with z hz
  change h.jointRate (coord ((last)+1)) l z (V.perturb.average (V.offset : Measure UnitTorus) z) = 0
  rw [hz,Pi.zero_apply,map_zero]

private theorem quiet_update {k : ℕ}
    (hv : forward (r₀) w.2.1.2.1 X = 0)
    (ho : ∀ i t, (b.terminalWalk X k i).read t =ᵐ[ν₀] 0) :
    ∀ i t, (b.terminalWalk X (k+1) i).read t =ᵐ[ν₀] 0 := by
  intro i t
  by_cases hi : i = k
  · subst i
    let r := s.flat_shot b.grid k
    let U := b.terminalValue k X (b.terminalWalk X k) ((level) k)
    have h₀ : r.blockRow h (r₀) X U =ᵐ[ν₀] 0 := by
      filter_upwards [b.quiet_motion ho ((level) k)] with z hz
      have hzero : Shot.insertion (h.contact r.bound r.arc) z 0 = 0 := by
        ext1 f
        change kineticJet (0:State) (Shot.lift (h.contact r.bound r.arc) z f) = 0
        have hh := kineticJet_bound (0:State) (Shot.lift (h.contact r.bound r.arc) z f)
        have hv₀ : Trajectory.Body.kinetic (0:State) = 0 := rfl
        rw [hv₀,norm_zero,mul_zero,zero_mul] at hh
        exact norm_le_zero_iff.mp hh
      change r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) ((level) k)) z = 0
      rw [b.full_row k X r z,hv]
      simp [earlierMark,earlierJet,Room.correctedJet,Shot.sandwich,hzero,hz]
    have hmean : ∫ z, r.blockRow h (r₀) X U z ∂ν₀ = 0 := by
      rw [integral_congr_ae h₀]
      simp
    filter_upwards [b.terminal_row_formula X (Nat.lt_succ_self k),h₀] with z hz he
    rw [hz t,Pi.zero_apply]
    by_cases hmem : z ∈ b.good
    · rw [indicator_of_mem hmem]
      have hR : b.terminalReading k X t z = 0 := by
        change r.cubeIntegral h (b.grid.scale k) (D₀*Real.log A) (r.blockRow h (r₀) X U z - ∫ b, r.blockRow h (r₀) X U b ∂ν₀) t = 0
        rw [he,hmean]
        simp [Shot.cubeIntegral,Shot.cubeEntry,physicalHeatSmoothedKernel]
      rw [hR,zero_div,Shot.trim_eq (by rw [abs_zero];exact (Real.exp_pos _).le)]
    simp only [Set.indicator_of_not_mem hmem]
  rw [terminalWalk,Function.update_of_ne hi]
  exact ho i t

/-- At zero physical velocity the centered readings vanish before every cutoff. -/
theorem quiet_response (hv : forward (r₀) w.2.1.2.1 X = 0)
    (k l : ℕ) : (b.terminalMotion k X).response l =ᵐ[ν₀] 0 := by
  refine b.quiet_motion ?_ l
  induction k with
  | zero => exact fun _ _ => .rfl
  | succ k ih => exact b.quiet_update hv ih

theorem quiet_insertion (hv : forward (r₀) w.2.1.2.1 X = 0)
    (i : ℕ) (p : Atom) :
    Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (b.insertionRow i X p) 0 := by
  refine ⟨_,Bound.zero (H:=ℝ),?_⟩
  apply ae_restrict_of_ae
  filter_upwards [b.quiet_response hv (i+1) ((level) i),b.quiet_response hv (i+1) ((level) (i+1))]
    with z hz hy
  simp [insertionRow,earlierJet,Room.correctedJet,hv,hz,hy,Reading.jump]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

