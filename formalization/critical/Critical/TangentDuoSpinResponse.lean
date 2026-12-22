import Critical.TangentDuoSpinGate
import Critical.TangentDuoSpinRotation
import Critical.TangentDuoSpinSignal
import Critical.TangentDuoSpinScreen
import Critical.AnnulusChannelTest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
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

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinResponseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinResponseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i



variable {x : UnitTorus} (π : Coupling W (shiftNoise x))

theorem spin_projected_mem (hj : j < endIndex) (X : Column) (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    Integrable (fun z => Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hj X t i z) (ν₀) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let w₀ := b.terminalWalk X (j+1) j
  have he : Even.Bound ν₀ 128 (w₀.read (tile t i)) (Real.exp (10*A)*c/c) := by
    rw [mul_div_cancel_right₀ _ hc.ne']
    have hv : Measurable (w₀.read (tile t i)) :=
      w₀.measured.comp (measurable_const.prodMk measurable_id)
    refine ⟨(Real.exp_pos _).le,hv.aestronglyMeasurable,?_⟩
    refine (eLpNorm_mono (g:=fun _ => Real.exp (10*A)) ?_).trans ?_
    · intro z
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact w₀.bound _ _
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
    simp [Real.enorm_eq_ofReal_abs]
  have hb := b.spin_primitive hj X t i (b.spin_extreme hj X t i (π:=Real.exp (10*A)*c) he)
  have hy : MemLp (fun z => ‖c • b.spinGradient hj X t i z‖) 128 (ν₀) :=
    ⟨hb.meas.aestronglyMeasurable,hb.bound.trans_lt ENNReal.ofReal_lt_top⟩
  exact (integrable_norm_iff ((b.spin_primitive_strong hj X t i).const_smul c).aestronglyMeasurable).mp
    (hy.integrable (by norm_num))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_screen_test (hj : j < endIndex) (t : UnitTorus) {H₁ : Set (ℕ → Ω)}
    (hm : MeasurableSet H₁) (R : ℝ) {c : ℝ} (hc : 0 ≤ c) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩))
    {Y : (ℕ → Ω) → D₁} (hy : StronglyMeasurable Y) (hi : Integrable Y (ν₀)) :
    Integrable (fun z => b.spinScreen hj t H₁ R c i z (Y z)) (ν₀) := by
  refine Integrable.mono' (hi.norm.const_mul c)
    (beam_link (b.spin_screen_meas hj t hm R c i) hy).aestronglyMeasurable (.of_forall fun z => ?_)
  exact ((b.spinScreen hj t H₁ R c i z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (aperture_bound hc z) (norm_nonneg _))


def SpinPreserved : Prop :=
  ∀ (x : UnitTorus) (π : Coupling W (shiftNoise x)), b.ShiftSafe π

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_preserved_safe (hm : MovingProbes m) (k : ℕ)
    (he : b.good = h.safe k) : b.SpinPreserved :=
  fun _ ψ => b.shift_safe ψ hm k he

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem marginals {f g : (ℕ → Ω) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ z ∂π.law, f z.1 = g z.2) : (ν₀).map g = (ν₀).map f := by
  calc
    _ = π.law.map (g ∘ Prod.snd) := by rw [← Measure.map_map hg π.right.measurable,π.right.map_eq]
    _ = π.law.map (f ∘ Prod.fst) := Measure.map_congr (he.mono fun _ hz => hz.symm)
    _ = _ := by rw [← Measure.map_map hf π.left.measurable,π.left.map_eq]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem moved_tiles {n : ℕ} [NeZero n] (t : UnitTorus) (i k : FreeSum.Cell n) :
    tile t (i+k) = tile t k + unitScreeningGridCentre n i := by
  rw [tile,tile,grid_add]
  abel

def spinResponse (hm : MovingProbes m) (hc : h.FrozenMatch)
    (hs : b.SpinPreserved) (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)] (X : Column) (t : UnitTorus)
    {H₁ : Set (ℕ → Ω)} (hM : MeasurableSet H₁) (hh : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (R : ℝ) {c : ℝ} (hp : 0 ≤ c) : Response (ν₀) (b.grid.cells ⟨j,hj⟩) (D₁) where
  D := b.spinScreen hj t H₁ R c
  basis := b.spinBasis hj t
  Y i z := Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hj X t i z
  primitive i z := Shot.factor A (r₀) w.2.1.2.1 X • b.spinGradient hj X t i z
  constant_int i k := b.spin_screen_test hj t hM R hp k (Y:=fun _ => b.spinBasis hj t i)
    stronglyMeasurable_const (integrable_const _)
  primitive_int i k := b.spin_screen_test hj t hM R hp k
    ((b.spin_primitive_strong hj X t i).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)) (b.spin_projected_mem hj X t i)
  direct_law i k := by
    let x := unitScreeningGridCentre (b.grid.cells ⟨j,hj⟩) i
    obtain ⟨π⟩ := isometric_coupling W (shiftNoise x)
    have hx : tile t i = tile t (0:FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) + x := by simpa only [add_zero] using moved_tiles t i 0
    refine marginals π (beam_link (Y:=fun _ => b.spinBasis hj t 0)
        (b.spin_screen_meas hj t hM R c k) stronglyMeasurable_const)
      (beam_link (Y:=fun _ => b.spinBasis hj t i)
        (b.spin_screen_meas hj t hM R c (i+k)) stronglyMeasurable_const) ?_
    filter_upwards [b.spin_screen_moves π hm hj hh R c (moved_tiles t i k)] with z hz
    rw [hz,b.shifted_basis hj hx]
  pair_law i k := by
    let x := unitScreeningGridCentre (b.grid.cells ⟨j,hj⟩) i
    obtain ⟨π⟩ := isometric_coupling W (shiftNoise x)
    have hx : tile t i = tile t (0:FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) + x := by simpa only [add_zero] using moved_tiles t i 0
    let a := Shot.factor A (r₀) w.2.1.2.1 X
    refine marginals π (beam_link (b.spin_screen_meas hj t hM R c k)
      ((b.spin_primitive_strong hj X t 0).const_smul a))
      (beam_link (b.spin_screen_meas hj t hM R c (i+k))
        ((b.spin_primitive_strong hj X t i).const_smul a)) ?_
    filter_upwards [b.spin_screen_moves π hm hj hh R c (moved_tiles t i k),
      (b.spin_moves π hm hc (hs x π) hj.le X).shift_primitive (hj:=hj) hm hc (hs x π) hx] with z hz hu
    rw [hz,map_smul,hu]




end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
