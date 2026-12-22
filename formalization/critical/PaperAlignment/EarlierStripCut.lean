import PaperAlignment.EarlierStripRate
import PaperAlignment.EarlierStripCost
import PaperAlignment.EarlierStripCells

/-! The earlier integral only needs the tensor on polynomially many cells around either endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripCutUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {δ : ℝ} {e : s.Shot y} {X : TangentV} {g : TrueRule q} {p : PT} {z : ℕ → Ω}

def StripCutAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (g : TrueRule q) (f : ℕ) {δ : ℝ} (hδ : 0 < δ) (p : PT) (z : ℕ → Ω) (R : ℝ) :=
  let τ := s.scheduled d.fit d.small hi
  let r := Real.exp y
  let J := stripUnit g A (f*2)
  let Q := J * (radialCost (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2
  let D := stripEnvelope p r g.κ (J/r^8)
  let tile := (Seed.cover (d.fit.pos hi)).some
  Integrable D ν₂ ∧ (∫ u, D u ∂ν₂) ≤ Q ∧
  ∃ (I₁ I₂ : Finset (Fin tile.n)),
    (I₁.card:ℝ) ≤ (2*(A^(f+2)+2)+1)^4 ∧ (I₂.card:ℝ) ≤ (2*(A^(f+2)+2)+1)^4 ∧
    (∀ u ∈ stripBox p (A^2*r), tile.label u.1 ∈ I₁ ∧ tile.label u.2 ∈ I₂) ∧
    ∃ V : PT → ℂ, Integrable V ν₂ ∧
      (∀ u ∉ stripBox p (A^2*r), V u = 0) ∧
      (∀ u, ‖V u‖ ≤ D u ∧ ∀ m : ℝ, m*r ≤ dist u.1 p.1 + dist u.2 p.2 →
        ‖V u‖ ≤ Real.exp (-(g.κ/3*m))*D u) ∧
      ‖d.pointOld e hi X z p - ∫ u, V u * d.shortRowEntry hδ hi X τ.bound τ.arc u z ∂ν₂‖ ≤ R

variable {d} in
theorem StripAt.cut {hi : i ≤ endIndex} (h : d.StripAt hi e X g (f*2) p z R)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/32) (hr : Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i) :
    d.StripCutAt hi e X g f hδ p z
      (R + stripOmit g A (f*2) δ*((d.site hi).S * ‖d.current hi hi X z‖)) := by
  let r := Real.exp y
  let τ := s.scheduled d.fit d.small hi
  let Y := stripUnit g A (f*2)
  let b := d.site hi
  let T := d.current hi hi X z
  let S := stripBox p (A^2*r)
  have hA := s.pos
  have hb := d.fit.pos hi
  have hb' : rad i ≤ 1 := (Real.log_nonpos_iff hb.le).mp ((d.radius_upper hi).trans
    (by linarith only [s.pos]))
  have hn : (0:ℝ) < ⌊A⌋₊ := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hc : r ≤ A^f*rad i := ((div_le_iff₀' (by positivity : 0 < (⌊A⌋₊:ℝ)^f)).mp hr).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.floor_le hA.le) f) hb.le)
  obtain ⟨I,J,hI,hJ,hij⟩ := strip_cell_pair p hb hb' (by positivity : 0 < A^(f+2))
    (show A^2*r ≤ A^(f+2)*rad i from (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq
      (by rw [pow_add];ring))
  obtain ⟨hD,hM,hv⟩ := h
  obtain ⟨V,hV,hb₀,hvb⟩ := hv hδ hδ'
  have hm := stripBox_meas p (A^2*r)
  refine ⟨hD,hM,I,J,hI,hJ,hij,S.indicator V,hV.1.indicator hm,
    fun _ hu => Set.indicator_of_not_mem hu _,?_,?_⟩
  · intro u
    by_cases hz : u ∈ S
    · rw [Set.indicator_of_mem hz]
      exact hb₀ u
    rw [Set.indicator_of_not_mem hz,norm_zero]
    have h₀' := (norm_nonneg _).trans (hb₀ u).1
    exact ⟨h₀',fun _ _ => mul_nonneg (Real.exp_pos _).le h₀'⟩
  have hS : b.S ≤ 1 := by
    change (d.site hi).S ≤ 1
    rw [d.site_time]
    exact pow_le_one₀ hb.le hb'
  let F (u : PT) := d.shortRowEntry hδ hi X τ.bound τ.arc u z
  have he (u : PT) : F u = Reading.shortReport b.positive hδ T u :=
    d.strip_row hi X z hδ u
  have hF : Continuous F := by
    rw [funext he]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel (mul_pos hδ b.positive) T)
  have hf (u : PT) : ‖F u‖ ≤ shortProbeConstant δ * (b.S*‖T‖) := by
    rw [he];exact strip_short_report hδ b.positive hS (hδ'.trans (by norm_num)) T u
  have hB := (norm_nonneg _).trans (hf p)
  have ht := strip_tail (p:=p) (R:=A^2) (Real.exp_pos y) g.hκ (strip_unit_nn g hA.le (f*2)) hB hF hf
    hV.1 (fun u => (hb₀ u).2 (A^2))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ u, V u * F u ∂ν₂) _).trans
    (add_le_add hvb (ht.trans_eq ?_))
  unfold stripOmit b T
  ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end