import Critical.TransitHeatQuiet
import Critical.OriginMaskGrowth
import Critical.TangentFlowJumpMask
import Critical.TangentThermalGateStep
import PaperAlignment.CrudeMirror
import PaperAlignment.EarlierSample
import PaperAlignment.EarlierFacePair

/-! A microscopic crossing with the same scheduled row on each side. The two potentials and their actual corrected tangent directions differ by a single mask insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceEnergyUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)

/-- At a micro face use the same coefficient cut-off on the left and on the right. -/
def faceEntry (hi : i ≤ endIndex) (X : TangentV) (hj : j < s.grid.k) (p : PT) (z : ℕ → Ω) :=
  d.rowEntry hi X hj (s.grid.arc_left (j+1)) p z -
    d.rowEntry hi X hj.le (s.grid.arc_right j) p z

theorem face_supplied (hi : i ≤ endIndex) (j : ℕ) (z : ℕ → Ω) :
    d.driver hi X j z = d.supplied X hi j z := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have he (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  simp only [supplied, Room.correctedJet]
  rw [he]
  rfl

theorem face_driver_step (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (h : Regime C N θ) (hl : (ind i) ≤ j) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) →
      d.driver hi X (j+1) z - d.driver hi X j z = s.update j (d.pastRate hi X j z) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let v := forward (r₀) w.2.1.2.1 X
  have hoff : (d.motion hi X).off (j+1) := by
    refine (d.motion_off hi X _).mpr ?_
    exact fun k hk => Nat.lt_succ_of_le ((d.level_le hi hk.le h).trans hl)
  have he : ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) →
      d.supplied X hi (j+1) z - d.supplied X hi j z = s.update j (d.pastRate hi X j z) :=
    (d.motion hi X).aligned c d.room hj (by linarith only [s.large]) hoff v
  filter_upwards [he] with z hz
  rw [d.face_supplied X hi,d.face_supplied X hi]
  exact hz

theorem face_update_quiet (Q : C(UnitTorus,ℝ))
    (hQ : ∀ u, dist u x ≤ R/5 + (fr) → Q u = 0) : EarlierOn x R (s.update j Q) 0 := by
  intro u hu
  have he := Room.update_near s j Q hu (le_refl 0) (fun v hv => by rw [hQ v hv,abs_zero])
  simpa only [mul_zero] using he

theorem face_silent (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (h : Regime C N θ) (hl : (ind i) ≤ j) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) → (h₀).Quiet (j+1) 0 x z →
      let a := (h₀).contact hj.le (s.grid.arc_right j)
      let b := (h₀).contact hj (s.grid.arc_left (j+1))
      EarlierOn x (A^2*(fr)) (b.b.V z-a.b.V z) 0 ∧
      EarlierOn x (A^2*(fr)) (d.driver hi X (j+1) z - d.driver hi X j z) 0 := by
  filter_upwards [d.face_driver_step X hi hj h hl] with z hz hs hq a b
  have hA : 4 ≤ A^2 := by nlinarith only [s.large]
  have hm (u : UnitTorus) (hu : dist u x ≤ A^2*(fr)/5+(fr)) : (h₀).mask j z u = 0 :=
    hq j (Nat.lt_succ_self j) (by simp) u (by
      linarith only [hu,mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg (ft)), Real.sqrt_nonneg (ft)])
  constructor
  · have he : b.b.V z - a.b.V z = s.update j ((h₀).mask j z) := (h₀).jump_value j z
    rw [he]
    exact face_update_quiet _ hm
  rw [hz hs]
  exact face_update_quiet _ (fun u hu => (h₀).vanishing j z _ _ u (hm u hu))

theorem face_quiet_difference (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (h : Regime C N θ) (hl : (ind i) ≤ j) (hs : Alarm.Thermal.Slender (fz)) (p : PT)
    (hd : dist p.1 p.2 ≤ A^2*(fr)/240) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (j+1) → (h₀).Quiet (j+1) 0 p.1 z →
      let a := (h₀).contact hj.le (s.grid.arc_right j)
      let b := (h₀).contact hj (s.grid.arc_left (j+1))
      let V := forward (r₀) w.2.1.2.1 X
      let F := earlierLegFee b z V.2.1 (d.driver hi X (j+1) z)
      let R := A^2*(fr)
      ‖d.faceEntry hi X hj p z‖ ≤ earlierBill (earlierC q) β a.S F
        (earlierGain (fr) R (earlierDecay q) (b.b.V z-a.b.V z) 0)
        (earlierGain (fr) R (earlierDecay q) (d.driver hi X (j+1) z - d.driver hi X j z) 0) := by
  filter_upwards [d.face_silent X hi hj h hl p.1] with z hz hz₀ hq a b V F R
  obtain ⟨_,hδ,hf⟩ := (Room.compact_pulse q).choose_spec.choose_spec
  have he : Real.exp (fz) = (fr) := by
    rw [Mesh.logPoint,min_eq_left hj,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
  have ha : a.S ≤ 1 := by
    change RealAxis.HeatSymbol.time (-(fz)) ≤ 1
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le hs.1
  have ht := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hc : ∀ u, CompactInput (a.G z (normalPulse a u)) u (fr) (earlierC q/a.S) (earlierDecay q) := by
    rw [←he]
    exact hf (h₀) hj.le (s.grid.arc_right j) hs a.positive le_rfl z
  exact face_sandwich (a:=a) (b:=b) (p:=p) rfl rfl (fun _ => rfl) V.2.1 ht (by positivity)
    (by rw [dist_self]; positivity) hd ha hδ.le le_rfl le_rfl
    (hz hz₀ hq).1 (hz hz₀ hq).2 hc


end Board
end Gauge
end Critical.Shield.Method.Vary
end