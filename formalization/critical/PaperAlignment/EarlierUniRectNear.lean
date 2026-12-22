import PaperAlignment.EarlierUniRectFirst
import PaperAlignment.EarlierUniScalarEvent
import PaperAlignment.EarlierUniScalarBudget

/-! Use one common full-measure event on all points and all comparison radii, even when the response radius is capped. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectNearUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
local notation "pairs" => ((ℕ → Ω) × (ℕ → Ω))
variable {σ U γ η δ ξ K₂ D F S H : ℝ} {hσ : 0 < σ}
variable {Λ Λ' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
variable {d} {e} {X : TangentV} {ρ c : ℕ}

local notation "samples" => (SProd.sprod (ae ν₀) (ae ν₀))
open TopologicalSpace

theorem rect_fiber_precise (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {D : ℝ} {Q : UnitTorus → ℝ → ((ℕ → Ω) × (ℕ → Ω)) → Prop}
    (hp : ∀ x U, D ≤ U → ∀ᶠ z in Room.pinned W (testing U x), Q x U z) :
    ∀ᶠ z in samples, ∀ (x : UnitTorus) (U : ℝ), 0 < U → D ≤ U →
      rawRead W (testing (2*U) x) z.1 = rawRead W (testing (2*U) x) z.2 →
      ∀ ε > 0, ∃ (x' : UnitTorus) (U' : ℝ), dist x x' < ε ∧ U ≤ U' ∧ Q x' U' z := by
  let c := denseSeq UnitTorus
  have h (i : ℕ × ℚ) : ∃ T : Set (ℕ → Ω), (ν₀) T = 0 ∧
      ∀ a ∉ T, ∀ b ∉ T, D ≤ (i.2:ℝ) →
      rawRead W (testing i.2 (c i.1)) a = rawRead W (testing i.2 (c i.1)) b →
        Q (c i.1) i.2 (a,b) := by
    by_cases h : D ≤ (i.2:ℝ)
    · obtain ⟨S,_,hs,hh⟩ := pin_fiber W _ (hp (c i.1) (i.2:ℝ) h)
      exact ⟨S,hs,fun a ha b hb _ => hh a ha b hb⟩
    exact ⟨∅,measure_empty,fun _ _ _ _ h' => (h h').elim⟩
  choose T hT hh using h
  have hm : ∀ᵐ z ∂ν₀, ∀ i, z ∉ T i :=
    ae_all_iff.mpr (fun i => ae_iff.mpr (measure_mono_null (fun _ hx => not_not.mp hx) (hT i)))
  refine eventually_prod_iff.mpr ⟨_,hm,_,hm,?_⟩
  intro a ha b hb x U hU hD he ε hε
  obtain ⟨n,hn'⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq UnitTorus) x
    (min ε (U/2000)) (by positivity)
  obtain ⟨hε',hn⟩ := lt_min_iff.mp hn'
  change dist x (c n) < _ at hn
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show U+480*dist x (c n) < 2*U-dist x (c n) by
    linarith only [hn,hU])
  have hd : D ≤ (r:ℝ) := by linarith only [show 0 ≤ dist x (c n) from dist_nonneg,hD,hr]
  have hs : testing (r:ℝ) (c n) ⊆ testing (2*U) x := by
    intro y hy
    change dist y (c n) ≤ _ at hy
    change dist y x ≤ _
    linarith only [hy,hr',dist_triangle_right y x (c n)]
  exact ⟨c n,r,hε',by linarith only [show 0 ≤ dist x (c n) from dist_nonneg,hr],hh (n,r) a (ha _) b (hb _) hd (rect_restrict hs he)⟩



variable {Y : ((ℕ → Ω) × (ℕ → Ω)) → ℝ}
theorem rect_first_precise (V : Input) (hD : 1 ≤ D) (hδ : 0 < δ)
    (h : ∀ (x : UnitTorus) {U : ℝ}, D*Real.exp y ≤ U →
      d.RectFirstWith hσ e Λ Λ' x U (uniFirstRadius A y U n) δ Y) :
    ∀ᶠ z in samples, ∀ (p : PT) (U : ℝ), D*Real.exp y ≤ U →
      let R := uniFirstRadius A y U n
      dist p.1 p.2 < R/240 →
      rawRead W (testing (2*U) p.1) z.1 = rawRead W (testing (2*U) p.1) z.2 →
      z.1 ∉ Λ → z.2 ∉ Λ → z.1 ∉ Λ' → z.2 ∉ Λ' →
      z.1 ∈ d.room.self_of_nhds.safe (obs) → z.2 ∈ d.room.self_of_nhds.safe (obs) →
      ‖d.lensFirstEntry e hσ V p z.2-d.lensFirstEntry e hσ V p z.1‖ ≤
        ‖Y z‖ * shortSize s V * earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/obsR) := by
  let Q : UnitTorus → ℝ → pairs → Prop := fun x U z =>
    let R := uniFirstRadius A y U n
    z.1 ∉ Λ → z.2 ∉ Λ → z.1 ∉ Λ' → z.2 ∉ Λ' →
    z.1 ∈ d.room.self_of_nhds.safe (obs) → z.2 ∈ d.room.self_of_nhds.safe (obs) →
    ∀ p : PT, dist x p.1 ≤ R/240 → dist x p.2 ≤ R/240 →
      ‖d.lensFirstEntry e hσ V p z.2-d.lensFirstEntry e hσ V p z.1‖ ≤
        Y z * shortSize s V * earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/obsR)
  have hc := rect_fiber_precise W (Q:=Q) (D:=D*Real.exp y) (fun x _ hU => h x hU V)
  filter_upwards [hc] with z hz p U hu R hd he h₁ h₂ h₃ h₄ h₅ h₆
  have hU := (mul_pos (zero_lt_one.trans_le hD) (Real.exp_pos _)).trans_le hu
  obtain ⟨a,U',ha,hU',hh⟩ := hz p.1 U hU hu he (R/240-dist p.1 p.2) (sub_pos.mpr hd)
  let R' := uniFirstRadius A y U' n
  have hR : R ≤ R' := by
    have hu : 0 < earlierDilation n := by unfold earlierDilation; positivity
    exact div_le_div_of_nonneg_right (min_le_min hU' le_rfl) hu.le
  have hdist : 0 ≤ dist p.1 p.2 := dist_nonneg
  have h₇ : dist a p.1 ≤ R'/240 := by linarith only [ha,hR,dist_comm a p.1,hdist]
  have h₈ : dist a p.2 ≤ R'/240 := by linarith only [ha,hR,dist_triangle a p.1 p.2,dist_comm a p.1]
  refine (hh h₁ h₂ h₃ h₄ h₅ h₆ p h₇ h₈).trans ?_
  have hw := shortSize_nn s V
  have hY : Y z ≤ ‖Y z‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
  refine mul_le_mul (mul_le_mul_of_nonneg_right hY hw) ?_ (Real.exp_pos _).le (by positivity)
  change earlierDecayFloor _ _ (R'/Real.exp y) ≤ _
  unfold earlierDecayFloor
  gcongr



end Board
end Gauge
end Critical.Shield.Method.Vary
end