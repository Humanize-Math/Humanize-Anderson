import PaperAlignment.EarlierDriftJoined
import PaperAlignment.EarlierDriftMotion

/-! The exact old-row and motion contribution to the difference between two resampled rows. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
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
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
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


variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X




open Shot
variable {g : EarlierDrift} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator


open Tangent.Match Alarm.OffBall
variable {U H : ℝ} {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))



variable {η u K₀ L₀ : ℝ}

def DriftRemainder (g : EarlierDrift) {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂)
    (D : Set (ℕ → Ω)) (κ η K₀ L₀ H : ℝ) :=
  ∀ (l : ℕ), k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex)
    (p : PT) (u U : ℝ), 0 ≤ u → L₀*Real.exp y ≤ U → u*Real.exp y ≤ U →
    (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) →
    let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
    let L := d.motionAmount X H κ η (↑(2*((largePower θ (chosenPower Z) (2*n))+2):ℕ)) K₀ u k
    let P₀ := driftTwoSides g g₀ A n (largePower θ (chosenPower Z) (2*n)) (U/2) (Real.exp y)
      (d.paperMajor X H k) (H*Real.exp (-K₂*A))
    ∃ V : Pairs → ℝ, Bound μ 128 V (P₀+((↑(2*(2*n)+1:ℕ)):ℝ)*(2*L)) ∧
      ∀ᵐ z ∂μ, z.1 ∈ d.good → z.2 ∈ d.good → z.1 ∉ D → z.2 ∉ D →
      ∃ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
        let Q (v : ℕ → Ω) := d.rowEntry hl X e.bound e.arc p v + Reading.jump (d.point e) v
          (-(scaling w A (r₀) X) • d.changeSum y hi X v) p
        Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        (∀ v, v = z.1 ∨ v = z.2 → (∀ x, d.ChangeCells i hi X y n x v) ∧
          (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
            d.room.self_of_nhds.Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))) ∧
        ‖Q z.1 - Q z.2‖ ≤ V z

theorem earlier_drift_merge {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂)
    {D : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.NearWindow e k ((largePower θ (chosenPower Z) (2*n))+2) κ η K₀)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
    (hc : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad (candidate θ (chosenPower Z) k a))
    (hs : ∀ (x : UnitTorus) {U : ℝ}, L₀*Real.exp y ≤ U → DriftCompare g D t Y x (U/2) U)
    (h' : ∀ (p : PT) {U : ℝ}, L₀*Real.exp y ≤ U → DriftCover g t p (U/2) U H)
    (h'' : ∀ (p : PT) {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → EarlierSupported t p u H) :
    DriftRemainder g t D κ η K₀ L₀ H := by
  intro l hl' hl'' hl₀ p u U h₀' hU hU' hW S μ L P₀
  have hp := mul_nonneg h₀' (Real.exp_pos y).le
  obtain ⟨V,hV,hv⟩ := earlier_drift_joined t p hr hA hZ hl hu (div_nonneg (hp.trans hU') (by norm_num))
    (hs p.1 hU) (h' p hU) (h'' p)
  obtain ⟨T,hT,ht⟩ := earlier_window_difference hk hl' hl'' h hX hc p h₀' hU' hW
  refine ⟨_,hV.add hT (by decide),?_⟩
  filter_upwards [hv,ht] with z hz ht hg hg' hn hn'
  obtain ⟨a,hal,hau,hc,hv⟩ := hz hg hg' hn hn'
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have he := hi.trans hk.le
  refine ⟨a,hal,hau,fun v hw => ⟨(hv v hw).1,(hv v hw).2.1⟩,?_⟩
  let Q (v : ℕ → Ω) := d.rowEntry hl₀ X e.bound e.arc p v + Reading.jump (d.point e) v
    (-(scaling w A (r₀) X) • d.changeSum y he X v) p
  have hQ (v) (ha : v = z.1 ∨ v = z.2) : Q v =
      d.pointOld e he X v p + d.annularEntry e i l X p v := by
    unfold Q rowEntry
    rw [d.runningRow_block]
    change Reading.report (d.point e).positive (d.pointRow e hl₀ X v) p +
      Reading.jump (d.point e) v (-(scaling w A (r₀) X) • d.changeSum y he X v) p = _
    rw [(hv v ha).2.2 l (hi.trans hl') hl₀,add_right_comm,sub_add_cancel]
    rfl
  change ‖Q z.1-Q z.2‖ ≤ V z + T z
  rw [hQ z.1 (.inl rfl),hQ z.2 (.inr rfl),add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hc (ht a))

#print axioms earlier_drift_merge
end Board
end Gauge
end Critical.Shield.Method.Vary