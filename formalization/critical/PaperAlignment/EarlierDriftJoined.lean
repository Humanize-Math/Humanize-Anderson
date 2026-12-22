import PaperAlignment.EarlierDriftCover
import PaperAlignment.EarlierDriftSymmetry

/-! One common old boundary with a paid difference at every pair of observation points. -/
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


def driftTwoSides (g : EarlierDrift) (g₀ : TrueRule q) (A : ℝ) (n f : ℕ) (R r H ε : ℝ) :=
  max (driftAmount g A n f (R/r) H ε) (2*earlierPanelAmount g₀ A n f (R/240/r) H ε)

def DriftBoundary {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (z : Pairs) (p : PT) (B₀ : ℝ) : Prop :=
  ∃ a : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower Z) k a
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
    Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
    ‖d.pointOld e hi X z.1 p - d.pointOld e hi X z.2 p‖ ≤ B₀ ∧
    ∀ v, v = z.1 ∨ v = z.2 →
      (∀ x, d.ChangeCells i hi X y n x v) ∧
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
      (∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
        Reading.report (d.point e).positive (d.pointRow e hl X v) p =
        d.pointOld e hi X v p - Reading.jump (d.point e) v
          (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
          ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p)

theorem earlier_drift_joined {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    {D : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hR : 0 ≤ R) (h : DriftCompare g D t Y p.1 R U)
    (h' : DriftCover g t p R U H)
    (h'' : ∀ {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → EarlierSupported t p u H) :
    let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
    ∃ V : Pairs → ℝ, Bound μ 128 V
      (driftTwoSides g g₀ A n (largePower θ (chosenPower Z) (2*n)) R (Real.exp y)
        (d.paperMajor X H k) (H*Real.exp (-K₂*A))) ∧
      ∀ᵐ z ∂μ, z.1 ∈ d.good → z.2 ∈ d.good → z.1 ∉ D → z.2 ∉ D → DriftBoundary t z p (V z) := by
  intro S μ
  have hm := d.room.self_of_nhds.safe_meas e.bound
  unfold DriftCompare at h
  rcases le_total (dist p.1 p.2) (R/240) with hd|hd
  · obtain ⟨V,hV,hv⟩ := h'
    refine ⟨V,hV.mono (le_max_left _ _),?_⟩
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (hm.prod hm),hv] with z h hz hv hg hg' hn hn'
    obtain ⟨a,hal,hau,hc,hs,hh,_⟩ := h hg hg' hn hn' hz.1 hz.2 p
    have hu' := earlier_drift_symmetry (p:=p) (z:=z.1) (z':=z.2) t hr hA hZ hl hu a hal hau
      (fun v hw => (hh v hw).2.2.1) p.1 R hR hs
    obtain ⟨hj,hj'⟩ := hu'.2 (by rw [dist_self]; positivity) hd
    exact ⟨a,hal,hau,hv a hj hj',fun v hw =>
      ⟨(hh v hw).2.1,(hh v hw).2.2.1,(hh v hw).2.2.2.1⟩⟩
  have hd' := (div_mul_cancel₀ _ (Real.exp_pos y).ne').le.trans hd
  obtain ⟨V,hV,hv⟩ := h'' hd'
  have hc := (rawInfo W (testing U p.1)).le
  have h₁ := Twin.first ν₀ hc
  have h₂ := Twin.second ν₀ hc
  have hb := (hV.lift _ h₁).add (hV.lift _ h₂) (by decide)
  rw [←two_mul] at hb
  refine ⟨_,(hb.mono_measure Measure.restrict_le_self).mono (le_max_right _ _),?_⟩
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (hm.prod hm),
    ae_restrict_of_ae (h₁.quasiMeasurePreserving.ae hv),ae_restrict_of_ae (h₂.quasiMeasurePreserving.ae hv)]
    with z h hz hv hv' hg hg' hn hn'
  obtain ⟨a,hal,hau,hc,hs,hh,_⟩ := h hg hg' hn hn' hz.1 hz.2 p
  have hu' := earlier_drift_symmetry (p:=p) (z:=z.1) (z':=z.2) t hr hA hZ hl hu a hal hau
    (fun v hw => (hh v hw).2.2.1) p.1 R hR hs
  exact ⟨a,hal,hau,(norm_sub_le _ _).trans (add_le_add (hv a hg z.2 hc) (hv' a hg' z.1 hu'.1)),
    fun v hw => ⟨(hh v hw).2.1,(hh v hw).2.2.1,(hh v hw).2.2.2.1⟩⟩

end Board
end Gauge
end Critical.Shield.Method.Vary