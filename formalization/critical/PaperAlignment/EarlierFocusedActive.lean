import PaperAlignment.EarlierFocusedLive
import PaperAlignment.EarlierFocusedPhysical

/-! The selected old boundary transfers to every active decision probe in the observation ball. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedActiveUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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

variable {y u : ℝ} {a x : UnitTorus} {z : ℕ → Ω}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "jt" => s.grid.t (j+1)

variable {z' : ℕ → Ω} {J₀ U κ γ δ : ℝ} {e : s.Shot y}

def EarlierActivePrices (hi : i ≤ endIndex) (j : ℕ) (a : UnitTorus) (z z' : ℕ → Ω)
    (L κ γ δ : ℝ) :=
  ∀ (hj : j < s.grid.k), ∀ l,
    (h₀).EarlierFocusedPrice hj (s.scheduled d.fit d.small hi).bound
      (s.scheduled d.fit d.small hi).arc a
      ((m.probes (Real.sqrt (s.grid.t (j+1)))).p l a) z z' L κ γ δ

theorem earlier_focus_active (hi : i ≤ endIndex) (hj : j ∈ Finset.Ico (ind i) (s.grid.firstFace y))
    (hA : 10 ≤ A) (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hv : (h₀).Vacant z x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (hv' : (h₀).Vacant z' x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    {a₀ : UnitTorus} (ha₀ : dist a₀ x ≤ A^3*Real.exp y) (h : (h₀).mask j z a₀ ≠ 0 ∨ (h₀).mask j z' a₀ ≠ 0)
    (ha : dist a x ≤ A^3*Real.exp y)
    {b : UnitTorus} (ha' : dist b a ≤ U/480)
    (hw : (h₀).EarlierReturnGates (s.grid.firstFace y) b z z' U J₀ L κ γ δ)
    (e : s.Shot y) : d.EarlierActivePrices hi j a z z' L κ γ δ := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hj
  have hj' : j ∈ Finset.Ico (ind i) (ind (k+1)) := Finset.mem_Ico.mpr ⟨hl,hh.trans_le hk⟩
  have h₀₁ : (d.site hi).S ≤ jt ∧ (d.site hi).S ≤ J₀*(jt) := by
    rcases h with h | h
    · exact d.earlier_focus_band hi hj' hA hu hJ hv ha₀ h
    exact d.earlier_focus_band hi hj' hA hu hJ hv' ha₀ h
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  have hr : Real.sqrt (jt) ≤ Real.exp y :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(s.grid.increasing hh e.bound).trans ht⟩
  intro hj₀
  exact hw j hh hj₀ (ind i) hl _ (s.scheduled d.fit d.small hi).arc h₀₁.1 h₀₁.2 a ha'
    (d.earlier_focus_vacant hi (hh.trans_le hk) hA hu hr hv ha)
    (d.earlier_focus_vacant hi (hh.trans_le hk) hA hu hr hv' ha)

end Board
end Gauge
end Critical.Shield.Method.Vary