import PaperAlignment.PowerLensImmediateOutside
import PaperAlignment.PowerLensImmediateReal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateReleaseulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}


variable [HeatRatio]
open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


variable {D₀ D₁ : Set (ℕ → Ω)} {o : ℕ}

def CurrentSuppressed (d : Board s w N θ M) (X : TangentV) (H : ℝ)
    (j : ℕ) (e : s.Shot y) (C : ℝ) (v o : ℕ) :=
  ∀ (u : PT) {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)),
    (I.card:ℝ) ≤ A^o → (∀ l ∈ I, d.ScaleGate y (T l)) →
    ∀ {k}, j ≤ k → k ≤ j+1 → ∀ hk : k ≤ endIndex,
      Bound ν₀ 128 ((⋃ l ∈ I, T l).indicator (d.shortRowEntry hσ hk X e.bound e.arc u))
        (C*((A^v)⁻¹*d.mildFullMajor hσ X H j))

theorem immediate_release
    (hy : y ≤ -β*A) (hA : 1 ≤ A) (hv : Real.exp (-2*A) ≤ (A^v)⁻¹)
    (hh : 0 ≤ H) (hQ : 0 ≤ d.mildFullMajor hσ X H j)
    (hhQ : H ≤ Real.exp A*d.mildFullMajor hσ X H j)
    (hB : d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H))
    (hgood : d.good = (h₀).safe (ind (endIndex)))
    (hs : ∀ l ≤ s.grid.firstFace (-β*A),
      (ν₀).real ((h₀).safe l)ᶜ ≤ Real.exp (-(restartPrice m K+2)*A))
    (hD : MeasurableSet D₀) (hP : (ν₀).real D₀ ≤ 2*Real.exp (-(256*(historyExponent m+66))*A))
    (hD' : MeasurableSet D₁) (hP' : (ν₀).real D₁ ≤
      3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A))
    (hE : MeasurableSet E) (hE' : (ν₀).real E ≤
      Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hm : ∀ {ι : Type} (I : Finset ι) (T : ι → Set (ℕ → Ω)), (∀ l ∈ I, d.ScaleGate y (T l)) →
            MeasurableSet (⋃ l ∈ I, T l))
    (hcur : d.CurrentPaid hσ X H j e C v o D₀ D₁ E) :
    d.CurrentSuppressed hσ X H j e (C+1) v o := by
  have hh₁ := frozenExponent_history m K
  have hh₂ := historyExponent_nonneg m
  have hh₃ : 256*(frozenExponent q m.H K+12) ≤
      (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
  have hx : 256*(historyExponent m+66) ≤ restartPrice m K+2 := by
    unfold restartPrice
    linarith only [hh₁,hh₂]
  have hb : 256*(historyExponent m+66) ≤ 256*(2*(frozenExponent q m.H K)) := by
    linarith only [hh₁,hh₂]
  have hu : 256*(historyExponent m+66) ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
    linarith only [hh₁,hh₂,hh₃]
  have hf : -β*A = s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).symm
  have hface := (s.grid.first_spec
    (((s.grid.logPoint_mono (Nat.zero_le _)).trans e.arc.1).trans hy) hf.le).2.2
  have h₁ := hs (obs) (s.grid.first_le (hy.trans hface))
  have hlast : Real.log (rad (endIndex)) ≤ -β*A := by
    have hl := d.radius_upper le_rfl
    linarith only [hl,s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  have h₂ : (ν₀).real d.goodᶜ ≤ Real.exp (-(restartPrice m K+2)*A) := by
    rw [hgood]
    exact hs _ (s.grid.first_le (hlast.trans hface))
  have hmg : MeasurableSet d.good := by
    rw [hgood]
    exact (h₀).safe_meas (s.scheduled d.fit d.small le_rfl).bound
  rw [show -256*(2*(frozenExponent q m.H K*A)) = -(256*(2*frozenExponent q m.H K))*A
    by ring] at hE'
  have hu' := immediate_failure hA hx hb hu h₁ h₂ hE' hP hP'
  intro u ι I T hI hT k hjk hk hk'
  refine immediate_remove s.pos hv hh hQ hhQ (((h₀).safe_meas e.bound).inter hE.compl)
    ((hmg.inter hD.compl).inter hD'.compl) (hm I T hT)
    (order_256 ((hB hk' e.bound e.arc).2 u)) hu' (hcur u I T hI hT hjk hk hk')


end Board
end Gauge
end Critical.Shield.Method.Vary
end
