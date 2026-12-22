import Critical.AnnulusBallOpening
import Critical.AnnulusBallJump
import Critical.AnnulusRateCertified

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallRelayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

open Alarm.OffBall

def Relay (hj : j < endIndex) (X : TangentV) (a f n : ℕ) (u H : ℝ) :=
  ∀ l ∈ between s N θ j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    d.Tickets hj X l f n a u H ((h₀).cloud (level s N θ (j+1)) n (f+2+2*(4*n)))

theorem relay_jump (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (h₁ : OffBall.Clipping W φ 64 B)
    (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∃ c > (0:ℝ), ∀ u : ℝ, 0 ≤ u →
      Clipping W φ (256*(c+11)+10) B → Clipping W φ (256*((u+1)+2)) B →
      PreparedAt W φ m B (c+26) →
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ (r f : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      ∀ {u₀ : ℕ}, ActiveCenter W φ m B J R N u₀ w → ⌊A⌋₊ = u₀ → A = max N (u₀:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {C a b : ℝ} (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |a| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        d.Relay hj X r f n u H →
        ∀ y : PT, eLpNorm (d.transferJump hj X y) 128 (d.pointLaw (j+1)) ≤
          ENNReal.ofReal (reserve N (H + driftSource A (1/50) X)) := by
  obtain ⟨c,hc,he⟩ := stage_jump W φ m hB family hT hh hδ hβ hg
  refine ⟨c,hc,?_⟩
  intro u hu h₄ h₅ hw
  filter_upwards [calibrated_all W φ m hB family h₁ h₂ h₃ hT hh hδ hβ hg,
    he u hu h₄ h₅ hw] with R h₆ h₇
  filter_upwards [h₆,h₇] with J h₈ h₉
  obtain ⟨n,hn,hN⟩ := h₉
  refine ⟨n,hn,?_⟩
  intro r f hf θ M
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (opening W φ m hB family.profiles
    (f+2+2*(4*n)) θ M)
  filter_upwards [h₈,hN r f hf θ M,eventually_ge_atTop T,
    Shot.calibration_safe W φ m J R hβ h₃] with N hcal hstage hL hsafe
  intro hv A s w d u₀ hA hB' hN' hP hS C a b h hg' hq ha hb z p x X j hj H hst
  have hs : d.SafeCost := fun _ hi => hsafe hv hA hB' hN' d.room d.fit.high
    (d.radius_upper hi) (s.scheduled d.fit hβ hi) d.room.self_of_nhds
  refine hstage d hP hS h hg' hq ha hb x hj ?_
  intro l hl
  rcases le_or_gt (s.grid.t (l+1)) (A^(f+2+2*(4*n))*s.grid.t 0) with hu|hu
  · exact Or.inl ⟨hu,hT' A (hL.trans d.fit.low) d hP hj hl hu hs
      (fun _ _ hi => hcal hv d hA hB' hN' hP hS hq hi) h hg' hq ha hb x⟩
  exact Or.inr ⟨hu.le,hst l hl hu⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

