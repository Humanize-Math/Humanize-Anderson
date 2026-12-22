import PaperAlignment.EarlierNear

/-! Separation and local approximation for every consecutive group of near motions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall



theorem earlier_near_large (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ γ > (0:ℝ), ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {i k} (hi : i ≤ k) (hk : k ≤ Tangent.Radii.count N A θ)
        {t : ℝ} (e : s.Shot t), s.grid.firstFace t < s.grid.k → -A ≤ t →
        (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
      ∀ (x : PT) (u : ℝ), 16*A^2 ≤ u →
      ∀ l ≤ Tangent.Radii.count N A θ,
      let μ := (ν₀).restrict (d.room.self_of_nhds.safe (s.grid.firstFace t))
      let Z := d.annularEntry e i k X x
      let F := 2*(Real.exp (-γ*u) * d.paperMajor X H l)
      (u*Real.exp t ≤ dist x.1 x.2 → Bound μ 128 Z F) ∧
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (Metric.closedBall x.1 (u*Real.exp t))).space] Y ∧
        Bound μ 128 (fun z => Z z - Y z) F := by
  obtain ⟨γ,hγ,hn⟩ := paper_supp_large W φ m B family
  refine ⟨γ,hγ,?_⟩
  intro M₀
  filter_upwards [hn M₀] with N he
  intro A θ M C J s w d hM hr hw hv X H hf hs i k hi hk t e hj ht hr' x u hu l hl μ Z F
  have ha := he d hM hr hw hv X hf hs hk hj e.arc ht hr' x u hu l hl
  have hb := he d hM hr hw hv X hf hs (hi.trans hk) hj e.arc ht
    (fun j hj => hr' j (hj.trans_le hi)) x u hu l hl
  constructor
  · intro hd
    have hh := (ha.1 hd).sub (hb.1 hd) (by decide)
    rw [←two_mul] at hh
    have he : Z =ᵐ[μ] fun z => d.rowEntry hk X e.bound e.arc x z -
        d.rowEntry (hi.trans hk) X e.bound e.arc x z :=
      ae_restrict_of_ae (d.annularEntry_eq e hi hk X x)
    exact ⟨hh.pos,hh.measured.congr he.symm,(eLpNorm_congr_ae he).trans_le hh.upper⟩
  obtain ⟨U,hU,hU'⟩ := ha.2
  obtain ⟨V,hV,hV'⟩ := hb.2
  exact ⟨_,hU.sub hV,d.annularEntry_bound e hi hk X x (by decide) hU' hV'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary