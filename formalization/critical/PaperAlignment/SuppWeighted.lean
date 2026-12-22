import PaperAlignment.SuppHeight
import PaperAlignment.SuppConstruction

/-! Charges in the weighted units H_i of the earlier boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suppWeightedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def WeightedSuppression (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ C₀ J₀ : ℝ, ∃ κ > 0,
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ M₀ : ℝ, ∀ v o : ℕ, ∀ᶠ N in atTop,
    ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) R →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ),
      ∀ x : PT,
        let Z := d.sampleEntry hk X x
        let S := d.room.self_of_nhds.safe (level s N θ k)
        ∀ a' : Course (Space Ω) m, A ≤ a'.i.length → AdmissibleRecord W φ q m 2 B J₀ a' →
        ∀ j < a'.r.k, withinCap a' P (C₀*a'.i.variance) (j+1) →
        m.padding φ a'.i a'.r 0 ≤ κ*Real.sqrt (a'.r.t (j+1)) →
        a'.i.length^30*Tangent.Radii.radius N A θ k ≤ Real.sqrt (a'.r.t (j+1)) →
        ∀ {ι : Type} (I : Finset ι) (E : ι → Set (Space Ω)), (I.card:ℝ) ≤ A^o →
        (∀ i ∈ I, ∃ u, CellBad W φ a' j u (E i)) →
        Bound ν₀ 128 ((⋃ i ∈ I, restore W ⁻¹' E i).indicator (S.indicator Z))
          ((A^v)⁻¹*d.paperMajor X H k)

theorem EarlierSuppression.weighted (h : EarlierSuppression W φ m B) :
    WeightedSuppression W φ m B := by
  intro C₀ J₀
  obtain ⟨κ,hκ,h⟩ := h C₀ J₀
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h] with R hR
  filter_upwards [hR] with J hJ
  intro M₀ v o
  filter_upwards [hJ M₀ v o,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))]
    with N he hN
  intro A θ M C s w d hM g hw hv hy X H hf hs k hk x Z S a hlen hr j hj hcap hpad hg ι I E hI hE
  let r := Tangent.Radii.radius N A θ k
  let b := s.scheduled d.fit d.small hk
  have hp := d.fit.pos hk
  have hu : -A ≤ Real.log r := (Real.le_log_iff_exp_le hp).mpr
    ((d.origin_radius_lower hN).trans (d.fit.site_le g (Nat.zero_le k) hk))
  have hl : Real.log r ≤ -A/100 := d.radius_upper hk
  have hi (i) (hi : i < k) : Tangent.Radii.radius N A θ i ≤ Real.exp (Real.log r) := by
    rw [Real.exp_log hp]
    exact d.fit.site_le g hi.le hk
  have hz := he d hM g hw hv hy X hf hs hk b hu hl hi x a hlen hr j hj hcap hpad
    (by rw [Real.exp_log hp]; exact hg) I E hI hE
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have he' : d.rowEntry hk X b.bound b.arc x = Z := funext (d.rowEntry_block hk X b x)
  have h₀' := d.entry_le_paperMajor hk X hH hN x
  have hA := s.pos
  rw [←he']
  exact hz.mono (mul_le_mul_of_nonneg_left h₀' (by positivity))

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance suppWeightedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Method.Vary Alarm.Selection Gauge.Board

theorem paper_supp_weighted {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {α b β : ℝ} (p : Parameters α b β) :
    ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop,
      WeightedSuppression W φ (p.heatCandidate φ W B l n) B := by
  filter_upwards [paper_supp_earlier φ W p] with B he l
  exact (he l).mono fun _ h => h.weighted

#print axioms paper_supp_weighted
end Critical.Trajectory.Chart
